use crate::config::Configuration;
use config::{apply_to_build_step, apply_to_check_step, apply_to_clippy_step, apply_to_test_step};
use std::{
    env, fmt, fs,
    hash::{DefaultHasher, Hash, Hasher},
    io,
    os::unix::fs::PermissionsExt,
    path::{Path, PathBuf},
    process::{self, Command, Stdio},
    str::FromStr,
    sync::Mutex,
    time::Instant,
};
use target_lexicon::Triple;

mod bootfs;
mod config;
mod cross;
mod cuts;
mod device;
mod disk;
mod doom;
mod expect;
mod fat;
mod frames;
mod gdb;
mod lines;
mod names;
mod programs;
mod records;
mod serve;
mod stopcheck;
mod terminal;
#[cfg(test)]
mod testdir;
mod tftp;
mod uart;

type DynError = Box<dyn std::error::Error>;
type Result<T> = std::result::Result<T, DynError>;

#[derive(Clone, Copy, Debug, PartialEq)]
pub enum Profile {
    Debug,
    Release,
}

impl Profile {
    fn from(matches: &clap::ArgMatches) -> Self {
        if matches.get_flag("release") { Profile::Release } else { Profile::Debug }
    }

    fn dir(&self) -> &'static str {
        match self {
            Profile::Debug => "debug",
            Profile::Release => "release",
        }
    }
}

impl fmt::Display for Profile {
    fn fmt(&self, f: &mut fmt::Formatter) -> fmt::Result {
        write!(f, "{self:?}")
    }
}

#[derive(Clone, Copy, Debug, PartialEq, clap::ValueEnum)]
enum Arch {
    Aarch64,
    Riscv64,
    X86_64,
}

impl Arch {
    fn from(matches: &clap::ArgMatches) -> Self {
        *matches.get_one::<Arch>("arch").unwrap_or(&Arch::X86_64)
    }

    fn qemu_system(&self) -> String {
        env_or(
            "QEMU",
            match self {
                Arch::Aarch64 => "qemu-system-aarch64",
                Arch::Riscv64 => "qemu-system-riscv64",
                Arch::X86_64 => "qemu-system-x86_64",
            },
        )
    }

    /// The name of the crate for the architecture.
    fn package(self) -> &'static str {
        match self {
            Arch::Aarch64 => "aarch64",
            Arch::Riscv64 => "riscv64",
            Arch::X86_64 => "x86_64",
        }
    }

    fn target(&self) -> String {
        env_or("TARGET", format!("{}-unknown-none-elf", self.to_string().to_lowercase()).as_str())
    }
}

impl fmt::Display for Arch {
    fn fmt(&self, f: &mut fmt::Formatter) -> fmt::Result {
        write!(f, "{self:?}")
    }
}

#[derive(Clone, Copy, Debug, PartialEq, clap::ValueEnum)]
enum Machine {
    Virt,
    Raspi4b,
}

impl Machine {
    fn from(matches: &clap::ArgMatches) -> Self {
        *matches.get_one::<Machine>("machine").unwrap_or(&Machine::Virt)
    }
}

/// The boot argument that has the profile start no windows.
const NO_WINDOWS: &str = "windows=no";

/// The option for [`NO_WINDOWS`].
fn no_windows_arg() -> clap::Arg {
    clap::arg!(--"no-windows" "Start without the window system, for what needs the whole screen")
}

/// QEMU's arguments for `machine`, with the raw image `disk`, if there is one, as the block device
/// of a `virt` or the SD card of a `raspi4b`, and without the windows if `no_windows`.  The virtio
/// transports are of the current version, not the legacy one that is QEMU's default.
fn machine_qemu_args(
    machine: Machine,
    disk: Option<&str>,
    no_windows: bool,
) -> Result<Vec<String>> {
    let args: &[&str] = match machine {
        Machine::Virt => &[
            "-M",
            "virt,gic-version=2",
            "-cpu",
            "cortex-a72",
            "-smp",
            "4",
            "-m",
            "1G",
            "-serial",
            "stdio",
            "-global",
            "virtio-mmio.force-legacy=false",
            "-device",
            "ramfb",
            "-device",
            "qemu-xhci",
            "-device",
            "usb-kbd,id=kbd",
            "-device",
            "usb-mouse",
        ],
        Machine::Raspi4b => &[
            "-M",
            "raspi4b",
            "-dtb",
            "aarch64/lib/bcm2711-rpi-4-b.dtb",
            "-serial",
            "null",
            "-serial",
            "stdio",
        ],
    };
    let mut args: Vec<_> = args.iter().map(|arg| arg.to_string()).collect();
    if let Some(disk) = disk {
        let file = disk.replace(',', ",,");
        let drive = |interface| ["-drive".into(), format!("{interface},file={file},format=raw")];
        match machine {
            Machine::Virt => {
                args.extend(drive("if=none,id=d0"));
                args.extend(["-device".into(), "virtio-blk-device,drive=d0".into()]);
            }
            Machine::Raspi4b => args.extend(drive("if=sd")),
        }
    }
    if no_windows {
        args.extend(["-append", NO_WINDOWS].map(String::from));
    }
    Ok(args)
}

struct RustupState {
    installed_targets: Vec<Triple>,
    curr_toolchain: String,
}

impl RustupState {
    /// Runs rustup command to get a list of all installed toolchains.
    /// Also caches the current toolchain.
    fn new() -> Self {
        Self {
            installed_targets: Self::installed_rustup_targets().unwrap(),
            curr_toolchain: env::var("RUSTUP_TOOLCHAIN").unwrap(),
        }
    }

    /// Call `rustup target list --installed` to get all installed target triples
    fn installed_rustup_targets() -> Result<Vec<Triple>> {
        let output =
            Command::new("rustup").arg("target").arg("list").arg("--installed").output()?;
        if !output.status.success() {
            return Err(String::from_utf8(output.stdout.clone())?.into());
        }

        Ok(String::from_utf8(output.stdout.clone())?.lines().flat_map(Triple::from_str).collect())
    }

    /// For the given arch, return a compatible toolchain triple that is
    /// installed and can be used by cargo check.  It will prefer the default
    /// toolchain if it's a match, otherwise it will look for the
    /// <arch-unknown-linux-gnu> toolchain.  It's an error if neither is
    /// installed, so an arch's tests are never skipped silently.
    fn std_supported_target(&self, arch: &str) -> Result<&Triple> {
        let arch = Self::target_arch(arch);
        let linux_target = arch.to_owned() + "-unknown-linux-gnu";
        self.installed_targets
            .iter()
            .filter(|&t| t.architecture.to_string() == arch)
            .find(|&t| {
                self.curr_toolchain.ends_with(&t.to_string()) || t.to_string() == linux_target
            })
            .ok_or_else(|| {
                format!(
                    "no std target installed for {arch}: run `rustup target add {linux_target}`"
                )
                .into()
            })
    }

    /// Return the arch in a form compatible with the supported targets and toolchains
    fn target_arch(arch: &str) -> &str {
        match arch {
            "riscv64" => "riscv64gc",
            _ => arch,
        }
    }
}

/// The commands `qemu` and `qemu-args`.
fn qemu_commands() -> [clap::Command; 2] {
    [
        clap::Command::new("qemu").about("Run r9 under QEMU").args(&[
            clap::arg!(--release "Build a release version").conflicts_with("debug"),
            clap::arg!(--debug "Build a debug version").conflicts_with("release"),
            clap::arg!(--arch <arch> "Target architecture")
                .value_parser(clap::builder::EnumValueParser::<Arch>::new()),
            clap::arg!(--machine <machine> "QEMU machine")
                .value_parser(clap::builder::EnumValueParser::<Machine>::new())
                .default_value("virt"),
            clap::arg!(--disk <file> "Raw disk image, on raspi4b the SD card, of a size that is a power of two"),
            no_windows_arg(),
            doom_arg(),
            clap::arg!(--gdb "Wait for gdb connection on start"),
            clap::arg!(--kvm "Run with KVM"),
            clap::arg!(--verbose "Print commands"),
            clap::arg!(--"trace-interrupts" "Add -d int to the QEMU arguments"),
            clap::arg!(--dump_dtb <file> "Dump the DTB from QEMU to a file")
                .value_parser(clap::value_parser!(String)),
        ]),
        clap::Command::new("qemu-args").about("Print the QEMU arguments for a machine").args(&[
            clap::arg!(--arch <arch> "Target architecture")
                .value_parser(clap::builder::EnumValueParser::<Arch>::new()),
            clap::arg!(--machine <machine> "QEMU machine")
                .value_parser(clap::builder::EnumValueParser::<Machine>::new())
                .default_value("virt"),
            clap::arg!(--disk <file> "Raw disk image, on raspi4b the SD card, of a size that is a power of two"),
            no_windows_arg(),
        ]),
    ]
}

/// The command `stop-check`.
fn stop_check_command() -> clap::Command {
    clap::Command::new("stop-check")
        .about("Checks that a panic stops every CPU, with the aarch64 kernel that dist built")
        .arg(
            clap::arg!(--machine <machine> "QEMU machine")
                .value_parser(clap::builder::EnumValueParser::<Machine>::new())
                .default_value("virt"),
        )
}

/// Run `stop-check` for the machine that `matches` names.
fn stop_check(matches: &clap::ArgMatches) -> Result<()> {
    let machine = Machine::from(matches);
    let args = machine_qemu_args(machine, None, true)?;
    let dir = Path::new("target").join(Arch::Aarch64.target()).join(Profile::Debug.dir());
    let (elf, image) = (dir.join("aarch64"), dir.join("aarch64-qemu.gz"));
    let said = stopcheck::check(&Arch::Aarch64.qemu_system(), &args, &elf, &image)
        .map_err(|err| format!("stop-check {machine:?}: {err}"))?;
    for line in said {
        println!("stop-check {machine:?}: {line}");
    }
    Ok(())
}

/// The command `cuts`.
fn cuts_command() -> clap::Command {
    let path = |arg: clap::Arg| arg.value_parser(clap::value_parser!(PathBuf));
    clap::Command::new("cuts")
        .about(
            "Checks what a disk may hold wherever the machine stopped, from QEMU's log of writes",
        )
        .args(&[
            path(clap::arg!(<before> "The image before the first write")),
            path(clap::arg!(<idle> "The log of blklogwrites when nothing was being written")),
            path(clap::arg!(<log> "The log at the end")),
            path(clap::arg!(<from> "The directory that the image was filled from")),
            clap::arg!(<source> "The file in it that r9 made copies of"),
            clap::arg!(<dir> "The directory of the copies on the disk"),
            path(clap::arg!(<keep> "Where to write an image that needs a repair")),
            clap::arg!(--card "The disk is an SD card, which needs no flushes"),
        ])
}

fn main() {
    let matches = clap::Command::new("xtask")
        .version("0.1.0")
        .author("The r9 Authors")
        .about("Build support for the r9 operating system")
        .arg_required_else_help(true)
        .subcommand(
            clap::Command::new("build").about("Builds r9").args(&[
                clap::arg!(--release "Build release version").conflicts_with("debug"),
                clap::arg!(--debug "Build debug version (default)").conflicts_with("release"),
                clap::arg!(--arch <arch> "Target architecture")
                    .value_parser(clap::builder::EnumValueParser::<Arch>::new()),
                clap::arg!(--config <name> "Configuration")
                    .value_parser(clap::builder::NonEmptyStringValueParser::new())
                    .default_value("default"),
                clap::arg!(--verbose "Print commands"),
            ]),
        )
        .subcommand(
            clap::Command::new("expand").about("Expands r9 macros").args(&[
                clap::arg!(--release "Build release version").conflicts_with("debug"),
                clap::arg!(--debug "Build debug version (default)").conflicts_with("release"),
                clap::arg!(--arch <arch> "Target architecture")
                    .value_parser(clap::builder::EnumValueParser::<Arch>::new()),
                clap::arg!(--verbose "Print commands"),
            ]),
        )
        .subcommand(
            clap::Command::new("kasm").about("Emits r9 assembler").args(&[
                clap::arg!(--release "Build release version").conflicts_with("debug"),
                clap::arg!(--debug "Build debug version (default)").conflicts_with("release"),
                clap::arg!(--arch <arch> "Target architecture")
                    .value_parser(clap::builder::EnumValueParser::<Arch>::new()),
                clap::arg!(--verbose "Print commands"),
            ]),
        )
        .subcommand(
            clap::Command::new("dist").about("Builds a multibootable r9 image").args(&[
                clap::arg!(--release "Build a release version").conflicts_with("debug"),
                clap::arg!(--debug "Build a debug version").conflicts_with("release"),
                clap::arg!(--arch <arch> "Target architecture")
                    .value_parser(clap::builder::EnumValueParser::<Arch>::new()),
                clap::arg!(--config <name> "Configuration")
                    .value_parser(clap::builder::NonEmptyStringValueParser::new())
                    .default_value("default"),
                doom_arg(),
                clap::arg!(--core "Put only what starts the machine into the boot archive, \
                    and the rest into target/user/card"),
                clap::arg!(--verbose "Print commands"),
            ]),
        )
        .subcommand(clap::Command::new("test").about("Runs unit tests").args(&[
            clap::arg!(--release "Build a release version").conflicts_with("debug"),
            clap::arg!(--debug "Build a debug version").conflicts_with("release"),
            clap::arg!(--json "Output messages as json"),
            clap::arg!(--miri "Run with miri component"),
            clap::arg!(--verbose "Print commands"),
        ]))
        .subcommand(
            clap::Command::new("clippy").about("Runs clippy").args(&[
                clap::arg!(--release "Build a release version").conflicts_with("debug"),
                clap::arg!(--debug "Build a debug version").conflicts_with("release"),
                clap::arg!(--arch <arch> "Target architecture")
                    .value_parser(clap::builder::EnumValueParser::<Arch>::new()),
                clap::arg!(--config <name> "Configuration")
                    .value_parser(clap::builder::NonEmptyStringValueParser::new())
                    .default_value("default"),
                clap::arg!(--verbose "Print commands"),
            ]),
        )
        .subcommand(clap::Command::new("check").about("Runs check").args(&[
            clap::arg!(--json "Output messages as json"),
            clap::arg!(--verbose "Print commands"),
        ]))
        .subcommands(qemu_commands())
        .subcommand(
            clap::Command::new("mkfs").about("Makes an image of a file system").args(&[
                clap::arg!(<image> "The file to make").value_parser(clap::value_parser!(PathBuf)),
                clap::arg!(<size> "Its size in bytes, or with a K, M or G"),
                clap::arg!([dir] "Directory to fill it from")
                    .value_parser(clap::value_parser!(PathBuf)),
                clap::arg!(--part <name> "Put the file system in a partition of this name")
                    .required(false),
            ]),
        )
        .subcommand(clap::Command::new("fsck").about("Checks an image of a file system").args(&[
            clap::arg!(-r --repair "Repair what can be repaired"),
            clap::arg!(<image> "The image").value_parser(clap::value_parser!(PathBuf)),
        ]))
        .subcommand(
            clap::Command::new("give")
                .about("Gives all files of an image or a card to a user, and makes /adm new")
                .args(&[
                    clap::arg!(-w --write "Do it, and don't only say what would be done"),
                    clap::arg!(--size <bytes> "The size of the card, which must be right")
                        .required(false)
                        .value_parser(clap::value_parser!(u64)),
                    clap::arg!(<user> "The user, who then owns the machine"),
                    clap::arg!(<image> "The image or card, which nothing may use")
                        .value_parser(clap::value_parser!(PathBuf)),
                ]),
        )
        .subcommand(image_command())
        .subcommand(cuts_command())
        .subcommand(stop_check_command())
        .subcommand(netboot_command())
        .subcommand(clap::Command::new("clean").about("Cargo clean"))
        .get_matches();

    if let Err(e) = match matches.subcommand() {
        Some(("build", m)) => BuildStep::new(m).run(),
        Some(("expand", m)) => ExpandStep::new(m).run(),
        Some(("kasm", m)) => KasmStep::new(m).run(),
        Some(("dist", m)) => {
            let s1 = BuildStep::new(m);
            let s2 = DistStep::new(m);
            s1.run().and_then(|_| s2.run())
        }
        Some(("test", m)) => TestStep::new(m).run(),
        Some(("clippy", m)) => ClippyStep::new(m).run(),
        Some(("check", m)) => CheckStep::new(m).run(),
        Some(("qemu", m)) => {
            let s1 = BuildStep::new(m);
            let s2 = DistStep::new(m);
            let s3 = QemuStep::new(m);
            s1.run().and_then(|_| s2.run()).and_then(|_| s3.run())
        }
        Some(("qemu-args", m)) => match Arch::from(m) {
            Arch::Aarch64 => machine_qemu_args(Machine::from(m), disk(m), m.get_flag("no-windows"))
                .map(|args| println!("{}", args.join(" "))),
            _ => Err("qemu-args is only supported for aarch64".into()),
        },
        Some(("netboot", m)) => NetbootStep::new(m).and_then(|s3| {
            BuildStep::new(m).run()?;
            DistStep::new(m).run()?;
            s3.run()
        }),
        Some(("mkfs", m)) => {
            let path = |name| m.get_one::<PathBuf>(name).map(PathBuf::as_path);
            let size = m.get_one::<String>("size").unwrap();
            let part = m.get_one::<String>("part").map(String::as_str);
            disk::mkfs(path("image").unwrap(), size, path("dir"), part)
                .map(|made| println!("{made}"))
        }
        Some(("fsck", m)) => {
            let image = m.get_one::<PathBuf>("image").unwrap();
            disk::fsck(image, m.get_flag("repair"), &mut io::stdout())
                .map(|summary| println!("{summary}"))
        }
        Some(("give", m)) => {
            let image = m.get_one::<PathBuf>("image").unwrap();
            let user = m.get_one::<String>("user").unwrap();
            let size = m.get_one::<u64>("size").copied();
            disk::give(image, user, m.get_flag("write"), size, &mut io::stdout())
        }
        Some(("image", m)) => make_card(m),
        Some(("cuts", m)) => {
            let path = |name| m.get_one::<PathBuf>(name).unwrap().as_path();
            let text = |name| m.get_one::<String>(name).unwrap().as_str();
            let copies =
                cuts::Copies { from: path("from"), source: text("source"), dir: text("dir") };
            cuts::cuts(
                path("before"),
                path("idle"),
                path("log"),
                &copies,
                path("keep"),
                m.get_flag("card"),
            )
            .map(|said| println!("{said}"))
        }
        Some(("stop-check", m)) => stop_check(m),
        Some(("clean", _)) => CleanStep::new().run(),
        _ => Err("bad subcommand".into()),
    } {
        eprintln!("{e}");
        process::exit(1);
    }
}

/// The `netboot` subcommand and its arguments.
fn netboot_command() -> clap::Command {
    clap::Command::new("netboot")
        .about(
            "Lays out, and can serve, a TFTP directory that netboots a Raspberry Pi 5 family board",
        )
        .args(&[
            clap::arg!(--release "Build a release version").conflicts_with("debug"),
            clap::arg!(--debug "Build a debug version").conflicts_with("release"),
            clap::arg!(--arch <arch> "Target architecture")
                .value_parser(clap::builder::EnumValueParser::<Arch>::new()),
            clap::arg!(--config <name> "Configuration")
                .value_parser(clap::builder::NonEmptyStringValueParser::new())
                .default_value("default"),
            clap::arg!(--dir <path> "TFTP root directory (default: target/netboot)")
                .value_parser(clap::value_parser!(PathBuf)),
            doom_arg(),
            clap::arg!(--"header-uart" "Put the console on the 40-pin header's UART (GPIO 14/15)"),
            no_windows_arg(),
            clap::arg!(--verbose "Print commands"),
        ])
        .args(serve::args())
}

fn image_command() -> clap::Command {
    clap::Command::new("image")
        .about("Builds r9 and makes the image of an SD card that a Raspberry Pi 500 starts from")
        .args(&[
            clap::arg!(--release "Build a release version").conflicts_with("debug"),
            clap::arg!(--debug "Build a debug version").conflicts_with("release"),
            clap::arg!(--size <size> "Its size in bytes, or with a K, M or G")
                .default_value("512M"),
            doom_arg(),
            clap::arg!(--"header-uart" "Put the console on the 40-pin header's UART (GPIO 14/15)"),
            no_windows_arg(),
            clap::arg!(--verbose "Print commands"),
            clap::arg!([image] "The file to make (default: target/r9-sd.img)")
                .value_parser(clap::value_parser!(PathBuf)),
        ])
}

/// The option that puts Doom into the boot archive.
fn doom_arg() -> clap::Arg {
    clap::arg!(--doom <wad> "Fetch and build Doom, and put it and this game with the other programs")
        .value_parser(clap::value_parser!(PathBuf))
}

fn env_or(var: &str, default: &str) -> String {
    let default = default.to_string();
    env::var(var).unwrap_or(default)
}

fn cargo() -> String {
    env_or("CARGO", "cargo")
}

fn objcopy() -> String {
    llvm_tool("OBJCOPY", "llvm-objcopy")
}

/// The LLVM tool `name`: what the environment variable `var` says, or the
/// toolchain's own when it has one.
fn llvm_tool(var: &str, name: &str) -> String {
    let toolchain = env_or("RUSTUP_TOOLCHAIN", "nightly-x86_64-unknown-none");
    let rustlib = PathBuf::from(env_or("RUSTUP_HOME", ""))
        .join("toolchains")
        .join(toolchain)
        .join("lib/rustlib");
    let tool =
        toolchain_tool(&rustlib, name).and_then(|path| path.into_os_string().into_string().ok());
    env_or(var, &tool.unwrap_or_else(|| name.into()))
}

/// The tool `name` of the toolchain whose `lib/rustlib` is `rustlib`. A
/// toolchain keeps its tools under the directory named for its host there, so
/// that is found by looking and not from the toolchain's name, whose host may
/// have three parts or four.
fn toolchain_tool(rustlib: &Path, name: &str) -> Option<PathBuf> {
    let mut tools: Vec<PathBuf> = fs::read_dir(rustlib)
        .ok()?
        .filter_map(|entry| Some(entry.ok()?.path().join("bin").join(name)))
        .filter(|tool| tool.is_file())
        .collect();
    tools.sort();
    tools.into_iter().next()
}

fn load_config(arch: Arch, matches: &clap::ArgMatches) -> Configuration {
    let default = "default".to_string();
    let config_file = matches.try_get_one("config").ok().flatten().unwrap_or(&default);
    Configuration::load(format!(
        "{}/{}/lib/config_{}.toml",
        workspace().display(),
        arch.to_string().to_lowercase(),
        config_file
    ))
}

fn verbose(matches: &clap::ArgMatches) -> bool {
    matches.get_flag("verbose")
}

struct BuildStep {
    arch: Arch,
    config: Configuration,
    profile: Profile,
    doom: Option<PathBuf>,
    is_core: bool,
    verbose: bool,
}

impl BuildStep {
    fn new(matches: &clap::ArgMatches) -> Self {
        let arch = Arch::from(matches);
        let config = load_config(arch, matches);
        let profile = Profile::from(matches);
        let doom = matches.try_get_one("doom").ok().flatten().cloned();
        let verbose = verbose(matches);

        let is_core = matches.try_get_one("core").ok().flatten() == Some(&true);
        Self { arch, config, profile, doom, is_core, verbose }
    }

    fn run(self) -> Result<()> {
        if self.doom.is_some() && self.arch != Arch::Aarch64 {
            return Err("only aarch64 has programs: pass --arch aarch64".into());
        }
        if self.is_core && self.arch != Arch::Aarch64 {
            return Err("only aarch64 has user programs".into());
        }
        build_user(self.arch, self.profile, self.doom.as_deref(), self.is_core, self.verbose)?;

        let mut cmd = Command::new(cargo());
        cmd.arg("build");

        apply_to_build_step(
            &mut cmd,
            &self.config,
            &self.arch.target(),
            &self.profile,
            workspace().to_str().unwrap(),
        );

        cmd.current_dir(workspace());
        cmd.arg("--workspace");
        cmd.arg("--exclude").arg("xtask");
        cmd.arg("--exclude").arg("cbuild");
        exclude_other_arches(self.arch, &mut cmd);
        if self.profile == Profile::Release {
            cmd.arg("--release");
        }
        cmd.arg("-Z").arg("build-std=core,alloc");
        cmd.arg("-Z").arg("json-target-spec");
        if self.verbose {
            println!("Executing {cmd:?}");
        }
        let status = annotated_status(&mut cmd)?;
        if !status.success() {
            return Err("build kernel failed".into());
        }
        Ok(())
    }
}

/// The target user programs are built for: Armv8.0 with its floating point and Advanced
/// SIMD, which is what every machine has.  The kernel's own target has neither.
const USER_TARGET: &str = "aarch64-unknown-none";

/// Builds the user workspace for aarch64 and packs every program in
/// `user/` as `bin/<name>`, and the files under `user/archive` by their
/// paths there, into the boot image at `target/user/boot.img`, which the kernel embeds.  The
/// programs are packed as [`programs::ship`] makes them, and stay whole in `user/target`.  The other
/// arches embed nothing, so their builds skip this.  The copy happens
/// only when the bytes change, so a rebuild that produces the same image
/// does not make the kernel rebuild for want of a newer file.  The link
/// caps the segment alignment at the 4 KiB page: lld's aarch64 default
/// of 64 KiB pads the files out to the segment alignment, leaving the
/// embedded image many times the size of the segments it loads.  With `is_core` the image has only
/// [`CORE`] of the programs, and no game: the rest goes into the directory [`CARD`].
fn build_user(
    arch: Arch,
    profile: Profile,
    doom: Option<&Path>,
    is_core: bool,
    verbose: bool,
) -> Result<()> {
    if arch != Arch::Aarch64 {
        return Ok(());
    }
    let game = doom.map(doom::game).transpose()?;

    build_programs("user/Cargo.toml", profile, None, verbose)?;
    if game.is_some() {
        let source = doom::source(&workspace())?;
        build_programs(DOOM_MANIFEST, profile, Some(&source), verbose)?;
    }

    let mut names: Vec<String> = Vec::new();
    for dir in fs::read_dir(workspace().join("user"))? {
        let dir = dir?;
        if dir.file_type()?.is_dir() && dir.path().join("src/main.rs").is_file() {
            names.push(dir.file_name().to_string_lossy().into_owned());
        }
    }
    names.retain(|name| name != "doom" || game.is_some());
    names.sort();
    // Doom is no longer in user/: it is built from the fetched r9-doom repo, into the same
    // user/target, so it is named here when it is asked for.
    if game.is_some() {
        names.push("doom".to_string());
        names.sort();
    }

    let built = workspace().join(format!("user/target/{USER_TARGET}/{}", profile.dir()));
    let shipped = programs::ship(&built, &names, &workspace().join("target/user"), verbose)?;
    let paths = names.iter().map(|name| format!("bin/{name}"));
    let mut files: Vec<ArchiveFile> = paths.zip(shipped).collect();
    add_tree(&workspace().join("user/archive"), "", &mut files)?;
    if let Some((name, data)) = game {
        files.push((format!("lib/{name}"), data));
    }
    check_paths(&files)?;
    if is_core {
        let rest = split(&mut files);
        write_tree(&workspace().join(CARD), &rest)?;
    }

    let entries: Vec<(&str, &[u8])> =
        files.iter().map(|(path, data)| (path.as_str(), data.as_slice())).collect();
    let bound = crate::bootfs::BOOTFS_HEADER
        + entries.iter().map(|(path, data)| 4 + path.len() + 16 + data.len() + 8).sum::<usize>();
    let mut image = vec![0u8; bound];
    let size = crate::bootfs::Writer::new(&mut image, &entries)
        .build()
        .map_err(|e| format!("boot image: {e:?}"))?;
    image.truncate(size);

    let dir = workspace().join("target/user");
    fs::create_dir_all(&dir)?;
    let path = dir.join("boot.img");
    if fs::read(&path).map(|old| old != image).unwrap_or(true) {
        fs::write(&path, image)?;
    }
    Ok(())
}

/// The programs that start the machine, mend a disk that can't be mounted, or run so often that
/// they are kept in memory.
const CORE: [&str; 23] = [
    "bind", "cat", "cp", "db", "diskfs", "echo", "init", "kill", "ls", "mc", "menu", "mkdir",
    "mount", "prep", "ps", "ramfs", "rc", "rm", "stack", "test", "unmount", "usbd", "window",
];

/// The directory for the files that go on the disk.
const CARD: &str = "target/user/card";

/// The file that says which build the files of its place are of.
const BUILD: &str = "lib/build";

/// Take out of `files` what isn't needed to start the machine, and return it.  Both parts get the
/// file [`BUILD`], which is the same for the same files.
fn split(files: &mut Vec<ArchiveFile>) -> Vec<ArchiveFile> {
    let mut hasher = DefaultHasher::new();
    files.hash(&mut hasher);
    let build = (BUILD.to_string(), format!("{:016x}\n", hasher.finish()).into_bytes());
    let is_core = |path: &str| match path.strip_prefix("bin/") {
        Some(name) => CORE.contains(&name),
        None => !path.ends_with(".wad") && !path.starts_with("lib/man/"),
    };
    let mut rest: Vec<_> = files.extract_if(.., |(path, _)| !is_core(path)).collect();
    files.push(build.clone());
    rest.push(build);
    rest
}

/// Make the directory `dir` anew, with `files` in it.
fn write_tree(dir: &Path, files: &[ArchiveFile]) -> Result<()> {
    if dir.exists() {
        fs::remove_dir_all(dir)?;
    }
    for (name, data) in files {
        let path = dir.join(name);
        fs::create_dir_all(path.parent().unwrap_or(dir))?;
        fs::write(&path, data)?;
        let mode = if name.starts_with("bin/") { 0o755 } else { 0o644 };
        fs::set_permissions(&path, fs::Permissions::from_mode(mode))?;
    }
    Ok(())
}

/// The workspace of Doom, whose C is only there when it is asked for: the r9-doom repo,
/// fetched into `target/doom` at the commit that carries the port.
const DOOM_MANIFEST: &str = "target/doom/doomgeneric/doom/Cargo.toml";

/// Builds the programs of the workspace of `manifest` into `user/target`, with Doom's C if its
/// directory is given.  They have frame pointers, as [`records`] checks, and their symbols.
fn build_programs(
    manifest: &str,
    profile: Profile,
    doom_source: Option<&Path>,
    verbose: bool,
) -> Result<()> {
    let mut cmd = Command::new(cargo());
    cmd.arg("build");
    cmd.arg("--manifest-path").arg(manifest);
    cmd.arg("--target-dir").arg("user/target");
    cmd.arg("--target").arg(USER_TARGET);
    cmd.arg("-Z").arg("build-std=core,alloc");
    cmd.arg("--config").arg(format!(
        "build.rustflags='-Clink-args=-T{}/user/lib/user.ld -Clink-args=-zmax-page-size=4096 \
         -Cforce-frame-pointers=yes'",
        workspace().display()
    ));
    if profile == Profile::Release {
        cmd.arg("--release");
    }
    if let Some(source) = doom_source {
        cmd.env("DOOM_SOURCE", source);
    }
    cmd.current_dir(workspace());
    if verbose {
        println!("Executing {cmd:?}");
    }
    let status = annotated_status(&mut cmd)?;
    if !status.success() {
        return Err(format!("build {manifest} failed").into());
    }
    Ok(())
}

/// A file of the boot archive: its path there, and its bytes.
type ArchiveFile = (String, Vec<u8>);

/// Adds the files under `dir` to `files`, in the order of their names, each with its path
/// below `dir` after `prefix`.  Hidden files are left out.
fn add_tree(dir: &Path, prefix: &str, files: &mut Vec<ArchiveFile>) -> Result<()> {
    let mut entries = fs::read_dir(dir)?.collect::<std::result::Result<Vec<_>, _>>()?;
    entries.sort_by_key(|entry| entry.file_name());
    for entry in entries {
        let name = entry.file_name();
        let name = name.to_str().ok_or_else(|| format!("{:?}: not text", entry.path()))?;
        if name.starts_with('.') {
            continue;
        }
        if entry.file_type()?.is_dir() {
            add_tree(&entry.path(), &format!("{prefix}{name}/"), files)?;
        } else {
            let data =
                fs::read(entry.path()).map_err(|err| format!("{:?}: {err}", entry.path()))?;
            files.push((format!("{prefix}{name}"), data));
        }
    }
    Ok(())
}

/// Refuses two files of one path, one whose path is a directory of another's, and a path
/// that the archive has no room for.
fn check_paths(files: &[ArchiveFile]) -> Result<()> {
    for (index, (path, _)) in files.iter().enumerate() {
        if path.len() > crate::bootfs::BOOTFS_PATH_MAX {
            return Err(format!("boot archive: {path}: path too long").into());
        }
        let is_in_the_way = |other: &str| {
            let rest = other.strip_prefix(path.as_str());
            rest.is_some_and(|rest| rest.is_empty() || rest.starts_with('/'))
        };
        let mut others = files.iter().enumerate().filter(|(other, _)| *other != index);
        if others.any(|(_, (other, _))| is_in_the_way(other)) {
            return Err(format!("boot archive: {path}: there twice").into());
        }
    }
    Ok(())
}

/// Runs clippy and the format check over the user workspace, warning-free.
/// Only aarch64 has a user workspace; the other arches skip it.
fn lint_user(arch: Arch, verbose: bool) -> Result<()> {
    if arch != Arch::Aarch64 {
        return Ok(());
    }

    // The Doom crate is not here: it is fetched only when --doom is asked for, so linting it
    // without that would fail.  It is compiled, and checked with it, when it is built.
    for manifest in ["user/Cargo.toml"] {
        let mut clippy = Command::new(cargo());
        clippy.arg("clippy");
        clippy.arg("--manifest-path").arg(manifest);
        clippy.arg("--target-dir").arg("user/target");
        clippy.arg("--target").arg(USER_TARGET);
        clippy.arg("-Z").arg("build-std=core,alloc");
        clippy.arg("--").arg("-Dwarnings");
        let mut fmt = Command::new(cargo());
        fmt.arg("fmt").arg("--manifest-path").arg(manifest).arg("--check");
        for (what, mut cmd) in [("clippy", clippy), ("fmt", fmt)] {
            cmd.current_dir(workspace());
            if verbose {
                println!("Executing {cmd:?}");
            }
            let status = annotated_status(&mut cmd)?;
            if !status.success() {
                return Err(format!("{what} {manifest} failed").into());
            }
        }
    }
    Ok(())
}

struct DistStep {
    arch: Arch,
    profile: Profile,
    verbose: bool,
}

impl DistStep {
    fn new(matches: &clap::ArgMatches) -> Self {
        let arch = Arch::from(matches);
        let profile = Profile::from(matches);
        let verbose = verbose(matches);
        Self { arch, profile, verbose }
    }

    fn run(self) -> Result<()> {
        match self.arch {
            Arch::Aarch64 => {
                let dir = workspace().join("target").join(self.arch.target());
                let dir = dir.join(self.profile.dir());
                let text = frames::disassembly(&dir.join("aarch64"), self.verbose)?;
                if self.profile == Profile::Debug {
                    frames::check(&text)?;
                }
                records::check(&text, &records::KERNEL)?;
                programs::name_kernel(
                    &dir.join("aarch64"),
                    &dir.join("aarch64-named"),
                    &dir.join("aarch64.names"),
                    self.verbose,
                )?;

                // Qemu needs a flat binary in order to handle device tree files correctly
                let mut cmd = Command::new(objcopy());
                cmd.arg("-O");
                cmd.arg("binary");
                cmd.arg(dir.join("aarch64-named"));
                cmd.arg(format!(
                    "target/{}/{}/aarch64-qemu",
                    self.arch.target(),
                    self.profile.dir()
                ));
                cmd.current_dir(workspace());
                if self.verbose {
                    println!("Executing {cmd:?}");
                }
                let status = annotated_status(&mut cmd)?;
                if !status.success() {
                    return Err("objcopy failed".into());
                }

                // Compress the binary.  We do this because they're much faster when used
                // for netbooting and qemu also accepts them.
                let mut cmd = Command::new("gzip");
                cmd.arg("-k");
                cmd.arg("-f");
                cmd.arg(format!(
                    "target/{}/{}/aarch64-qemu",
                    self.arch.target(),
                    self.profile.dir()
                ));
                cmd.current_dir(workspace());
                if self.verbose {
                    println!("Executing {cmd:?}");
                }
                let status = annotated_status(&mut cmd)?;
                if !status.success() {
                    return Err("gzip failed".into());
                }
            }
            Arch::X86_64 => {
                let mut cmd = Command::new(objcopy());
                cmd.arg("--input-target=elf64-x86-64");
                cmd.arg("--output-target=elf32-i386");
                cmd.arg(format!("target/{}/{}/x86_64", self.arch.target(), self.profile.dir()));
                cmd.arg(format!("target/{}/{}/r9.elf32", self.arch.target(), self.profile.dir()));
                cmd.current_dir(workspace());
                if self.verbose {
                    println!("Executing {cmd:?}");
                }
                let status = annotated_status(&mut cmd)?;
                if !status.success() {
                    return Err("objcopy failed".into());
                }
            }
            Arch::Riscv64 => {
                // Qemu needs a flat binary in order to handle device tree files correctly
                let mut cmd = Command::new(objcopy());
                cmd.arg("-O");
                cmd.arg("binary");
                cmd.arg(format!("target/{}/{}/riscv64", self.arch.target(), self.profile.dir()));
                cmd.arg(format!(
                    "target/{}/{}/riscv64-qemu",
                    self.arch.target(),
                    self.profile.dir()
                ));
                cmd.current_dir(workspace());
                if self.verbose {
                    println!("Executing {cmd:?}");
                }
                let status = annotated_status(&mut cmd)?;
                if !status.success() {
                    return Err("objcopy failed".into());
                }
            }
        };

        Ok(())
    }
}

/// The disk image that the arguments name.
fn disk(matches: &clap::ArgMatches) -> Option<&str> {
    matches.get_one::<String>("disk").map(String::as_str)
}

struct QemuStep {
    arch: Arch,
    machine: Machine,
    disk: Option<String>,
    no_windows: bool,
    profile: Profile,
    wait_for_gdb: bool,
    kvm: bool,
    dump_dtb: String,
    trace_interrupts: bool,
    verbose: bool,
}

impl QemuStep {
    fn new(matches: &clap::ArgMatches) -> Self {
        let arch = Arch::from(matches);
        let machine = Machine::from(matches);
        let disk = disk(matches).map(String::from);
        let no_windows = matches.get_flag("no-windows");
        let profile = Profile::from(matches);
        let wait_for_gdb = matches.get_flag("gdb");
        let kvm = matches.get_flag("kvm");
        let dump_dtb: String = matches
            .try_get_one::<String>("dump_dtb")
            .ok()
            .flatten()
            .unwrap_or(&"".to_string())
            .clone();
        let trace_interrupts = matches.get_flag("trace-interrupts");
        let verbose = verbose(matches);

        Self {
            arch,
            machine,
            disk,
            no_windows,
            profile,
            wait_for_gdb,
            kvm,
            dump_dtb,
            trace_interrupts,
            verbose,
        }
    }

    fn run(self) -> Result<()> {
        let target = self.arch.target();
        let dir = self.profile.dir();
        let qemu_system = self.arch.qemu_system();

        if self.kvm && self.arch != Arch::X86_64 {
            return Err("KVM only supported under x86-64".into());
        }
        if self.disk.is_some() && self.arch != Arch::Aarch64 {
            return Err("--disk is only supported for aarch64".into());
        }
        if self.no_windows && self.arch != Arch::Aarch64 {
            return Err("--no-windows is only supported for aarch64".into());
        }

        match self.arch {
            Arch::Aarch64 => {
                let mut cmd = Command::new(qemu_system);

                cmd.args(machine_qemu_args(self.machine, self.disk.as_deref(), self.no_windows)?);
                cmd.arg("-display").arg("none");
                cmd.arg("-monitor").arg("none");

                if self.wait_for_gdb {
                    cmd.arg("-s").arg("-S");
                }
                cmd.arg("-kernel");
                cmd.arg(format!("target/{target}/{dir}/aarch64-qemu.gz"));
                cmd.current_dir(workspace());
                if self.trace_interrupts {
                    // Show exception level change events in stdout
                    cmd.arg("-d");
                    cmd.arg("int");
                }
                if self.verbose {
                    println!("Executing {cmd:?}");
                }
                let status = annotated_status(&mut cmd)?;
                if !status.success() {
                    return Err("qemu failed".into());
                }
            }
            Arch::Riscv64 => {
                let mut cmd = Command::new(qemu_system);
                cmd.arg("-nographic");
                //cmd.arg("-curses");
                // cmd.arg("-bios").arg("none");
                let dump_dtb = &self.dump_dtb;
                if !dump_dtb.is_empty() {
                    cmd.arg("-machine").arg(format!("virt,dumpdtb={dump_dtb}"));
                } else {
                    cmd.arg("-machine").arg("virt");
                }
                cmd.arg("-cpu").arg("rv64");
                // FIXME: This is not needed as of now, and will only work once the
                // FIXME: disk.bin is also taken care of. Doesn't exist by default.
                if false {
                    cmd.arg("-drive").arg("file=disk.bin,format=raw,id=hd0");
                    cmd.arg("-device").arg("virtio-blk-device,drive=hd0");
                }
                cmd.arg("-netdev").arg("type=user,id=net0");
                cmd.arg("-device").arg("virtio-net-device,netdev=net0");
                cmd.arg("-smp").arg("4");
                cmd.arg("-m").arg("1024M");
                cmd.arg("-serial").arg("mon:stdio");
                if self.wait_for_gdb {
                    cmd.arg("-s").arg("-S");
                }
                cmd.arg("-d").arg("guest_errors,unimp");
                cmd.arg("-kernel");
                cmd.arg(format!("target/{target}/{dir}/riscv64"));
                cmd.current_dir(workspace());
                if self.verbose {
                    println!("Executing {cmd:?}");
                }
                let status = annotated_status(&mut cmd)?;
                if !status.success() {
                    return Err("qemu failed".into());
                }
            }
            Arch::X86_64 => {
                let mut cmd = Command::new(qemu_system);
                cmd.arg("-nographic");
                // cmd.arg("-display");
                // cmd.arg("curses");
                if self.kvm {
                    cmd.arg("-accel").arg("kvm");
                    cmd.arg("-cpu").arg("host,pdpe1gb,xsaveopt,fsgsbase,apic,msr");
                } else {
                    cmd.arg("-M").arg("q35");
                    cmd.arg("-cpu").arg("qemu64,pdpe1gb,xsaveopt,fsgsbase,apic,msr");
                }
                cmd.arg("-smp");
                cmd.arg("8");
                cmd.arg("-s");
                cmd.arg("-m");
                cmd.arg("8192");
                if self.wait_for_gdb {
                    cmd.arg("-s").arg("-S");
                }
                //cmd.arg("-device");
                //cmd.arg("ahci,id=ahci0");
                //cmd.arg("-drive");
                //cmd.arg("id=sdahci0,file=sdahci0.img,if=none");
                //cmd.arg("-device");
                //cmd.arg("ide-hd,drive=sdahci0,bus=ahci0.0");
                cmd.arg("-kernel");
                cmd.arg(format!("target/{target}/{dir}/r9.elf32"));
                cmd.current_dir(workspace());
                if self.verbose {
                    println!("Executing {cmd:?}");
                }
                let status = annotated_status(&mut cmd)?;
                if !status.success() {
                    return Err("qemu failed".into());
                }
            }
        };

        Ok(())
    }
}

/// The kernel's file name in the TFTP root: the one the BCM2712 bootloader
/// looks for first.
pub(crate) const NETBOOT_KERNEL: &str = "kernel_2712.img";

/// The device tree for the Pi 500 and 500+.  It comes from the board's own
/// boot partition.
const NETBOOT_DTB: &str = "bcm2712-rpi-500.dtb";

/// The file whose text the firmware passes to the kernel as its boot
/// arguments.
const NETBOOT_CMDLINE: &str = "cmdline.txt";

/// The boot arguments that put the console on the header UART.  Both names
/// are aliases of the same UART.  The firmware can replace `serial0` with
/// Linux's name for the device, which the kernel ignores, so `uart0` follows.
const HEADER_UART: &str = "console=serial0 console=uart0";

/// The text of [`NETBOOT_CMDLINE`] that the options `--header-uart` and `--no-windows` ask for, or
/// `None` without both.
fn cmdline(matches: &clap::ArgMatches) -> Option<String> {
    let options = [("header-uart", HEADER_UART), ("no-windows", NO_WINDOWS)];
    let args = options.into_iter().filter(|(option, _)| matches.get_flag(option));
    let args: Vec<_> = args.map(|(_, argument)| argument).collect();
    (!args.is_empty()).then(|| args.join(" ") + "\n")
}

/// Lays out a TFTP root directory for a Raspberry Pi 500 or 500+, and serves
/// it if asked to.
struct NetbootStep {
    arch: Arch,
    profile: Profile,
    dir: PathBuf,
    cmdline: Option<String>,
    serve: Option<serve::ServeStep>,
}

impl NetbootStep {
    fn new(matches: &clap::ArgMatches) -> Result<Self> {
        let arch = Arch::from(matches);
        if arch != Arch::Aarch64 {
            return Err("netboot is only supported for aarch64: pass --arch aarch64".into());
        }
        let profile = Profile::from(matches);
        let dir = matches
            .get_one::<PathBuf>("dir")
            .cloned()
            .unwrap_or_else(|| workspace().join("target/netboot"));
        let cmdline = cmdline(matches);
        let serve = serve::ServeStep::new(matches, &workspace())?;

        Ok(Self { arch, profile, dir, cmdline, serve })
    }

    /// The firmware settings.  The kernel is linked to run at 0x80000, and
    /// `enable_uart` stays unset because setting it can move the console off
    /// the debug connector.  The header UART needs none, because the kernel
    /// brings up the PCIe link to RP1 and sets up the UART itself.  The kernel
    /// can't change the screen's depth, which would be 16 bits.
    fn config_txt() -> String {
        format!(
            "kernel={NETBOOT_KERNEL}\n\
             kernel_address=0x80000\n\
             device_tree={NETBOOT_DTB}\n\
             os_check=0\n\
             uart_2ndstage=1\n\
             framebuffer_depth=32\n"
        )
    }

    /// Writes the firmware's text files to `dir`: `config.txt`, and
    /// `cmdline.txt` with the text `cmdline`.  Without one an old `cmdline.txt` is
    /// removed, because the kernel would follow it.
    fn write_settings(dir: &Path, cmdline: Option<&str>) -> Result<()> {
        fs::write(dir.join("config.txt"), Self::config_txt())?;
        let path = dir.join(NETBOOT_CMDLINE);
        if let Some(cmdline) = cmdline {
            fs::write(path, cmdline)?;
        } else if let Err(e) = fs::remove_file(path)
            && e.kind() != io::ErrorKind::NotFound
        {
            return Err(e.into());
        }
        Ok(())
    }

    fn run(self) -> Result<()> {
        // The firmware unpacks a gzipped kernel, which it knows by its first
        // bytes and not by its name.
        let image = workspace().join(format!(
            "target/{}/{}/aarch64-qemu.gz",
            self.arch.target(),
            self.profile.dir()
        ));
        let dtb = workspace().join("aarch64/lib").join(NETBOOT_DTB);
        fs::create_dir_all(&self.dir)?;
        let dir = match self.serve {
            Some(_) => serve::check_root(&self.dir)?,
            None => fs::canonicalize(&self.dir)?,
        };
        fs::copy(&image, self.dir.join(NETBOOT_KERNEL))?;
        fs::copy(&dtb, self.dir.join(NETBOOT_DTB))?;
        Self::write_settings(&self.dir, self.cmdline.as_deref())?;

        println!("TFTP root: {}", dir.display());
        println!("  wrote {NETBOOT_KERNEL}");
        println!("  wrote {NETBOOT_DTB}");
        println!("  wrote config.txt");
        if self.cmdline.is_some() {
            println!("  wrote {NETBOOT_CMDLINE}");
        }
        println!();
        if let Some(serve) = self.serve {
            return serve.run(dir);
        }
        println!("Next steps (details in spike/hardware/H1.md):");
        println!("  1. Serve the TFTP root: run this again with --serve <ipv4>/<prefix-len>.");
        println!("  2. Add --uart <device> to see the console, and power on the Pi.");
        Ok(())
    }
}

/// Build r9 with only what starts it in memory, and make the image of a card with the rest.
fn make_card(matches: &clap::ArgMatches) -> Result<()> {
    let (arch, profile) = (Arch::Aarch64, Profile::from(matches));
    let verbose = verbose(matches);
    let image = matches.get_one::<PathBuf>("image").cloned();
    let image = image.unwrap_or_else(|| workspace().join("target/r9-sd.img"));
    let size = matches.get_one::<String>("size").unwrap();
    disk::card_sectors(&image, size, &workspace().join(CARD))?;
    BuildStep {
        arch,
        config: load_config(arch, matches),
        profile,
        doom: matches.get_one::<PathBuf>("doom").cloned(),
        is_core: true,
        verbose,
    }
    .run()?;
    DistStep { arch, profile, verbose }.run()?;

    let read = |path: PathBuf| fs::read(&path).map_err(|err| format!("{}: {err}", path.display()));
    let kernel = format!("target/{}/{}/aarch64-qemu.gz", arch.target(), profile.dir());
    let kernel = read(workspace().join(kernel))?;
    let dtb = read(workspace().join("aarch64/lib").join(NETBOOT_DTB))?;
    let config = NetbootStep::config_txt();
    let mut boot =
        vec![("config.txt", config.as_bytes()), (NETBOOT_DTB, &dtb), (NETBOOT_KERNEL, &kernel)];
    let cmdline = cmdline(matches);
    if let Some(cmdline) = &cmdline {
        boot.push((NETBOOT_CMDLINE, cmdline.as_bytes()));
    }
    println!("{}", disk::card(&image, size, &boot, &workspace().join(CARD))?);
    Ok(())
}

struct ExpandStep {
    arch: Arch,
    profile: Profile,
    verbose: bool,
}

impl ExpandStep {
    fn new(matches: &clap::ArgMatches) -> Self {
        let arch = Arch::from(matches);
        let profile = Profile::from(matches);
        let verbose = verbose(matches);

        Self { arch, profile, verbose }
    }

    fn run(self) -> Result<()> {
        build_user(self.arch, self.profile, None, false, self.verbose)?;

        let mut cmd = Command::new(cargo());
        cmd.current_dir(workspace());
        cmd.arg("rustc");
        cmd.arg("-Z").arg("build-std=core,alloc");
        cmd.arg("-p").arg(self.arch.to_string().to_lowercase());
        cmd.arg("--target").arg(format!("lib/{}.json", self.arch.target()));
        cmd.arg("--");
        cmd.arg("-Z").arg("unpretty=expanded");
        if self.profile == Profile::Release {
            cmd.arg("--release");
        }
        if self.verbose {
            println!("Executing {cmd:?}");
        }
        let status = annotated_status(&mut cmd)?;
        if !status.success() {
            return Err("build kernel failed".into());
        }
        Ok(())
    }
}

struct KasmStep {
    arch: Arch,
    profile: Profile,
    verbose: bool,
}

impl KasmStep {
    fn new(matches: &clap::ArgMatches) -> Self {
        let arch = Arch::from(matches);
        let profile = Profile::from(matches);
        let verbose = verbose(matches);

        Self { arch, profile, verbose }
    }

    fn run(self) -> Result<()> {
        build_user(self.arch, self.profile, None, false, self.verbose)?;

        let mut cmd = Command::new(cargo());
        cmd.current_dir(workspace());
        cmd.arg("rustc");
        cmd.arg("-Z").arg("build-std=core,alloc");
        cmd.arg("-p").arg(self.arch.to_string().to_lowercase());
        cmd.arg("--target").arg(format!("lib/{}.json", self.arch.target()));
        cmd.arg("--").arg("--emit").arg("asm");
        if self.profile == Profile::Release {
            cmd.arg("--release");
        }
        if self.verbose {
            println!("Executing {cmd:?}");
        }
        let status = annotated_status(&mut cmd)?;
        if !status.success() {
            return Err("build kernel failed".into());
        }
        Ok(())
    }
}

/// The slowest of port's unit tests under Miri, by what their names contain.
const MIRI_PORT_PARTS: [&str; 4] = ["devmnt::", "proc::tests::text::", "proc::", "syscall::"];

/// Run tests for the current host toolchain, and those of the aarch64 crate also on Linux
/// hosts of another architecture, under emulation.  The xtask tests need sockets and
/// processes, which Miri lacks, so they are left out when running under it, and so are the
/// aarch64 crate's on another host.
struct TestStep {
    json_output: bool,
    verbose: bool,
    miri: bool,
}

/// The packages whose tests run on the host.
const TESTED: [&str; 32] = [
    "port",
    "ninep",
    "heap",
    "memfs",
    "menu",
    "winfs",
    "input",
    "wintext",
    "command",
    "regexp",
    "sed",
    "sort",
    "ed",
    "edittext",
    "sam",
    "acme",
    "rc",
    "tools",
    "awk",
    "bc",
    "tar",
    "man",
    "password",
    "diskfs",
    "disktable",
    "fileserver",
    "cformat",
    "debug",
    "plumb",
    "plumber",
    "usb",
    "xtask",
];

impl TestStep {
    fn new(matches: &clap::ArgMatches) -> Self {
        let json_output = matches.get_flag("json");
        let verbose = verbose(matches);
        let miri = matches.get_flag("miri");

        Self { json_output, verbose, miri }
    }

    fn run(self) -> Result<()> {
        if self.miri {
            return self.run_miri();
        }

        let mut all_cmd_args = TESTED.map(|name| vec!["test", "--package", name]).to_vec();

        let rustup_state = RustupState::new();

        let arch = std::env::consts::ARCH;
        let target = rustup_state.std_supported_target(arch)?;
        let target = target.to_string();
        all_cmd_args.push(vec!["test", "--package", arch, "--bins", "--target", &target]);

        let mut vars = Vec::new();
        match cross::needed(arch, env::consts::OS) {
            cross::Need::Native => {}
            cross::Need::Emulated => {
                let path = env::var_os("PATH").unwrap_or_default();
                vars = cross::environment(
                    |var| env::var_os(var).is_some_and(|value| !value.is_empty()),
                    |program| cross::is_in_path(&path, program),
                )?;
                all_cmd_args.push(cross::TEST_ARGS.to_vec());
            }
            cross::Need::Impossible => {
                eprintln!("test: the aarch64 crate's tests don't run on this host");
            }
        }

        for cmd_args in all_cmd_args {
            let mut cmd = Command::new(cargo());
            cmd.current_dir(workspace());
            cmd.envs(vars.iter().copied());

            cmd.args(cmd_args);

            apply_to_test_step(&mut cmd);

            if self.json_output {
                cmd.arg("--message-format=json").arg("--quiet");
            }

            if self.verbose {
                println!("Executing {cmd:?}");
            }
            let status = annotated_status(&mut cmd)?;
            if !status.success() {
                return Err("test failed".into());
            }
        }
        Ok(())
    }

    /// What to test under Miri: the arguments for cargo and for the tests.
    /// Miri runs the tests of a process one after another, so port's are divided
    /// among several: each part has the tests that no part before it has.
    fn miri_runs(arch: &str, target: &str) -> Vec<(Vec<String>, Vec<String>)> {
        let strings = |args: &[&str]| args.iter().map(|arg| arg.to_string()).collect::<Vec<_>>();
        let mut runs = Vec::new();
        let mut skips = Vec::new();
        for part in MIRI_PORT_PARTS {
            let args = [strings(&[part]), skips.clone()].concat();
            runs.push((strings(&["--package", "port", "--lib"]), args));
            skips.extend(strings(&["--skip", part]));
        }
        runs.push((strings(&["--package", "port", "--lib"]), skips));
        runs.push((strings(&["--package", "port", "--test", "*"]), vec![]));
        runs.push((strings(&["--package", "port", "--doc"]), vec![]));
        runs.push((strings(&["--package", "ninep"]), vec![]));
        runs.push((strings(&["--package", "heap"]), vec![]));
        runs.push((strings(&["--package", "memfs"]), vec![]));
        runs.push((strings(&["--package", "winfs"]), vec![]));
        runs.push((strings(&["--package", "input"]), vec![]));
        runs.push((strings(&["--package", "wintext"]), vec![]));
        runs.push((strings(&["--package", "command"]), vec![]));
        runs.push((strings(&["--package", "regexp"]), vec![]));
        runs.push((strings(&["--package", "sed"]), vec![]));
        runs.push((strings(&["--package", "sort"]), vec![]));
        runs.push((strings(&["--package", "ed"]), vec![]));
        runs.push((strings(&["--package", "edittext"]), vec![]));
        runs.push((strings(&["--package", "sam"]), vec![]));
        runs.push((strings(&["--package", "acme"]), vec![]));
        runs.push((strings(&["--package", "rc"]), vec![]));
        runs.push((strings(&["--package", "tools"]), vec![]));
        runs.push((strings(&["--package", "awk"]), vec![]));
        runs.push((strings(&["--package", "man"]), vec![]));
        runs.push((strings(&["--package", "diskfs"]), vec![]));
        runs.push((strings(&["--package", "disktable"]), vec![]));
        runs.push((strings(&["--package", "fileserver"]), vec![]));
        runs.push((strings(&["--package", "cformat"]), vec![]));
        runs.push((strings(&["--package", "debug"]), vec![]));
        runs.push((strings(&["--package", "plumb"]), vec![]));
        runs.push((strings(&["--package", "plumber"]), vec![]));
        runs.push((strings(&["--package", "usb"]), vec![]));
        runs.push((strings(&["--package", arch, "--bins", "--target", target]), vec![]));
        runs
    }

    /// Run the tests under Miri, as many processes at a time as there are
    /// processors, and print what each says when it is done.
    fn run_miri(&self) -> Result<()> {
        let arch = std::env::consts::ARCH;
        if arch != "aarch64" {
            eprintln!("miri: the aarch64 crate's tests run only on an aarch64 host");
        }
        let rustup_state = RustupState::new();
        let target = rustup_state.std_supported_target(arch)?.to_string();
        let runs = Mutex::new(Self::miri_runs(arch, &target).into_iter());
        let failures = Mutex::new(Vec::new());
        let work = || {
            loop {
                let Some((args, test_args)) = runs.lock().unwrap().next() else { return };
                let mut cmd = Command::new(cargo());
                cmd.current_dir(workspace()).args(["miri", "test"]).args(&args);
                apply_to_test_step(&mut cmd);
                if self.json_output {
                    cmd.arg("--message-format=json").arg("--quiet");
                }
                cmd.arg("--").args(&test_args);
                if self.verbose {
                    println!("Executing {cmd:?}");
                }

                let name = [args, test_args].concat().join(" ");
                let start = Instant::now();
                let output = cmd.output();
                let mut failures = failures.lock().unwrap();
                match output {
                    Ok(output) => {
                        eprint!("{}", String::from_utf8_lossy(&output.stderr));
                        print!("{}", String::from_utf8_lossy(&output.stdout));
                        eprintln!("miri: {name}: {} s", start.elapsed().as_secs());
                        if !output.status.success() {
                            failures.push(name);
                        }
                    }
                    Err(err) => failures.push(format!("{name}: {err}")),
                }
            }
        };
        std::thread::scope(|scope| {
            for _ in 0..std::thread::available_parallelism().map_or(1, |n| n.get()) {
                scope.spawn(work);
            }
        });
        let failures = failures.into_inner().unwrap();
        if failures.is_empty() {
            Ok(())
        } else {
            Err(format!("test failed under miri: {}", failures.join(", ")).into())
        }
    }
}

struct ClippyStep {
    arch: Arch,
    config: Configuration,
    profile: Profile,
    verbose: bool,
}

impl ClippyStep {
    fn new(matches: &clap::ArgMatches) -> Self {
        let arch = Arch::from(matches);
        let config = load_config(arch, matches);
        let profile = Profile::from(matches);
        let verbose = verbose(matches);

        Self { arch, config, profile, verbose }
    }

    fn run(self) -> Result<()> {
        build_user(self.arch, self.profile, None, false, self.verbose)?;
        lint_user(self.arch, self.verbose)?;

        let mut cmd = Command::new(cargo());
        cmd.arg("clippy");

        apply_to_clippy_step(&mut cmd, &self.config);

        cmd.current_dir(workspace());
        cmd.arg("--workspace");
        exclude_other_arches(self.arch, &mut cmd);
        if self.profile == Profile::Release {
            cmd.arg("--release");
        }
        cmd.arg("--").arg("-Dwarnings");
        if self.verbose {
            println!("Executing {cmd:?}");
        }
        let status = annotated_status(&mut cmd)?;
        if !status.success() {
            return Err("clippy failed".into());
        }
        self.run_for_host()
    }

    /// Run clippy over what is built for the host, with its tests: xtask, the port and the
    /// libraries, and then the tests of the architecture's own crate.
    fn run_for_host(&self) -> Result<()> {
        let package = self.arch.package();
        let target = RustupState::new().std_supported_target(package)?.to_string();
        let mut shared = vec!["--workspace", "--all-targets"];
        for arch in [Arch::Aarch64, Arch::Riscv64, Arch::X86_64] {
            shared.extend(["--exclude", arch.package()]);
        }
        let own = vec!["--package", package, "--tests", "--target", &target];
        for args in [shared, own] {
            let mut cmd = Command::new(cargo());
            cmd.current_dir(workspace()).arg("clippy").args(args);
            apply_to_test_step(&mut cmd);
            cmd.arg("--").arg("-Dwarnings");
            if self.verbose {
                println!("Executing {cmd:?}");
            }
            if !annotated_status(&mut cmd)?.success() {
                return Err("clippy failed for the host".into());
            }
        }
        Ok(())
    }
}

/// Run check for all packages for all relevant toolchains.
/// The <arch>-unknown-linux-gnu targets that this needs are installed by
/// rust-toolchain.toml.
struct CheckStep {
    json_output: bool,
    verbose: bool,
}

impl CheckStep {
    fn new(matches: &clap::ArgMatches) -> Self {
        let json_output = matches.get_flag("json");
        let verbose = verbose(matches);

        Self { json_output, verbose }
    }

    fn run(self) -> Result<()> {
        build_user(Arch::Aarch64, Profile::Debug, None, false, false)?;

        // To run check for bins and lib we use the default toolchain, which has
        // been set to the OS-independent arch toolchain in each Cargo.toml file.
        // The same applies to tests and benches for non-arch-specific lib packages.
        let bins_lib_package_cmd_args = vec![
            vec![
                "check".to_string(),
                "--package".to_string(),
                "aarch64".to_string(),
                "--bins".to_string(),
            ],
            vec![
                "check".to_string(),
                "--package".to_string(),
                "riscv64".to_string(),
                "--bins".to_string(),
            ],
            vec![
                "check".to_string(),
                "--package".to_string(),
                "x86_64".to_string(),
                "--bins".to_string(),
            ],
            vec![
                "check".to_string(),
                "--package".to_string(),
                "port".to_string(),
                "--lib".to_string(),
                "--tests".to_string(),
                "--benches".to_string(),
            ],
        ];

        let rustup_state = RustupState::new();

        // However, running check for tests and benches in arch packages requires
        // that we use a toolchain with `std`, so we need an OS-specific toolchain.
        // If the arch matches that of the current toolchain, then that will be used
        // for check.  Otherwise we'll always default to <arch>-unknown-linux-gnu.
        let mut benches_tests_package_cmd_args = Vec::new();

        for arch in ["aarch64", "riscv64", "x86_64"] {
            let target = rustup_state.std_supported_target(arch)?;

            benches_tests_package_cmd_args.push(vec![
                "check".to_string(),
                "--package".to_string(),
                arch.to_string(),
                "--tests".to_string(),
                "--benches".to_string(),
                "--target".to_string(),
                target.to_string(),
            ]);
        }

        for cmd_args in [bins_lib_package_cmd_args, benches_tests_package_cmd_args].concat() {
            let mut cmd = Command::new(cargo());
            cmd.args(cmd_args);
            apply_to_check_step(&mut cmd);

            if self.json_output {
                cmd.arg("--message-format=json").arg("--quiet");
            }
            cmd.current_dir(workspace());

            if self.verbose {
                println!("Executing {cmd:?}");
            }
            let status = annotated_status(&mut cmd)?;
            if !status.success() {
                return Err("check failed".into());
            }
        }
        Ok(())
    }
}

struct CleanStep {}

impl CleanStep {
    fn new() -> Self {
        Self {}
    }

    fn run(self) -> Result<()> {
        let mut cmd = Command::new(cargo());
        cmd.current_dir(workspace());
        cmd.arg("clean");
        let status = annotated_status(&mut cmd)?;
        if !status.success() {
            return Err("clean failed".into());
        }
        Ok(())
    }
}

fn workspace() -> PathBuf {
    Path::new(&env!("CARGO_MANIFEST_DIR")).ancestors().nth(1).unwrap().to_path_buf()
}

/// Exclude architectures other than the one being built
fn exclude_other_arches(arch: Arch, cmd: &mut Command) {
    match arch {
        Arch::Aarch64 => {
            cmd.arg("--exclude").arg("riscv64");
            cmd.arg("--exclude").arg("x86_64");
        }
        Arch::Riscv64 => {
            cmd.arg("--exclude").arg("aarch64");
            cmd.arg("--exclude").arg("x86_64");
        }
        Arch::X86_64 => {
            cmd.arg("--exclude").arg("aarch64");
            cmd.arg("--exclude").arg("riscv64");
        }
    }
}

/// Annotates the error result with the calling binary's name.
fn annotated_status(cmd: &mut Command) -> Result<process::ExitStatus> {
    Ok(cmd.status().map_err(|e| format!("{}: {}", cmd.get_program().to_string_lossy(), e))?)
}

/// Runs `cmd`, which must succeed, and returns what it prints.
fn output_text(cmd: &mut Command, verbose: bool) -> Result<String> {
    if verbose {
        println!("Executing {cmd:?}");
    }
    let program = cmd.get_program().to_string_lossy().into_owned();
    let output = cmd.stderr(Stdio::inherit()).output().map_err(|e| format!("{program}: {e}"))?;
    if !output.status.success() {
        return Err(format!("{program} failed").into());
    }
    Ok(String::from_utf8_lossy(&output.stdout).into_owned())
}

#[cfg(test)]
mod tests {
    use super::*;
    use testdir::TestDir;

    const CONFIG: &str = "kernel=kernel_2712.img\n\
                          kernel_address=0x80000\n\
                          device_tree=bcm2712-rpi-500.dtb\n\
                          os_check=0\n\
                          uart_2ndstage=1\n\
                          framebuffer_depth=32\n";

    /// A library's tests would otherwise never run, with nobody told.
    #[test]
    fn every_library_with_tests_is_tested() {
        fn has_tests(path: &Path) -> bool {
            if path.is_dir() {
                return fs::read_dir(path).unwrap().any(|entry| has_tests(&entry.unwrap().path()));
            }
            path.extension().is_some_and(|extension| extension == "rs")
                && fs::read_to_string(path).unwrap().contains("#[test]")
        }
        let libraries = Path::new(env!("CARGO_MANIFEST_DIR")).join("../lib");
        for entry in fs::read_dir(libraries).unwrap() {
            let entry = entry.unwrap();
            let name = entry.file_name().into_string().unwrap();
            let is_tested = TESTED.contains(&name.as_str());
            assert!(is_tested || !has_tests(&entry.path().join("src")), "{name} is not tested");
        }
    }

    #[test]
    fn a_toolchains_tool_is_found_whatever_its_host_is_called() {
        for host in ["aarch64-apple-darwin", "x86_64-unknown-linux-gnu"] {
            let dir = TestDir::new(&format!("tool-{host}"));
            fs::create_dir_all(dir.path().join("aarch64-unknown-none/lib")).unwrap();
            fs::create_dir_all(dir.path().join("etc")).unwrap();
            fs::write(dir.path().join("components"), "").unwrap();
            assert_eq!(toolchain_tool(dir.path(), "llvm-objdump"), None);
            let bin = dir.path().join(host).join("bin");
            fs::create_dir_all(&bin).unwrap();
            fs::write(bin.join("llvm-objcopy"), "").unwrap();
            assert_eq!(toolchain_tool(dir.path(), "llvm-objdump"), None);
            assert_eq!(toolchain_tool(dir.path(), "llvm-objcopy"), Some(bin.join("llvm-objcopy")));
        }
        assert_eq!(toolchain_tool(Path::new("/nowhere/at/all"), "llvm-objcopy"), None);
    }

    #[test]
    fn a_tree_is_archived_by_its_paths() {
        let dir = TestDir::new("archive");
        for path in ["rc/lib", "rc/bin", ".git"] {
            fs::create_dir_all(dir.path().join(path)).unwrap();
        }
        for path in ["rc/lib/profile", "rc/bin/lc", ".git/x", "rc/.DS_Store", "motd"] {
            fs::write(dir.path().join(path), path).unwrap();
        }
        let mut files = Vec::from([("bin/rc".to_string(), Vec::new())]);
        add_tree(dir.path(), "", &mut files).unwrap();
        let paths: Vec<&str> = files.iter().map(|(path, _)| path.as_str()).collect();
        assert_eq!(paths, ["bin/rc", "motd", "rc/bin/lc", "rc/lib/profile"]);
        assert_eq!(files[2].1, b"rc/bin/lc");
        assert!(add_tree(&dir.path().join("none"), "", &mut files).is_err());
    }

    #[test]
    fn the_core_is_apart_from_the_rest() {
        let file = |path: &str| (path.to_string(), path.as_bytes().to_vec());
        let all = ["bin/ed", "bin/rc", "lib/motd", "rc/bin/lc", "lib/doom1.wad", "lib/man/1/ls"]
            .map(file);
        let mut core = all.to_vec();
        let rest = split(&mut core);
        let paths = |files: &[ArchiveFile]| files.iter().map(|(path, _)| path.clone()).collect();
        let (core_paths, rest_paths): (Vec<_>, Vec<_>) = (paths(&core), paths(&rest));
        assert_eq!(core_paths, ["bin/rc", "lib/motd", "rc/bin/lc", BUILD]);
        assert_eq!(rest_paths, ["bin/ed", "lib/doom1.wad", "lib/man/1/ls", BUILD]);
        assert_eq!(core.last(), rest.last());
        let mut other = all.to_vec();
        other[0].1.push(0);
        assert_ne!(split(&mut other).last(), rest.last());

        let dir = TestDir::new("card");
        let card = dir.path().join("card");
        write_tree(&card, &core).unwrap();
        write_tree(&card, &rest).unwrap();
        assert!(!card.join("bin/rc").exists());
        assert_eq!(fs::read(card.join("bin/ed")).unwrap(), b"bin/ed");
        assert_eq!(fs::metadata(card.join("bin/ed")).unwrap().permissions().mode() & 0o777, 0o755);
    }

    #[test]
    fn every_program_of_the_core_is_there() {
        for name in CORE {
            assert!(workspace().join("user").join(name).join("src/main.rs").is_file(), "{name}");
        }
    }

    #[test]
    fn a_path_of_the_archive_is_there_once() {
        let long = "a".repeat(crate::bootfs::BOOTFS_PATH_MAX);
        let longer = format!("{long}a");
        for (paths, is_right) in [
            (&["bin/rc", "rc/bin/rc", "bin/rcs", &long][..], true),
            (&["bin/rc", "lib/motd", "bin/rc"], false),
            (&["bin/rc", "bin/rc/x"], false),
            (&["bin/rc/x", "bin/rc"], false),
            (&[&longer], false),
        ] {
            let files: Vec<_> = paths.iter().map(|path| (path.to_string(), Vec::new())).collect();
            assert_eq!(check_paths(&files).is_ok(), is_right, "{paths:?}");
        }
    }

    #[test]
    fn the_options_make_the_boot_arguments() {
        for command in [netboot_command, image_command] {
            let made = |args: &[&str]| {
                let args = [""].iter().chain(args);
                cmdline(&command().try_get_matches_from(args).unwrap())
            };
            assert_eq!(made(&[]), None);
            let console = "console=serial0 console=uart0";
            assert_eq!(made(&["--header-uart"]), Some(format!("{console}\n")));
            assert_eq!(made(&["--no-windows"]), Some("windows=no\n".into()));
            let both = made(&["--no-windows", "--header-uart"]);
            assert_eq!(both, Some(format!("{console} windows=no\n")));
        }
    }

    #[test]
    fn qemu_gives_the_kernel_boot_arguments_only_when_asked() {
        for machine in [Machine::Virt, Machine::Raspi4b] {
            let args = |no_windows| machine_qemu_args(machine, None, no_windows).unwrap();
            assert!(args(false).iter().all(|arg| arg != "-append"));
            assert!(args(true).ends_with(&["-append", "windows=no"].map(String::from)));
        }
    }

    #[test]
    fn the_boot_arguments_are_written_and_removed() {
        let dir = TestDir::new("settings");
        let config = || fs::read_to_string(dir.path().join("config.txt")).unwrap();
        let cmdline = || tftp::resolve(dir.path(), b"cmdline.txt");

        NetbootStep::write_settings(dir.path(), None).unwrap();
        assert_eq!(config(), CONFIG);
        assert!(cmdline().is_err());

        NetbootStep::write_settings(dir.path(), Some("windows=no\n")).unwrap();
        assert_eq!(config(), CONFIG);
        assert_eq!(fs::read_to_string(cmdline().unwrap()).unwrap(), "windows=no\n");

        NetbootStep::write_settings(dir.path(), None).unwrap();
        assert_eq!(config(), CONFIG);
        assert!(cmdline().is_err());
    }
}
