//! Which block device may be written to: a card of r9's in a reader, and no other disk of this machine.

use std::{fs, path::Path};

use crate::Result;

/// Where Linux tells of its devices, and of what is mounted.
pub const SYS: &str = "/sys";
pub const MOUNTS: &str = "/proc/self/mountinfo";

/// The number of the device `rdev` as Linux writes it.
pub fn number(rdev: u64) -> String {
    let major = rdev >> 8 & 0xfff | rdev >> 32 & 0xffff_f000;
    let minor = rdev & 0xff | rdev >> 12 & 0xffff_ff00;
    format!("{major}:{minor}")
}

/// What the device with the number `number` is called and how it is connected, or an error unless it is a whole disk that can
/// be taken out, of which nothing is mounted.  `sys` and `mounts` are what [`SYS`] and [`MOUNTS`] have.
pub fn check(sys: &Path, mounts: &str, number: &str) -> Result<String> {
    let dir = sys.join("dev/block").join(number);
    let dir = fs::canonicalize(dir).map_err(|_| "nothing is known of this device")?;
    let read = |name: &str| {
        fs::read_to_string(dir.join(name)).map(|text| text.trim().to_string()).unwrap_or_default()
    };
    if dir.join("partition").exists() {
        return Err("a part of a disk: name the whole card".into());
    }
    if read("removable") != "1" && read("device/type") != "SD" {
        return Err("not a card that can be taken out".into());
    }
    let mut numbers = vec![number.to_string()];
    for entry in fs::read_dir(&dir)? {
        let part = entry?.path();
        if part.join("partition").exists() {
            numbers.push(fs::read_to_string(part.join("dev"))?.trim().to_string());
        }
    }
    for line in mounts.lines() {
        let mut fields = line.split(' ').skip(2);
        let is_part = fields.next().is_some_and(|number| numbers.iter().any(|own| own == number));
        if is_part {
            let place = fields.nth(1).unwrap_or("somewhere");
            return Err(format!("mounted at {place}: umount it first").into());
        }
    }
    let name = dir.file_name().unwrap_or_default().to_string_lossy();
    let kinds = ["device/vendor", "device/model", "device/name"].map(read);
    let kinds: Vec<_> = kinds.into_iter().filter(|kind| !kind.is_empty()).collect();
    let kinds = if kinds.is_empty() { "no name".into() } else { kinds.join(" ") };
    Ok(format!("{name}, {}, {kinds}", bus(&dir)))
}

/// The bus that the disk `dir` is on, by the names of the devices that it is below.
fn bus(dir: &Path) -> &'static str {
    let is_below = |start: &str| {
        dir.iter().filter_map(|part| part.to_str()).any(|part| {
            part.strip_prefix(start)
                .is_some_and(|rest| rest.starts_with(|c: char| c.is_ascii_digit()))
        })
    };
    ["usb", "mmc", "ata", "nvme"].into_iter().find(|bus| is_below(bus)).unwrap_or("bus not known")
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::testdir::TestDir;

    #[test]
    fn a_number_is_as_linux_writes_it() {
        assert_eq!(number(0x810), "8:16");
        assert_eq!(number(0x10302), "259:2");
        assert_eq!(number(0x10_0801), "8:257");
    }

    #[test]
    fn the_bus_is_named() {
        for (path, name) in [
            ("/sys/devices/pci0000:00/0000:00:14.0/usb2/2-1/2-1:1.0/host6/block/sdb", "usb"),
            ("/sys/devices/pci0000:00/0000:00:1d.0/mmc_host/mmc0/mmc0:aaaa/block/mmcblk0", "mmc"),
            ("/sys/devices/pci0000:00/0000:00:17.0/ata1/host0/block/sda", "ata"),
            ("/sys/devices/usbx/block/sdb", "bus not known"),
        ] {
            assert_eq!(bus(Path::new(path)), name, "{path}");
        }
    }

    /// Only a whole card that nothing has mounted is let through.
    #[test]
    fn only_a_card_that_is_not_in_use_may_be_written() {
        let dir = TestDir::new("device");
        let sys = dir.path();
        let put = |path: &str, text: &str| {
            let path = sys.join("dev/block").join(path);
            fs::create_dir_all(path.parent().unwrap()).unwrap();
            fs::write(path, text).unwrap();
        };
        for (number, removable) in
            [("8:0", "0\n"), ("8:16", "1\n"), ("179:0", "0\n"), ("179:8", "0\n")]
        {
            put(&format!("{number}/removable"), removable);
            put(&format!("{number}/dev"), number);
        }
        put("8:16/device/vendor", "Generic \n");
        put("8:16/device/model", "SD card reader  \n");
        put("8:16/sdb1/partition", "1\n");
        put("8:16/sdb1/dev", "8:17\n");
        put("8:17/partition", "1\n");
        put("179:0/device/type", "SD\n");
        put("179:0/device/name", "SC16G\n");
        put("179:8/device/type", "MMC\n");
        let root = "44 1 8:2 / / rw shared:1 - ext4 /dev/sda2 rw\n";
        let card = "90 44 8:17 / /media/boot rw shared:2 - vfat /dev/sdb1 rw\n";
        let check =
            |number: &str, mounts: &str| check(sys, mounts, number).map_err(|err| err.to_string());
        assert_eq!(check("8:16", root).unwrap(), "8:16, bus not known, Generic SD card reader");
        assert_eq!(check("179:0", root).unwrap(), "179:0, bus not known, SC16G");
        for (number, mounts, error) in [
            ("8:0", root, "not a card that can be taken out"),
            ("179:8", root, "not a card that can be taken out"),
            ("8:17", root, "a part of a disk: name the whole card"),
            ("9:9", root, "nothing is known of this device"),
            ("8:16", &[root, card].concat(), "mounted at /media/boot: umount it first"),
            ("8:16", "90 44 8:16 / /mnt rw - vfat /dev/sdb rw", "mounted at /mnt: umount it first"),
        ] {
            assert_eq!(check(number, mounts).unwrap_err(), error, "{number}");
        }
    }
}
