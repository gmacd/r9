//! A client of QEMU's gdb stub, by the GDB Remote Serial Protocol of the GDB manual: enough to
//! stop a machine, look at its CPUs and set what they do next.

use crate::Result;
use std::{
    io::{Read, Write},
    os::unix::net::UnixStream,
    path::Path,
    time::Duration,
};

/// How long the stub may take to answer.
const ANSWER: Duration = Duration::from_secs(60);

/// The numbers of an aarch64 CPU's pc and cpsr, by which the stub has its registers in
/// order: 31 general ones and sp come before, of 8 bytes each as the pc is.
const FP: usize = 29;
const SP: usize = 31;
const PC: usize = 32;
const PSTATE_AT: usize = 8 * (PC + 1);

/// What a CPU is about to do.
#[derive(Clone, Copy, Debug, Default, PartialEq)]
pub struct State {
    pub fp: u64,
    pub sp: u64,
    pub pc: u64,
    pub pstate: u32,
}

/// A machine, which stands still but while [`run`](Gdb::run) has it go on.
pub struct Gdb {
    stream: UnixStream,
    /// The stub's name for each CPU, in their order.
    threads: Vec<String>,
}

impl Gdb {
    /// Connect to the stub at `path`, which stops the machine.
    pub fn connect(path: &Path) -> Result<Gdb> {
        let stream = UnixStream::connect(path)?;
        stream.set_read_timeout(Some(ANSWER))?;
        let mut gdb = Gdb { stream, threads: Vec::new() };
        // The stub sets single registers only for a client that has asked what there are.
        gdb.ask("qXfer:features:read:target.xml:0,ffb")?;
        let mut answer = gdb.ask("qfThreadInfo")?;
        while let Some(names) = answer.strip_prefix('m') {
            gdb.threads.extend(names.split(',').map(String::from));
            answer = gdb.ask("qsThreadInfo")?;
        }
        Ok(gdb)
    }

    /// Have all CPUs go on for `time`.
    pub fn run(&mut self, time: Duration) -> Result<()> {
        self.send("c")?;
        std::thread::sleep(time);
        self.stream.write_all(&[3])?;
        self.receive().map(|_| ())
    }

    /// Have all CPUs go on until one is at `at`, before it runs what is there.  The others may be
    /// anywhere.
    pub fn run_to(&mut self, at: u64) -> Result<()> {
        self.order(&format!("Z0,{at:x},4"))?;
        self.ask("c").map_err(|err| format!("no cpu came to {at:x}: {err}"))?;
        self.order(&format!("z0,{at:x},4"))
    }

    /// Have the CPU `cpu` run one instruction while the others stand still.
    pub fn step(&mut self, cpu: usize) -> Result<()> {
        let order = format!("vCont;s:{}", self.threads[cpu]);
        self.ask(&order).map(|_| ())
    }

    /// The state of each CPU.
    pub fn states(&mut self) -> Result<Vec<State>> {
        (0..self.threads.len())
            .map(|cpu| {
                self.select(cpu)?;
                let answer = self.ask("g")?;
                state(&answer).ok_or_else(|| format!("no registers in {answer:?}").into())
            })
            .collect()
    }

    /// Have the CPU `cpu` go on at `pc`.
    pub fn set_pc(&mut self, cpu: usize, pc: u64) -> Result<()> {
        self.set(cpu, PC, pc)?;
        match self.states()?[cpu].pc {
            now if now == pc => Ok(()),
            now => {
                Err(format!("cpu {cpu} is at {now:x} and not at {pc:x}, where it was set").into())
            }
        }
    }

    /// Set x29 of the CPU `cpu`, which points to the newest record of its stack.
    pub fn set_fp(&mut self, cpu: usize, fp: u64) -> Result<()> {
        self.set(cpu, FP, fp)
    }

    pub fn set_sp(&mut self, cpu: usize, sp: u64) -> Result<()> {
        self.set(cpu, SP, sp)
    }

    fn set(&mut self, cpu: usize, register: usize, value: u64) -> Result<()> {
        self.select(cpu)?;
        self.order(&format!("P{register:x}={}", hex(&value.to_le_bytes())))
    }

    /// Write `bytes` at the virtual address `at` of CPU 0, though it may be only to read.
    pub fn write(&mut self, at: u64, bytes: &[u8]) -> Result<()> {
        self.select(0)?;
        self.order(&format!("M{at:x},{:x}:{}", bytes.len(), hex(bytes)))
    }

    /// Read `N` words of 8 bytes at the virtual address `at` of the CPU `cpu`.
    pub fn read<const N: usize>(&mut self, cpu: usize, at: u64) -> Result<[u64; N]> {
        self.select(cpu)?;
        let answer = self.ask(&format!("m{at:x},{:x}", 8 * N))?;
        let bytes = bytes(&answer).filter(|bytes| bytes.len() == 8 * N);
        let bytes = bytes.ok_or_else(|| format!("no memory at {at:x}: {answer:?}"))?;
        Ok(std::array::from_fn(|word| {
            u64::from_le_bytes(bytes[8 * word..][..8].try_into().expect("eight bytes"))
        }))
    }

    fn select(&mut self, cpu: usize) -> Result<()> {
        let order = format!("Hg{}", self.threads[cpu]);
        self.order(&order)
    }

    fn order(&mut self, order: &str) -> Result<()> {
        match self.ask(order)?.as_str() {
            "OK" => Ok(()),
            answer => Err(format!("the gdb stub answers {answer:?} to {order}").into()),
        }
    }

    fn ask(&mut self, question: &str) -> Result<String> {
        self.send(question)?;
        self.receive()
    }

    fn send(&mut self, text: &str) -> Result<()> {
        Ok(self.stream.write_all(packet(text).as_bytes())?)
    }

    /// The text of the next packet, past the stub's acknowledgements.
    fn receive(&mut self) -> Result<String> {
        while self.byte()? != b'$' {}
        let mut text = Vec::new();
        loop {
            match self.byte()? {
                b'#' => break,
                byte => text.push(byte),
            }
        }
        self.byte()?;
        self.byte()?;
        self.stream.write_all(b"+")?;
        Ok(String::from_utf8_lossy(&text).into_owned())
    }

    fn byte(&mut self) -> Result<u8> {
        let mut byte = [0];
        self.stream.read_exact(&mut byte)?;
        Ok(byte[0])
    }
}

/// `text` between its mark and its checksum.
fn packet(text: &str) -> String {
    let sum = text.bytes().fold(0u8, u8::wrapping_add);
    format!("${text}#{sum:02x}")
}

fn hex(bytes: &[u8]) -> String {
    bytes.iter().map(|byte| format!("{byte:02x}")).collect()
}

/// The bytes that `digits` are in hexadecimal.
fn bytes(digits: &str) -> Option<Vec<u8>> {
    let byte = |at| u8::from_str_radix(digits.get(at..at + 2)?, 16).ok();
    (0..digits.len()).step_by(2).map(byte).collect()
}

/// The state in `registers`, all of a CPU's in hexadecimal.
fn state(registers: &str) -> Option<State> {
    let bytes = |at: usize, len: usize| bytes(registers.get(2 * at..2 * (at + len))?);
    let word = |register| Some(u64::from_le_bytes(bytes(8 * register, 8)?.try_into().ok()?));
    let pstate = u32::from_le_bytes(bytes(PSTATE_AT, 4)?.try_into().ok()?);
    Some(State { fp: word(FP)?, sp: word(SP)?, pc: word(PC)?, pstate })
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn a_packet_ends_with_its_checksum() {
        assert_eq!(packet("OK"), "$OK#9a");
        assert_eq!(packet("P20=00"), "$P20=00#4f");
    }

    #[test]
    fn a_state_is_read_from_the_registers() {
        let registers = "00".repeat(256) + "7868090000 80ffff".replace(' ', "").as_str();
        assert_eq!(state(&(registers.clone() + "c5")), None);
        let expected = State { fp: 0, sp: 0, pc: 0xffff_8000_0009_6878, pstate: 0x6000_03c5 };
        assert_eq!(state(&(registers + "c5030060" + "00")), Some(expected));
    }
}
