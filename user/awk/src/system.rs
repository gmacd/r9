//! What a program reads, writes and starts, by the kernel.

use alloc::string::{String, ToString};
use alloc::vec::Vec;

use awk::{Function, System, status};
use libr9::{Error, File, Forked, OCEXEC, OREAD};

/// How much is read at once.
const BLOCK_LEN: usize = 8 * 1024;

const NANOSECONDS: f64 = 1e9;

#[derive(Default)]
pub struct Kernel {
    /// The ends of pipes to commands that are open, which no other command may have.
    pipes: Vec<u64>,
    /// The commands that ended while another was waited for.
    ended: Vec<(u64, f64)>,
}

/// A file or an end of a pipe, and the command at the other end if there is one.
pub struct Stream {
    file: File,
    child: Option<u64>,
}

/// Which end of a pipe a command has.
#[derive(Clone, Copy)]
enum End {
    Input,
    Output,
}

fn path(name: &[u8]) -> Result<&str, String> {
    core::str::from_utf8(name).map_err(|_| "a name that isn't text".into())
}

fn said(err: Error) -> String {
    err.to_string()
}

impl Kernel {
    /// Start `rc` with `command`, and with `end` of a pipe if there is one.
    fn start(&self, command: &str, end: Option<(File, End)>) -> Result<u64, String> {
        match libr9::fork(libr9::RFPROC | libr9::RFFDG).map_err(said)? {
            Forked::Parent(child) => Ok(child),
            Forked::Child => {
                if let Some((file, end)) = end {
                    let fd = match end {
                        End::Input => 0,
                        End::Output => 1,
                    };
                    file.dup_to(fd).unwrap_or_else(|err| libr9::fail("dup", err));
                }
                for &pipe in &self.pipes {
                    let _ = libr9::close(pipe);
                }
                libr9::exec("/bin/rc", &["-c", command]);
                libr9::fail("/bin/rc", libr9::last_error())
            }
        }
    }

    /// Start `command` with `end` of a pipe, and return the other.
    fn connect(&mut self, command: &[u8], end: End) -> Result<Stream, String> {
        let command = path(command)?;
        let (file, theirs) = File::pipe().map_err(said)?;
        self.pipes.push(file.fd());
        let child = self.start(command, Some((theirs, end)));
        if child.is_err() {
            self.pipes.pop();
        }
        Ok(Stream { file, child: Some(child?) })
    }

    /// Wait for the command `child`, and return its status.
    fn wait(&mut self, child: u64) -> Result<f64, String> {
        loop {
            if let Some(at) = self.ended.iter().position(|(pid, _)| *pid == child) {
                return Ok(self.ended.swap_remove(at).1);
            }
            match libr9::wait() {
                Ok(ended) => self.ended.push((ended.pid, status(&ended.status))),
                Err(err) if err.is_interrupted() => {}
                Err(err) => return Err(said(err)),
            }
        }
    }

    fn close(&mut self, stream: Stream) -> f64 {
        let Stream { file, child } = stream;
        self.pipes.retain(|pipe| *pipe != file.fd());
        let closed = file.close();
        let status = child.map_or(Ok(0.0), |child| self.wait(child));
        if closed.is_ok() { status.unwrap_or(-1.0) } else { -1.0 }
    }
}

impl System for Kernel {
    type Input = Stream;
    type Output = Stream;

    fn stdin(&mut self) -> Stream {
        Stream { file: File::stdin(), child: None }
    }

    fn open(&mut self, name: &[u8]) -> Result<Stream, String> {
        let file = File::open(path(name)?, OREAD | OCEXEC).map_err(said)?;
        Ok(Stream { file, child: None })
    }

    fn create(&mut self, name: &[u8], is_append: bool) -> Result<Stream, String> {
        let name = path(name)?;
        let file = if is_append {
            File::append_with(name, OCEXEC, 0o666)
        } else {
            File::create(name, libr9::OWRITE | OCEXEC, 0o666)
        };
        Ok(Stream { file: file.map_err(said)?, child: None })
    }

    fn read_from(&mut self, command: &[u8]) -> Result<Stream, String> {
        self.connect(command, End::Output)
    }

    fn write_to(&mut self, command: &[u8]) -> Result<Stream, String> {
        self.connect(command, End::Input)
    }

    fn read(&mut self, input: &mut Stream, bytes: &mut Vec<u8>) -> Result<bool, String> {
        let start = bytes.len();
        bytes.extend_from_slice(&[0; BLOCK_LEN]);
        let len = input.file.read(&mut bytes[start..]);
        bytes.truncate(start + *len.as_ref().unwrap_or(&0));
        len.map(|len| len > 0).map_err(said)
    }

    fn write(&mut self, output: &mut Stream, bytes: &[u8]) -> Result<(), String> {
        output.file.write(bytes).map_err(said)
    }

    fn write_stdout(&mut self, bytes: &[u8]) -> Result<(), String> {
        File::stdout().write(bytes).map_err(said)
    }

    fn write_stderr(&mut self, bytes: &[u8]) -> Result<(), String> {
        File::from_fd(2).write(bytes).map_err(said)
    }

    fn close_input(&mut self, input: Stream) -> f64 {
        self.close(input)
    }

    fn close_output(&mut self, output: Stream) -> f64 {
        self.close(output)
    }

    fn run(&mut self, command: &[u8]) -> Result<f64, String> {
        let child = self.start(path(command)?, None)?;
        self.wait(child)
    }

    fn warn(&mut self, message: &str) {
        libr9::eprintln!("awk: {message}");
    }

    fn time(&mut self) -> f64 {
        let seconds = libr9::nsec() as f64 / NANOSECONDS;
        seconds - seconds % 1.0
    }

    fn compute(&mut self, function: Function, x: f64, y: f64) -> f64 {
        match function {
            Function::Atan2 => atan2(x, y),
            Function::Cos => cos(x),
            Function::Exp => exp(x),
            Function::Log => log(x),
            Function::Power => pow(x, y),
            Function::Sin => sin(x),
            Function::Sqrt => sqrt(x),
        }
    }
}

// SAFETY: the compiler's runtime library, which every program is linked with, has these with C's
// signatures, and they take any number.
unsafe extern "C" {
    safe fn atan2(y: f64, x: f64) -> f64;
    safe fn cos(x: f64) -> f64;
    safe fn exp(x: f64) -> f64;
    safe fn log(x: f64) -> f64;
    safe fn pow(x: f64, y: f64) -> f64;
    safe fn sin(x: f64) -> f64;
    safe fn sqrt(x: f64) -> f64;
}
