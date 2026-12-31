//! The processes that look at files, as the program around a [`Plumber`] knows them.

use alloc::vec::Vec;

use crate::Plumber;

/// The processes that have not given their answers, each with what the program has of it.
///
/// Each has a token, a byte with which it says that it has an answer.
pub struct Looks<P> {
    looks: Vec<Look<P>>,
    token: u8,
}

struct Look<P> {
    id: u32,
    token: u8,
    process: P,
}

/// The least token.
const TOKENS: u8 = 128;

impl<P> Default for Looks<P> {
    fn default() -> Looks<P> {
        Looks { looks: Vec::new(), token: TOKENS }
    }
}

impl<P> Looks<P> {
    /// A token for another process, of 128 or more, which none of these has.
    pub fn token(&mut self) -> u8 {
        loop {
            self.token = self.token.wrapping_add(1) | TOKENS;
            if self.looks.iter().all(|look| look.token != self.token) {
                return self.token;
            }
        }
    }

    /// `process` was given `token`, and looks for `id`.
    pub fn add(&mut self, id: u32, token: u8, process: P) {
        self.looks.push(Look { id, token, process });
    }

    /// The process with this token, and what it looks for, unless it was killed: it has its answer.
    pub fn answered(&mut self, token: u8) -> Option<(u32, P)> {
        let at = self.looks.iter().position(|look| look.token == token)?;
        let look = self.looks.swap_remove(at);
        Some((look.id, look.process))
    }

    /// The process that looks for `id`, which is to be killed.  If it has given its answer there is
    /// none, and `plumber` is told so.
    pub fn killed(&mut self, id: u32, plumber: &mut Plumber) -> Option<P> {
        let Some(at) = self.looks.iter().position(|look| look.id == id) else {
            plumber.gone(id);
            return None;
        };
        Some(self.looks.swap_remove(at).process)
    }
}
