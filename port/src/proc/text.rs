//! The text of programs, which every process that runs the same file shares.
//!
//! A [`Text`] is the pages of all the segments of one image that execute.  It is read
//! before any address space maps it, and from then on nobody can write it.  Each process
//! that runs it has a [`Hold`], and so has an exec that loads it.  A space is freed, or the
//! text unmapped from it, before the hold that goes with it is dropped.
//!
//! The texts that others may take are in one table, each for as long as somebody has a hold
//! on it: the kernel keeps no text that nobody runs.  A text is found by its [`Edition`],
//! which is the file and the version of what it holds, and by the headers of its segments.
//! One is offered only once it is complete, its version has been seen to be the same before
//! and after all the reads, and the instruction caches are done with it.
//!
//! The table's lock is a leaf.  A text is found and held in one step under it, and a hold is
//! given up under it, which also decides whether it was the last: then the text leaves the
//! table in the same step.  The pages are freed after that, with no lock held.  A hold is
//! cloned without the lock, since a text that has one more hold than the one being dropped
//! is not at its last.
//!
//! No load waits for another.  Two that read the same file at once both read it all, and the
//! second to offer its text takes the first one's and frees its own.

use super::exec::{Image, read_some};
use crate::arch::AddrSpace;
use crate::chan::{Chan, Place};
use crate::dev::ERR_NOMEM;
use crate::elf::{Load, PF_X};
use crate::mcslock::IrqLock;
use crate::segment::{Kind, MAX_SEGMENTS, Perms};
use crate::shared::Shared;
use alloc::sync::Arc;
use core::fmt;

/// The most texts that others may take at once.  One that finds no room is not shared.
pub(super) const NTEXT: usize = super::NPROC;

static TEXTS: IrqLock<[Option<Arc<Text>>; NTEXT]> = IrqLock::new("texts", [const { None }; NTEXT]);

/// What a file holds at one moment: which file it is and the version of its contents.  Two
/// that are equal stand for the same bytes.
#[derive(Clone, Copy)]
pub struct Edition {
    pub(crate) place: Place,
    pub(crate) version: u32,
}

impl Edition {
    /// What the file `chan` names holds now, asking its device, or `None` when the device
    /// can't tell that from what the file may hold later.  This may sleep.
    pub fn of(chan: &Chan) -> Option<Edition> {
        crate::dev::version(chan).map(|version| Edition { place: chan.place(), version })
    }

    /// Whether `other` is the same version of the same file.
    pub fn is(&self, other: &Edition) -> bool {
        self.place.is(other.place) && self.version == other.version
    }
}

impl fmt::Display for Edition {
    /// The type and the number of the device, and the qid's path and version, each as the stat of
    /// the file has it.  So who reads that can tell whether a file is still at this edition.
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        let letter = char::from(crate::dev::DEVICES[self.place.dev].letter);
        let number = crate::dev::number_of(self.place.instance);
        write!(f, "{letter} {number} {:#x} {}", self.place.qid.path, self.version)
    }
}

/// A segment that executes: what its header says, and its pages.
struct Part {
    load: Load,
    memory: Shared,
}

/// The segments of one image that execute, in the order of its headers, and none after them.
struct Text {
    edition: Option<Edition>,
    parts: [Option<Part>; MAX_SEGMENTS],
}

/// Whether `load` is a segment that executes.
pub(super) fn is_text(load: &&Load) -> bool {
    load.flags & PF_X != 0
}

impl Text {
    /// Whether this is what the segments of `loads` that execute hold in `edition`.
    fn is_of<'a>(&self, edition: Option<Edition>, loads: impl Iterator<Item = &'a Load>) -> bool {
        let is_edition = |mine: &Edition| edition.is_some_and(|other| mine.is(&other));
        self.edition.as_ref().is_some_and(is_edition) && self.loads().eq(loads)
    }

    fn parts(&self) -> impl Iterator<Item = &Part> {
        self.parts.iter().flatten()
    }

    fn loads(&self) -> impl Iterator<Item = &Load> {
        self.parts().map(|part| &part.load)
    }
}

/// A share in a text, which lives as long as there is one.  It is `None` only while it drops.
#[derive(Clone)]
pub struct Hold(Option<Arc<Text>>);

impl Hold {
    /// Read the segments of `loads` that execute from `image`, which is at `edition`, through
    /// `buf`.  A page is added only when the bytes for it have come.  Nobody else can take
    /// the text before it is [offered](Hold::offer).  This may sleep, and stops as
    /// [`load_program`](super::load_program) says.
    pub fn read(
        image: &dyn Image,
        edition: Option<Edition>,
        loads: &[Load],
        buf: &mut [u8],
    ) -> crate::Result<Hold> {
        let text = Text { edition, parts: [const { None }; MAX_SEGMENTS] };
        let mut text = Arc::try_new(text).map_err(|_| ERR_NOMEM)?;
        let parts = &mut Arc::get_mut(&mut text).expect("text: it is new").parts;
        for (part, &load) in parts.iter_mut().zip(loads.iter().filter(is_text)) {
            let mut memory = Shared::empty();
            let mut done = 0;
            while done < load.file_size {
                let most = buf.len().min(load.file_size - done);
                let n = read_some(image, load.offset + done as u64, &mut buf[..most])?;
                memory.grow(done + n)?;
                memory.write(done, &buf[..n]);
                done += n;
            }
            memory.grow(load.mem_size)?;
            memory.make_text();
            *part = Some(Part { load, memory });
        }
        Ok(Hold(Some(text)))
    }

    /// Take a hold on the text that `loads` name in `edition`, or `None` when nobody has it.
    pub(super) fn find(edition: Edition, loads: &[Load]) -> Option<Hold> {
        TEXTS.with_leaf(|texts| {
            let is_it = |text: &&Arc<Text>| text.is_of(Some(edition), loads.iter().filter(is_text));
            texts.iter().flatten().find(is_it).map(|text| Hold(Some(Arc::clone(text))))
        })
    }

    /// Let others take the text, whose file is still at the edition it was read from, and
    /// return the hold to go on with: on the text of another load when there is one by now,
    /// and otherwise this one.
    pub(super) fn offer(self) -> Hold {
        let mine = self.text();
        let other = TEXTS.with_leaf(|texts| {
            let is_it = |text: &&Arc<Text>| text.is_of(mine.edition, mine.loads());
            if let Some(text) = texts.iter().flatten().find(is_it) {
                return Some(Hold(Some(Arc::clone(text))));
            }
            if let Some(slot) = texts.iter_mut().find(|slot| slot.is_none()) {
                *slot = Some(Arc::clone(mine));
            }
            None
        });
        other.unwrap_or(self)
    }

    /// The number of holds on the text beside this one.
    pub(super) fn others(&self) -> usize {
        let text = self.text();
        TEXTS.with_leaf(|texts| {
            let is_offered = texts.iter().flatten().any(|other| Arc::ptr_eq(other, text));
            Arc::strong_count(text) - 1 - usize::from(is_offered)
        })
    }

    /// Whether `other` is a hold on the same text.
    #[cfg(test)]
    pub(super) fn is_one_with(&self, other: &Hold) -> bool {
        Arc::ptr_eq(self.text(), other.text())
    }

    fn text(&self) -> &Arc<Text> {
        self.0.as_ref().expect("text: a hold that has dropped")
    }

    /// Map the text in `aspace`, or map none of it and return false when a page is mapped
    /// there or there is no memory for the tables.  The machine may be left with `aspace`
    /// loaded.
    pub fn map(&self, aspace: AddrSpace) -> bool {
        let text = self.text();
        let map = |part: &&Part| part.memory.map(aspace, part.load.vaddr, Perms::of(Kind::Text));
        let mapped = text.parts().take_while(map).count();
        let is_whole = mapped == text.parts().count();
        if !is_whole {
            unmap(text.parts().take(mapped), aspace);
        }
        is_whole
    }

    /// Unmap the text, which [`map`](Hold::map) mapped in `aspace`.
    pub(super) fn unmap(&self, aspace: AddrSpace) {
        unmap(self.text().parts(), aspace);
    }
}

/// Unmap `parts` from `aspace`.
fn unmap<'a>(parts: impl Iterator<Item = &'a Part>, aspace: AddrSpace) {
    for part in parts {
        part.memory.unmap(aspace, part.load.vaddr);
    }
}

impl Drop for Hold {
    /// The table has a reference to each text in it, so with that and this one alone nobody
    /// else has a hold, and none can be taken while the lock is held.
    fn drop(&mut self) {
        let Some(text) = self.0.take() else { return };
        let left = TEXTS.with_leaf(|texts| {
            let is_it = |slot: &&mut Option<Arc<Text>>| {
                slot.as_ref().is_some_and(|held| Arc::ptr_eq(held, &text))
            };
            match texts.iter_mut().find(is_it) {
                Some(slot) if Arc::strong_count(&text) == 2 => (slot.take(), Some(text)),
                Some(_) => {
                    drop(text);
                    (None, None)
                }
                None => (None, Some(text)),
            }
        });
        drop(left);
    }
}

/// The number of texts that others may take.
#[cfg(test)]
pub(crate) fn offered_for_test() -> usize {
    TEXTS.with(|texts| texts.iter().flatten().count())
}
