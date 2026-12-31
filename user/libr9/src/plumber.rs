//! How programs find the plumber of their user.
//!
//! It is posted in `/srv` as `plumb.` and the user, or with a number behind that when another user has
//! this name.  A name says nothing of who made it, so only the owner of a post counts.

use alloc::format;
use alloc::string::String;
use alloc::vec::Vec;

use crate::{Dir, Error, File, own_user, path_mount, path_stat, syscall};

/// Where the plumber's files are after [`mount_plumber`].
pub const PLUMBER: &str = "/mnt/plumb";

/// What a tree is called that has them in `plumb`, so that `/mnt` keeps what else it has.
const TREE: &str = "mnt";

const ERR_NONE: &str = "no plumber runs";
const ERR_OTHERS: &str = "the plumber in /srv is another user's";

/// The posts in `/srv` that plumbers of this process's user made, and whether others have some.
pub fn plumber_posts() -> Result<(Vec<String>, bool), Error> {
    let user = own_user()?;
    let (mut own, mut has_others) = (Vec::new(), false);
    for entry in Dir::open("/srv")?.read_all()? {
        if entry.name.starts_with("plumb.") {
            if entry.uid == user {
                own.push(format!("/srv/{}", entry.name));
            } else {
                has_others = true;
            }
        }
    }
    Ok((own, has_others))
}

/// Mount the plumber posted at `path`, unless another user has made the post meanwhile.
pub fn mount_plumber_at(path: &str) -> Result<(), Error> {
    let user = own_user()?;
    let before = path_stat(path)?;
    let server = File::open(path, syscall::ORDWR)?;
    let after = path_stat(path)?;
    if before.uid != user || after.uid != user || after.qid != before.qid {
        return Err(ERR_OTHERS.into());
    }
    path_mount(&server, "/mnt", syscall::MBEFORE, Some(TREE))
}

/// Mount the plumber of this process's user in its name space, passing over those that ended.
pub fn mount_plumber() -> Result<(), Error> {
    let (own, has_others) = plumber_posts()?;
    let mut last = Error::from(if has_others { ERR_OTHERS } else { ERR_NONE });
    for path in own {
        match mount_plumber_at(&path) {
            Ok(()) => return Ok(()),
            Err(err) => last = err,
        }
    }
    Err(last)
}
