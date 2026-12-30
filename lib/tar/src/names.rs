//! Which members are asked for, and where they go.

use alloc::string::String;

/// The parts of `name` that say something: not empty ones and not `.`.
fn parts(name: &str) -> impl Iterator<Item = &str> {
    let root = name.starts_with('/').then_some("/");
    root.into_iter().chain(name.split('/').filter(|part| !matches!(*part, "" | ".")))
}

/// Whether the operand `asked` is the member `name` or a directory above it.
pub fn is_asked_for(name: &str, asked: &str) -> bool {
    let mut name = parts(name);
    parts(asked).all(|part| name.next() == Some(part))
}

/// The path at which the member `name` is made.  Unless `is_free` it is below the current
/// directory, and `None` when the name would lead out of that.
pub fn destination(name: &str, is_free: bool) -> Option<String> {
    if is_free {
        return Some(name.into());
    }
    if name.split('/').any(|part| part == "..") {
        return None;
    }
    let mut path = String::new();
    for part in parts(name).filter(|part| *part != "/") {
        if !path.is_empty() {
            path.push('/');
        } else if part.starts_with('#') {
            path.push_str("./");
        }
        path.push_str(part);
    }
    Some(if path.is_empty() { ".".into() } else { path })
}
