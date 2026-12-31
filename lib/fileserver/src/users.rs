//! Changes of the list of users and groups, `/adm/users`, by its text.

use alloc::{format, string::String};

use crate::Groups;

/// The error for a list whose numbers leave none for another line.
pub const ERR_NO_NUMBER: &str = "no number is left for another user";

/// The list `text` with a line for `name` that has `member` in the group.  A line that is there stays but
/// for that.  A new one gets a number above all others, and its user leads the group.
pub fn add_user(text: &str, name: &str, member: &str) -> Result<String, &'static str> {
    if Groups::new(text)?.has_line(name) {
        return Ok(change_members(text, name, |members| {
            let has_it = members.split(',').any(|it| it == member);
            match members {
                "" => member.into(),
                _ if has_it => members.into(),
                _ => format!("{members},{member}"),
            }
        }));
    }
    let numbers = lines(text).filter_map(|line| line.split(':').next()?.parse::<u32>().ok());
    let number = numbers.max().unwrap_or(0).checked_add(1).ok_or(ERR_NO_NUMBER)?;
    let end = if text.is_empty() || text.ends_with('\n') { "" } else { "\n" };
    Ok(format!("{text}{end}{number}:{name}:{name}:{member}\n"))
}

/// The list `text` without `member` in the group `name`.
pub fn remove_member(text: &str, name: &str, member: &str) -> String {
    change_members(text, name, |members| {
        let mut left = String::new();
        for it in members.split(',').filter(|it| *it != member) {
            left.push_str(if left.is_empty() { "" } else { "," });
            left.push_str(it);
        }
        left
    })
}

fn lines(text: &str) -> impl Iterator<Item = &str> {
    text.lines().filter(|line| !line.starts_with('#'))
}

/// The list `text` with what `change` makes of the members in the first line for `name`, which is the one
/// that counts.
fn change_members(text: &str, name: &str, change: impl Fn(&str) -> String) -> String {
    let mut is_done = false;
    let mut list = String::new();
    for line in text.lines() {
        let mut fields = line.split(':');
        let (number, its_name) = (fields.next().unwrap_or(""), fields.next());
        if is_done || line.starts_with('#') || its_name != Some(name) {
            list.push_str(line);
        } else {
            let (leader, members) = (fields.next().unwrap_or(""), fields.next().unwrap_or(""));
            list.push_str(&format!("{number}:{name}:{leader}:{}", change(members)));
            is_done = true;
        }
        list.push('\n');
    }
    list
}
