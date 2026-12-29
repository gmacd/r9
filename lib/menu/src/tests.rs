use std::format;
use std::string::String;
use std::vec;
use std::vec::Vec;

use super::*;

/// The rows of `menu` with `chosen` under the mouse.
fn picture(menu: &Menu, chosen: Option<usize>) -> Vec<Vec<u32>> {
    let (width, height) = menu.size();
    let draw = |y| {
        let mut row = vec![0; width];
        menu.draw(y, chosen, &mut row);
        row
    };
    (0..height).map(draw).collect()
}

/// What the item `item` says in `picture`, read by comparing each cell with the font.
fn text_of(picture: &[Vec<u32>], item: usize, ink: u32) -> String {
    let top = EDGE + item * ITEM_HEIGHT + (ITEM_HEIGHT - font::HEIGHT) / 2;
    let left = EDGE + MARGIN;
    let columns = (picture[0].len() - 2 * left) / font::WIDTH;
    let is_it = |c: u8, column: usize| {
        (0..font::HEIGHT).all(|y| {
            let row = &picture[top + y][left + column * font::WIDTH..][..font::WIDTH];
            let bits = (0..font::WIDTH).filter(|&x| row[x] == ink);
            bits.fold(0, |bits, x| bits | 0x8000 >> x) == font::row(c, y)
        })
    };
    let read = |column| (b' '..=0xff).find(|&c| is_it(c, column)).map(char::from).unwrap();
    String::from_iter((0..columns).map(read)).trim_end().into()
}

fn point(buttons: u32, ms: u32) -> Pointer {
    Pointer { x: 9, y: 9, buttons, ms }
}

#[test]
fn each_item_is_drawn_and_the_chosen_one_differs() {
    let items = ["New", "two words", "", "caf\u{e9}", "a\nb\u{263a}"];
    let menu = Menu::new(&items, 1024, 768);
    for chosen in [None, Some(0), Some(3)] {
        let picture = picture(&menu, chosen);
        for (item, wanted) in ["New", "two words", "", "caf\u{e9}", "a?b?"].iter().enumerate() {
            let is_chosen = chosen == Some(item);
            let (paper, ink) = if is_chosen { (CHOSEN_PAPER, CHOSEN_INK) } else { (PAPER, INK) };
            assert_eq!(text_of(&picture, item, ink), *wanted);
            for y in (0..ITEM_HEIGHT).map(|y| EDGE + item * ITEM_HEIGHT + y) {
                assert_eq!(picture[y][EDGE], paper, "row {y} with {chosen:?}");
                assert_eq!(picture[y][EDGE - 1], FRAME);
                assert_eq!(picture[y][menu.size().0 - EDGE], FRAME);
            }
        }
        for y in [0, EDGE - 1, picture.len() - EDGE, picture.len() - 1] {
            assert!(picture[y].iter().all(|&pixel| pixel == FRAME), "row {y}");
        }
    }
}

#[test]
fn an_item_is_under_all_of_its_rows() {
    let menu = Menu::new(&["a", "b"], 1920, 1080);
    let (width, height) = menu.size();
    assert_eq!((width, height), (WIDTH_MIN, 2 * ITEM_HEIGHT + 2 * EDGE));
    let (width, height) = (width as i32, height as i32);
    let (first, second) = (EDGE as i32, (EDGE + ITEM_HEIGHT) as i32);
    let cases = [
        ((0, first), Some(0)),
        ((width - 1, second - 1), Some(0)),
        ((50, second), Some(1)),
        ((50, height - 1 - EDGE as i32), Some(1)),
        ((50, height - EDGE as i32), None),
        ((50, first - 1), None),
        ((-1, second), None),
        ((width, second), None),
        ((50, -5), None),
        ((50, i32::MAX), None),
        ((i32::MIN, i32::MIN), None),
    ];
    for ((x, y), wanted) in cases {
        assert_eq!(menu.item_at(x, y), wanted, "at {x}, {y}");
    }
}

#[test]
fn a_menu_fits_on_the_screen_and_leaves_room_beside_it() {
    let names: Vec<_> = (0..100).map(|number| format!("{number}")).collect();
    let long = "x".repeat(500);
    for is_long in [false, true] {
        let mut items: Vec<_> = names.iter().map(String::as_str).collect();
        if is_long {
            items[0] = &long;
        }
        for (width, height) in [(1024, 768), (1920, 1080), (640, 480), (200, 34)] {
            let menu = Menu::new(&items, width, height);
            let size = menu.size();
            assert!(size.0 + BESIDE <= width && size.1 <= height, "{size:?}");
            assert!(size.1 + ITEM_HEIGHT > height, "there is room for one more");
            assert_eq!(menu.items(), &items[..menu.items().len()]);
            assert_eq!(size.0 + BESIDE == width, is_long);
            let first = text_of(&picture(&menu, None), 0, INK);
            assert!(items[0].starts_with(&first) && !first.is_empty());
        }
        for (width, height) in [(0, 0), (41, 33), (45, 100), (60, 100), (75, 100)] {
            let menu = Menu::new(&items, width, height);
            assert_eq!(menu.items().len(), height.saturating_sub(4) / ITEM_HEIGHT);
            picture(&menu, Some(0));
        }
    }
}

#[test]
fn a_button_let_go_before_the_items_are_read_ends_nothing() {
    for shown in [1000, 5, u32::MAX - 5] {
        for let_go in [shown.wrapping_sub(1), shown, shown.wrapping_add(SEEN_MS - 1)] {
            let mut buttons = Buttons::new(shown);
            assert!(!buttons.is_end(&point(4, shown.wrapping_sub(50))));
            assert!(!buttons.is_end(&point(0, let_go)), "{let_go} is after {shown}");
            assert!(!buttons.is_end(&point(0, let_go)), "a move ends it");
            let click = shown.wrapping_add(300);
            assert!(!buttons.is_end(&point(1, click)));
            assert!(buttons.is_end(&point(0, click)), "a click does not end it");
        }
    }
}

#[test]
fn a_button_held_until_the_items_were_read_ends_it() {
    let mut buttons = Buttons::new(1000);
    assert!(!buttons.is_end(&point(4, 900)));
    assert!(!buttons.is_end(&point(4, 1300)));
    assert!(buttons.is_end(&point(0, 1000 + SEEN_MS)));
}

#[test]
fn a_click_made_when_the_items_were_read_ends_it_at_once() {
    let mut buttons = Buttons::new(1000);
    let messages = [(4, 900), (0, 950), (8, 1200), (0, 1200), (1, 1200), (5, 1201), (4, 1202)];
    for (held, ms) in messages {
        assert!(!buttons.is_end(&point(held, ms)), "{held} at {ms}");
    }
    assert!(buttons.is_end(&point(0, 1203)));
}

#[test]
fn a_press_before_the_items_were_read_ends_nothing() {
    for shown in [1000, 5, u32::MAX - 100] {
        for (pressed, let_go) in [(110, 170), (0, 0), (0, 5000), (199, 200), (199, 5000)] {
            let mut buttons = Buttons::new(shown);
            let messages = [(4, -60), (0, 20), (4, pressed), (4, let_go), (0, let_go)];
            for (held, since) in messages {
                let ms = shown.wrapping_add_signed(since);
                assert!(!buttons.is_end(&point(held, ms)), "{held} at {ms} after {shown}");
            }
            let click = shown.wrapping_add_signed(let_go.max(200));
            assert!(!buttons.is_end(&point(4, click)));
            assert!(buttons.is_end(&point(0, click)), "the next click does not end it");
        }
    }
}

#[test]
fn a_second_press_before_the_items_are_there_is_early_too() {
    let mut buttons = Buttons::new(1000);
    for (held, ms) in [(4, 900), (0, 930), (4, 960), (0, 1001)] {
        assert!(!buttons.is_end(&point(held, ms)), "{held} at {ms}");
    }
}
