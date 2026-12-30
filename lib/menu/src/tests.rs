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

/// A message of the mouse: the buttons, its row and the time.
type Told = (u32, i32, u32);

/// What `buttons` say to the message `told`, over `menu`.
fn is_end(buttons: &mut Buttons, menu: &Menu, (held, y, ms): Told) -> bool {
    let now = Pointer { x: 60, y, buttons: held, ms };
    buttons.is_end(&now, menu)
}

/// Tell `buttons` each of `messages`, none of which may end `menu`.
#[track_caller]
fn expect_none(buttons: &mut Buttons, menu: &Menu, messages: &[Told]) {
    for &message in messages {
        assert!(!is_end(buttons, menu, message), "{message:?} of {messages:?}");
    }
}

/// The menu for windows with `hidden` of them hidden.
fn menu_of(hidden: usize) -> Menu<'static> {
    static ITEMS: [&str; 7] = ["New", "Delete", "Move", "Hide", "1 rc", "2 rc", "3 rc"];
    Menu::new(&ITEMS[..4 + hidden], 1024, 768)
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
    let menu = menu_of(1);
    for shown in [1000, 5, u32::MAX - 5] {
        for let_go in [shown.wrapping_sub(1), shown, shown.wrapping_add(SEEN_MS - 1)] {
            let mut buttons = Buttons::new(shown);
            let pressed = (4, 77, shown.wrapping_sub(50));
            expect_none(&mut buttons, &menu, &[pressed, (0, 137, let_go), (0, 137, let_go)]);
            let click = shown.wrapping_add(300);
            expect_none(&mut buttons, &menu, &[(0, 47, click), (1, 47, click)]);
            assert!(is_end(&mut buttons, &menu, (0, 47, click)), "a click does not end it");
        }
    }
}

#[test]
fn a_button_held_without_a_move_ends_nothing() {
    for hidden in 0..4 {
        let menu = menu_of(hidden);
        let rows = menu.size().1 as i32;
        for y in 0..rows {
            for by in [0, 1, -1, 7, -7] {
                let mut buttons = Buttons::new(1000);
                let held = [(4, y, 900), (4, y + by, 1100), (4, y, 1200)];
                expect_none(&mut buttons, &menu, &held);
                expect_none(&mut buttons, &menu, &[(0, y + by, 1350), (0, y, 1360)]);
            }
        }
    }
}

/// The menus of both scripts, on any row of which the mouse can lie, as they are pushed away from
/// the edges of the screen.
#[test]
fn a_click_where_the_mouse_lay_chooses_only_the_middle_item() {
    static TEXT: [&str; 5] = ["Cut", "Snarf", "Scroll", "Paste", "Send"];
    let menus = [(Menu::new(&TEXT, 1024, 768), 2), (menu_of(1), 2), (menu_of(2), 3)];
    for (menu, middle) in menus {
        for y in 0..menu.size().1 as i32 {
            for (down, up) in [(0, 0), (1, -1), (-7, 7), (7, 0), (0, -7)] {
                let mut buttons = Buttons::new(1000);
                expect_none(&mut buttons, &menu, &[(2, y, 900), (0, y, 950)]);
                expect_none(&mut buttons, &menu, &[(2, y + down, 1300)]);
                let is_middle = menu.item_at(0, y + up) == Some(middle);
                assert_eq!(is_end(&mut buttons, &menu, (0, y + up, 1350)), is_middle, "at {y}");
                if is_middle {
                    continue;
                }
                let to = if y < 20 { y + 8 } else { y - 8 };
                expect_none(&mut buttons, &menu, &[(0, to, 1400), (2, to, 1500)]);
                assert!(is_end(&mut buttons, &menu, (0, to, 1550)), "a click at {to} is lost");
            }
        }
    }
}

/// The first messages can be from before the items came, while the mouse was on its way.
#[test]
fn the_mouse_lay_where_it_was_when_the_items_came() {
    let menu = menu_of(1);
    let mut buttons = Buttons::new(1000);
    let messages = [(4, 77, 900), (0, 137, 990), (4, 137, 1300), (0, 137, 1350)];
    expect_none(&mut buttons, &menu, &messages);
    expect_none(&mut buttons, &menu, &[(4, 137, 1400), (4, 110, 1450)]);
    assert!(is_end(&mut buttons, &menu, (0, 137, 1500)), "it was moved away and back");
}

#[test]
fn a_move_within_an_item_is_none() {
    let mut buttons = Buttons::new(1000);
    let messages = [(4, 33, 900), (4, 61, 1100), (4, 32, 1200), (0, 61, 1350)];
    expect_none(&mut buttons, &menu_of(1), &messages);
}

#[test]
fn a_button_held_and_moved_to_an_item_ends_it() {
    let menu = menu_of(1);
    let ways: [&[Told]; 6] = [
        &[(4, 77, 1100), (4, 45, 1150), (0, 45, 1200)],
        &[(0, 45, 1200)],
        &[(4, 45, 950), (4, 45, 990), (0, 45, 1200)],
        &[(4, 45, 1100), (4, 77, 1300), (0, 77, 1400)],
        &[(4, 200, 1100), (4, 77, 1300), (0, 77, 1400)],
        &[(4, -20, 1100), (0, -20, 1400)],
    ];
    for way in ways {
        let mut buttons = Buttons::new(1000);
        let Some((&last, before)) = way.split_last() else { continue };
        expect_none(&mut buttons, &menu, &[(4, 77, 900)]);
        expect_none(&mut buttons, &menu, before);
        assert!(is_end(&mut buttons, &menu, last), "{way:?}");
    }
    let mut buttons = Buttons::new(1000);
    let menu = menu_of(0);
    expect_none(&mut buttons, &menu, &[(4, 62, 900), (4, 47, 1100)]);
    assert!(is_end(&mut buttons, &menu, (0, 47, 1200)), "the middle of the next is near");
}

#[test]
fn a_move_of_the_last_press_is_not_one_of_the_next() {
    let mut buttons = Buttons::new(1000);
    let messages = [(4, 77, 900), (0, 20, 940), (4, 20, 960), (0, 20, 1400)];
    expect_none(&mut buttons, &menu_of(1), &messages);
}

#[test]
fn a_click_made_when_the_items_were_read_ends_it_at_once() {
    let mut buttons = Buttons::new(1000);
    let menu = menu_of(1);
    let messages = [(4, 900), (0, 950), (8, 1200), (0, 1200), (1, 1200), (5, 1201), (4, 1202)];
    expect_none(&mut buttons, &menu, &messages.map(|(held, ms)| (held, 77, ms)));
    assert!(is_end(&mut buttons, &menu, (0, 77, 1203)));

    let mut late = Buttons::new(1000);
    expect_none(&mut late, &menu, &[(0, 77, 1000), (0, 45, 1100), (1, 45, 1200)]);
    assert!(is_end(&mut late, &menu, (0, 45, 1200)), "a click in a menu that came late");
}

#[test]
fn a_press_before_the_items_were_read_ends_nothing() {
    let menu = menu_of(1);
    for shown in [1000, 5, u32::MAX - 100] {
        for (pressed, let_go) in [(110, 170), (0, 0), (0, 5000), (199, 200), (199, 5000)] {
            let mut buttons = Buttons::new(shown);
            for y in [77, 137] {
                let messages = [(4, 77, -60), (0, 77, 20), (4, 77, pressed), (0, y, let_go)];
                let at = |(held, y, since)| (held, y, shown.wrapping_add_signed(since));
                expect_none(&mut buttons, &menu, &messages.map(at));
            }
            let click = shown.wrapping_add_signed(let_go.max(200));
            expect_none(&mut buttons, &menu, &[(4, 77, click)]);
            assert!(is_end(&mut buttons, &menu, (0, 77, click)), "the next click does not end it");
        }
    }
}
