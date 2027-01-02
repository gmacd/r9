//! Compiles doomgeneric, and the music that the r9-doom repo keeps in its `music` tree — the
//! music of Chocolate Doom, GPL v2 — which `cargo xtask` has fetched into the directory that
//! `DOOM_SOURCE` names.  Without it only the Rust is checked.

use std::path::{Path, PathBuf};

/// The files of the game: not those of the platforms, nor what needs a library of theirs.
const SOURCES: &str = "am_map d_event d_items d_iwad d_loop d_main d_mode d_net doomdef \
    doomgeneric doomstat dstrings dummy f_finale f_wipe gusconf hu_lib hu_stuff i_cdmus \
    i_endoom i_input i_joystick i_scale i_sound i_system i_timer i_video info m_argv m_bbox \
    m_cheat m_config m_controls m_fixed m_menu m_misc m_random memio p_ceilng p_doors p_enemy \
    p_floor p_inter p_lights p_map p_maputl p_mobj p_plats p_pspr p_saveg p_setup p_sight p_spec \
    p_switch p_telept p_tick p_user r_bsp r_data r_draw r_main r_plane r_segs r_sky r_things \
    s_sound sha1 sounds st_lib st_stuff statdump tables v_video w_checksum w_file w_file_stdc \
    w_main wi_stuff z_zone";

/// The file that saves games, and what it calls in place of C's functions: see `files.rs`.
const SAVES: &str = "g_game";
const SAVES_FLAGS: &[&str] =
    &["-Dfopen=doom_fopen", "-Dfclose=doom_fclose", "-Dremove=doom_remove", "-Drename=doom_rename"];

/// The file that reads the game's data, and what it calls after each piece: see `sound.rs`.
const DATA: &str = "w_wad";
const DATA_FLAGS: &[&str] = &["-DI_EndRead=doom_end_read"];

/// The player of the music, and the emulator of the chip that plays it.  The music's own tree in
/// the r9-doom repo has the rest of what they need: the headers of the game that the music shares
/// with it are the game's, and the ones only the music has are its own, in `music/src`.
const MUSIC: &str = "opl/opl opl/opl3 opl/opl_queue src/deh_str src/i_oplmusic src/midifile \
    src/mus2mid";

/// The player's name as doomgeneric calls it, and functions that Chocolate Doom has only for
/// another system's sake.
const MUSIC_FLAGS: &[&str] = &[
    "-Dmusic_opl_module=DG_music_module",
    "-DM_fopen=fopen",
    "-DM_remove=remove",
    "-DI_Realloc=realloc",
    "-fno-strict-aliasing",
    "-fwrapv",
    "-w",
];

/// The size of the game's picture, one pixel for each of its own, and what old C counts on.
const FLAGS: &[&str] = &[
    "-DNORMALUNIX",
    "-DFEATURE_SOUND",
    "-DDOOMGENERIC_RESX=320",
    "-DDOOMGENERIC_RESY=200",
    "-fno-strict-aliasing",
    "-fwrapv",
    "-w",
];

fn main() {
    println!("cargo:rerun-if-env-changed=DOOM_SOURCE");
    let Some(dir) = std::env::var_os("DOOM_SOURCE").map(PathBuf::from) else { return };
    let sources = |dir: &Path, names: &str| -> Vec<_> {
        names.split_whitespace().map(|name| dir.join(name).with_extension("c")).collect()
    };
    let ours = [PathBuf::from("../libc/include"), "include".into()];
    let game = dir.join("doomgeneric/doomgeneric");
    cbuild::compile(&sources(&game, SOURCES), &ours, FLAGS);
    cbuild::compile(&sources(&game, SAVES), &ours, &[FLAGS, SAVES_FLAGS].concat());
    cbuild::compile(&sources(&game, DATA), &ours, &[FLAGS, DATA_FLAGS].concat());

    let music = dir.join("doomgeneric/music");
    let mut files = sources(&music, MUSIC);
    files.push("c/chip.c".into());
    // The music's own headers come before the game's, so that the copies the music needs of
    // doomtype.h and i_swap.h are its own, and its stand-ins for SDL come before the game's
    // config.h.
    let includes =
        [&ours[..], &[music.join("opl"), music.join("src"), music.join("include"), game][..]]
            .concat();
    cbuild::compile(&files, &includes, MUSIC_FLAGS);
}
