//! Compiles doomgeneric, which `cargo xtask` has fetched into the directory that `DOOM_SOURCE`
//! names.  Without it only the Rust is checked.

use std::path::PathBuf;

/// The files of the game: not those of the platforms, nor what needs a library of theirs.
const SOURCES: &str = "am_map d_event d_items d_iwad d_loop d_main d_mode d_net doomdef \
    doomgeneric doomstat dstrings dummy f_finale f_wipe g_game gusconf hu_lib hu_stuff i_cdmus \
    i_endoom i_input i_joystick i_scale i_sound i_system i_timer i_video info m_argv m_bbox \
    m_cheat m_config m_controls m_fixed m_menu m_misc m_random memio p_ceilng p_doors p_enemy \
    p_floor p_inter p_lights p_map p_maputl p_mobj p_plats p_pspr p_saveg p_setup p_sight p_spec \
    p_switch p_telept p_tick p_user r_bsp r_data r_draw r_main r_plane r_segs r_sky r_things \
    s_sound sha1 sounds st_lib st_stuff statdump tables v_video w_checksum w_file w_file_stdc \
    w_main w_wad wi_stuff z_zone";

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
    let sources: Vec<_> =
        SOURCES.split_whitespace().map(|name| dir.join(name).with_extension("c")).collect();
    cbuild::compile(&sources, &["../libc/include".into(), "include".into()], FLAGS);
}
