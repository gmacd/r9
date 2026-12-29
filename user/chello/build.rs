fn main() {
    cbuild::compile(
        &["c/chello.c".into(), "c/check.c".into()],
        &["../libc/include".into()],
        cbuild::STRICT,
    );
}
