fn main() {
    cbuild::compile(&["c/chello.c".into()], &["../libc/include".into()], cbuild::STRICT);
}
