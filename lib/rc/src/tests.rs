use super::*;
use alloc::{
    borrow::ToOwned,
    boxed::Box,
    collections::BTreeMap,
    format,
    rc::Rc,
    string::{String, ToString},
    vec,
    vec::Vec,
};

/// The tree in a notation of its own, with every group in parentheses.
fn show(list: &List) -> String {
    let items = list
        .items
        .iter()
        .map(|item| show_command(&item.command) + if item.is_background { "&" } else { "" });
    items.collect::<Vec<_>>().join("; ")
}

fn show_words(words: &[Word]) -> String {
    words.iter().map(show_word).collect::<Vec<_>>().join(" ")
}

fn show_word(word: &Word) -> String {
    match word {
        Word::Literal(word) if word.is_quoted() => format!("'{}'", word.bytes().escape_ascii()),
        Word::Literal(word) => word.bytes().escape_ascii().to_string(),
        Word::Variable { name, subscripts: None } => format!("${}", show_word(name)),
        Word::Variable { name, subscripts: Some(subscripts) } => {
            format!("$<{}>[{}]", show_word(name), show_words(subscripts))
        }
        Word::Count(name) => format!("$#{}", show_word(name)),
        Word::Joined(name) => format!("$\"{}", show_word(name)),
        Word::Backquote(list) => format!("`{{{}}}", show(list)),
        Word::PipeName(End::Output, list) => format!("<{{{}}}", show(list)),
        Word::PipeName(End::Input, list) => format!(">{{{}}}", show(list)),
        Word::Concatenation(parts) => parts.iter().map(show_word).collect::<Vec<_>>().join("^"),
        Word::List(words) => format!("({})", show_words(words)),
    }
}

fn show_scope(assignments: &[Assignment], redirections: &[Redirection]) -> Vec<String> {
    let mut parts = Vec::new();
    for Assignment { name, value } in assignments {
        parts.push(format!("{}={}", name.escape_ascii(), show_word(value)));
    }
    for redirection in redirections {
        parts.push(match redirection {
            Redirection::File { mode, descriptor, file } => {
                format!("{mode:?}:{descriptor}:{}", show_word(file))
            }
            Redirection::Here { descriptor, document } => format!(
                "Here:{descriptor}:{}{}:{}",
                document.marker.escape_ascii(),
                if document.is_quoted { "'" } else { "" },
                document.body.escape_ascii()
            ),
            Redirection::Copy { descriptor, of } => format!("Copy:{descriptor}:{of}"),
            Redirection::Close { descriptor } => format!("Close:{descriptor}"),
        });
    }
    parts
}

fn show_command(command: &Command) -> String {
    let name = |name: &[u8]| name.escape_ascii().to_string();
    match command {
        Command::Simple(simple) => {
            let mut parts = show_scope(&simple.assignments, &[]);
            parts.extend(simple.words.iter().map(show_word));
            parts.extend(show_scope(&[], &simple.redirections));
            parts.join(" ")
        }
        Command::Match { subject, patterns } => {
            format!("match({}: {})", show_word(subject), show_words(patterns))
        }
        Command::Block(list) => format!("{{{}}}", show(list)),
        Command::Scoped(scoped) => format!(
            "with({}: {})",
            show_scope(&scoped.assignments, &scoped.redirections).join(" "),
            show_command(&scoped.command)
        ),
        Command::Pipeline(pipeline) => {
            let mut text = format!("({}", show_command(&pipeline.first));
            for (pipe, command) in &pipeline.rest {
                text += &format!(" |{}>{} {}", pipe.output, pipe.input, show_command(command));
            }
            text + ")"
        }
        Command::AndOr(and_or) => {
            let mut text = format!("({}", show_command(&and_or.first));
            for (connective, command) in &and_or.rest {
                text += &format!(" {connective:?} {}", show_command(command));
            }
            text + ")"
        }
        Command::Not(command) => format!("not({})", show_command(command)),
        Command::Subshell(command) => format!("sub({})", show_command(command)),
        Command::If { condition, body } => {
            format!("if({}: {})", show(condition), show_command(body))
        }
        Command::IfNot(body) => format!("ifnot({})", show_command(body)),
        Command::For { name: variable, words: None, body } => {
            format!("for({}: {})", name(variable), show_command(body))
        }
        Command::For { name: variable, words: Some(words), body } => {
            format!("for({} in {}: {})", name(variable), show_words(words), show_command(body))
        }
        Command::While { condition, body } => {
            format!("while({}: {})", show(condition), show_command(body))
        }
        Command::Switch { subject, cases } => {
            let mut text = format!("switch({}:", show_word(subject));
            for case in cases {
                text += &format!(" [{}: {}]", show_words(&case.patterns), show(&case.body));
            }
            text + ")"
        }
        Command::Function { names, body } => {
            format!(
                "fn({}: {})",
                names.iter().map(|n| name(n)).collect::<Vec<_>>().join("+"),
                show(body)
            )
        }
        Command::RemoveFunction { names } => {
            format!("fn({})", names.iter().map(|n| name(n)).collect::<Vec<_>>().join("+"))
        }
    }
}

fn outcome(parsed: &Parsed) -> String {
    match parsed {
        Parsed::Complete(list, _) => show(list),
        Parsed::NeedMore => "more".to_string(),
        Parsed::Error(error) => error.to_string(),
    }
}

/// Panic with what `check` says is wrong of each row.
#[track_caller]
fn check_rows<T>(rows: &[T], check: impl Fn(&T) -> Option<String>) {
    let wrong: Vec<String> = rows.iter().filter_map(check).collect();
    assert!(wrong.is_empty(), "\n{}", wrong.join("\n"));
}

/// Check that a line reads as a tree, that no part of it is an error, and that the tree
/// prints as text that reads the same.
#[track_caller]
fn check_trees(rows: &[(&str, &str)]) {
    check_rows(rows, |(text, expected)| {
        let text = format!("{text}\n");
        let parsed = parse(text.as_bytes(), false);
        let Parsed::Complete(list, consumed) = &parsed else {
            return Some(format!("{text:?}: {}", outcome(&parsed)));
        };
        if show(list) != *expected || *consumed != text.len() {
            return Some(format!("{text:?}: {consumed} {}, not {expected}", show(list)));
        }
        match parse(&text.as_bytes()[..text.len() - 1], true) {
            Parsed::Complete(again, _) if again == *list => {}
            parsed => return Some(format!("{text:?} with no newline: {}", outcome(&parsed))),
        }
        for len in (0..text.len()).step_by(if cfg!(miri) { 7 } else { 1 }) {
            let part = parse(&text.as_bytes()[..len], false);
            if part != Parsed::NeedMore {
                return Some(format!("{:?}: {}", &text[..len], outcome(&part)));
            }
        }
        check_print(list).err()
    });
}

/// Check that the tree prints as one line of commands that reads back as it.
fn check_print(list: &List) -> Result<(), String> {
    let text = print(list);
    let shown = || text.escape_ascii().to_string();
    match parse(&text, false) {
        Parsed::Complete(again, len) if again == *list && len == text.len() => Ok(()),
        parsed => Err(format!("{}: printed {}: {}", show(list), shown(), outcome(&parsed))),
    }
}

#[test]
fn words_are_read_with_free_carets() {
    check_trees(&[
        ("echo hi", "echo hi"),
        (" \techo\t hi \t", "echo hi"),
        ("cc -$flags $stem.c", "cc -^$flags $stem^.c"),
        ("echo $stem^.c", "echo $stem^.c"),
        ("echo $% $%.c $%%a", "echo $% $%^.c $%^%a"),
        ("echo $x% $#% $\"%(1)", "echo $x^% $#% $\"% (1)"),
        ("echo a'b'", "echo a^'b'"),
        ("echo 'a'b", "echo 'a'^b"),
        ("echo 'a'$b", "echo 'a'^$b"),
        ("echo $a$b", "echo $a^$b"),
        ("echo $a'b'c", "echo $a^'b'^c"),
        ("echo a`{b}", "echo a^`{b}"),
        ("echo 'a'`{b}", "echo 'a'^`{b}"),
        ("echo $a`{b}", "echo $a^`{b}"),
        ("echo `{b}c", "echo `{b}^c"),
        ("echo `{b}$c'd'", "echo `{b}^$c^'d'"),
        ("echo (a b)c", "echo (a b)^c"),
        ("echo (a b)^c", "echo (a b)^c"),
        ("echo (a b)$c", "echo (a b)^$c"),
        ("echo a(b c)", "echo a (b c)"),
        ("echo a^(b c)^d", "echo a^(b c)^d"),
        ("echo a ^ b", "echo a^b"),
        ("echo a^ b ^c d", "echo a^b^c d"),
        ("echo a^\\\n b", "echo a^b"),
        ("echo $x(1).c", "echo $<x>[1]^.c"),
        ("echo $x(1 2-3 4-)", "echo $<x>[1 2-3 4-]"),
        ("echo $x (1)", "echo $x (1)"),
        ("echo $x^(1)", "echo $x^(1)"),
        ("echo $x(1)^.c", "echo $<x>[1]^.c"),
        ("echo $x()", "echo $<x>[]"),
        ("echo $x-y$z_1*2", "echo $x^-y^$z_1*2"),
        ("echo $x\u{e9}/\u{e9}", r"echo $x\xc3\xa9^/\xc3\xa9"),
        ("echo $'a b'c", "echo $'a b'^c"),
        ("echo $$x.c", "echo $$x^.c"),
        ("echo $$x(1)", "echo $$<x>[1]"),
        ("echo $($x)(1)", "echo $<($x)>[1]"),
        ("echo $$x(1)(2)", "echo $<$<x>[1]>[2]"),
        ("echo $#x.c $#* $#$x", "echo $#x^.c $#* $#$x"),
        ("echo $\"x'y' $\"$x", "echo $\"x^'y' $\"$x"),
        ("echo $(a)b $`{c}", "echo $(a)^b $`{c}"),
        ("echo $1$2", "echo $1^$2"),
        ("echo 'it''s'", r"echo 'it\'s'"),
        ("echo '' ''''", r"echo '' '\''"),
        ("echo '#;&|^$=`{}()<>'", "echo '#;&|^$=`{}()<>'"),
        ("echo 'a\nb'", r"echo 'a\nb'"),
        ("echo a#b", "echo a"),
        ("echo 'a#b' # c 'd", "echo 'a#b'"),
        ("# nothing", ""),
        ("echo a\\\nb", "echo a b"),
        ("echo a\\b \\ \\\\ ", r"echo a\\b \\ \\\\"),
        ("echo a\\ ", r"echo a\\"),
        ("echo '\\\n'", r"echo '\\\n'"),
        ("echo \"a\" ~ ! @ [a-z]*.?", r#"echo \"a\" ~ ! @ [a-z]*.?"#),
        ("echo for in while if not switch fn", "echo for in while if not switch fn"),
        ("echo (a b)'c'`{d}", "echo (a b)^'c'^`{d}"),
        ("echo `{a}`{b}<{c}.d", "echo `{a}^`{b}^<{c}^.d"),
        ("echo a<{b} 'a'>{b}$c", "echo a^<{b} 'a'^>{b}^$c"),
        ("echo $x(1)$y(2)'z'", "echo $<x>[1]^$<y>[2]^'z'"),
        ("echo $x(1)(2) (a)(b)", "echo $<x>[1] (2) (a) (b)"),
        ("echo(a b) `{a}(b) 'a'(b) $#x(1)", "echo (a b) `{a} (b) 'a' (b) $#x (1)"),
        ("echo ((a)b (c))d", "echo ((a)^b (c))^d"),
        ("echo (a) b `{a} b (a)\\\nb", "echo (a) b `{a} b (a) b"),
        ("x=(a b)c d", "x=(a b)^c d"),
        ("for^$x if ^ y", "for^$x if^y"),
        ("!$x a", "not($x a)"),
        ("!'x';!`{a}b", "not('x'); not(`{a}^b)"),
        ("@$x a;@'b'", "sub($x a); sub('b')"),
        ("~$x a", "match($x: a)"),
        ("~'a' b;~`{c}d e;~(a b)c", "match('a': b); match(`{c}^d: e); match((a b)^c: )"),
        ("for(i in$x) a", "for(i in $x: a)"),
        ("for(i in'a'$x) a", "for(i in 'a'^$x: a)"),
        ("for(i in`{b}) a", "for(i in `{b}: a)"),
        ("for(i in(a b)c) a", "for(i in (a b)^c: a)"),
        ("fn'a'{b}", "fn(a: b)"),
        ("if(a)$x;while(a)'b'", "if(a: $x); while(a: 'b')"),
        ("fn^x", "fn^x"),
        ("echo in$x if'a'", "echo in^$x if^'a'"),
        ("!x @y ~z", "!x @y ~z"),
        ("'for' x", "'for' x"),
        ("cmp <{old} <{new}", "cmp <{old} <{new}"),
        ("tee >{a; b &}^c", "tee >{a; b&}^c"),
        ("<{a} b", "<{a} b"),
        ("$x a;(b c)", "$x a; (b c)"),
        ("`{a}", "`{a}"),
    ]);
}

#[test]
fn commands_are_read() {
    check_trees(&[
        ("", ""),
        (" ;; ", ""),
        ("a;b&c", "a; b&; c"),
        ("a&;b;", "a&; b"),
        ("x=1", "x=1"),
        ("x=1 y=(2 3) echo $x", "x=1 y=(2 3) echo $x"),
        ("*=(a b) 'if'=2 'a b'=''", "*=(a b) if=2 a b=''"),
        ("x=a^b$c", "x=a^b^$c"),
        (">f", "Write:1:f"),
        ("x=1 >f a", "x=1 a Write:1:f"),
        ("<a b >c d >>e <>f", "b d Read:0:a Write:1:c Append:1:e ReadWrite:0:f"),
        ("a >[2]b <[3] c >>[4]$d <>[5]'e'", "a Write:2:b Read:3:c Append:4:$d ReadWrite:5:'e'"),
        ("a >/dev/null >[2=1]", "a Write:1:/dev/null Copy:2:1"),
        ("a <[3=0] <>[4=5] >[1=] <[0=]", "a Copy:3:0 Copy:4:5 Close:1 Close:0"),
        ("a > [x]", "a Write:1:[x]"),
        ("a > <{b} < >{c}", "a Write:1:<{b} Read:0:>{c}"),
        ("a|b | c", "(a |1>0 b |1>0 c)"),
        ("a|[2]b |[3=4] c", "(a |2>0 b |4>3 c)"),
        ("a |\n\n# b\n c", "(a |1>0 c)"),
        ("a && b || c&&d", "(a And b Or c And d)"),
        ("a ||\nb &&\n\tc", "(a Or b And c)"),
        ("a | b && c | d &", "((a |1>0 b) And (c |1>0 d))&"),
        ("! a | b && c", "(not((a |1>0 b)) And c)"),
        ("a | ! b | c", "(a |1>0 not((b |1>0 c)))"),
        ("a && ! b", "(a And not(b))"),
        ("! ! @ a", "not(not(sub(a)))"),
        ("@ {a} >f | b", "sub((with(Write:1:f: {a}) |1>0 b))"),
        ("!{a};@{b}", "not({a}); sub({b})"),
        ("{a;b\nc}", "{a; b; c}"),
        ("{\n\n}", "{}"),
        ("{a&}|b", "({a&} |1>0 b)"),
        ("{a} >b <c", "with(Write:1:b Read:0:c: {a})"),
        ("x=1 >b {a} <c", "with(x=1 Write:1:b Read:0:c: {a})"),
        ("x=1 ! a", "with(x=1: not(a))"),
        ("if(a;b) c", "if(a; b: c)"),
        ("if() c", "if(: c)"),
        ("if(a) b && c", "if(a: (b And c))"),
        ("while(a) b || c;d", "while(a: (b Or c)); d"),
        ("for(i) a | b && c", "for(i: ((a |1>0 b) And c))"),
        ("if (a\nb) c && d | e", "if(a; b: (c And (d |1>0 e)))"),
        ("if(a)\n\n\tb", "if(a: b)"),
        ("if(! ~ $#* 0) a", "if(not(match($#*: 0)): a)"),
        ("if not a", "ifnot(a)"),
        ("if not\n{a}", "ifnot({a})"),
        ("if(a) {b} >c; if not d", "if(a: with(Write:1:c: {b})); ifnot(d)"),
        ("if(a) if(b) c", "if(a: if(b: c))"),
        ("a && if(b) c || d", "(a And if(b: (c Or d)))"),
        (">f if(a) b >g", "with(Write:1:f: if(a: b Write:1:g))"),
        ("for(i in a $b c^d) e $i", "for(i in a $b c^d: e $i)"),
        ("for(i in) a", "for(i in : a)"),
        ("for ( i ) a", "for(i: a)"),
        ("for(\ni in a)\na", "for(i in a: a)"),
        ("for('in' in in) a", "for(in in in: a)"),
        ("while(a) b", "while(a: b)"),
        ("while() {b}", "while(: {b})"),
        ("switch(a){}", "switch(a:)"),
        (
            "switch($x)\n{\ncase a b*\n\tc;d&\ncase *;e\ncase\n}",
            "switch($x: [a b*: c; d&] [*: e] [: ])",
        ),
        ("switch(a){b;case c;d}", "switch(a: [c: d])"),
        ("switch(a){case b;'case' c;case$x;casey}", "switch(a: [b: 'case' c; case^$x; casey])"),
        ("switch(a){case b;{case c}}", "switch(a: [b: {case c}])"),
        ("case a", "case a"),
        ("~ $x a* 'b'", "match($x: a* 'b')"),
        ("~ $x", "match($x: )"),
        ("~ $x a >f b", "with(Write:1:f: match($x: a b))"),
        ("fn a{b;c}", "fn(a: b; c)"),
        ("fn a {\n\tb $*\n}", "fn(a: b $*)"),
        ("fn a", "fn(a)"),
        ("fn a b 'c d'", "fn(a+b+c d)"),
        ("fn a b{c}", "fn(a+b: c)"),
        ("fn a b {c}", "fn(a+b: c)"),
        ("fn 'a b'; fn 'fn' {}", "fn(a b); fn(fn: )"),
        ("echo `{a | b; c}", "echo `{(a |1>0 b); c}"),
        ("echo (\na b)", "echo (a b)"),
        ("echo (a\nb # c\n\n\tc\n) d", "echo (a b c) d"),
        ("x=(a\n(b\nc)\n)e", "x=(a (b c))^e"),
        ("echo (\n) $(\nx\n)", "echo () $(x)"),
        ("for(i in a\n\tb\n) c", "for(i in a b: c)"),
        ("for(i in\na) b", "for(i in a: b)"),
        ("echo `{\na\n}", "echo `{a}"),
    ]);
}

#[test]
fn here_documents_are_read() {
    check_trees(&[
        ("a <<E\nb\n c\nE", r"a Here:0:E:b\n c\n"),
        ("a <<'E' >f\n$b\nE", r"a Here:0:E':$b\n Write:1:f"),
        ("a <<[3] E\nE", "a Here:3:E:"),
        ("a <<E;b <<F\n1\nE\n2\nF", r"a Here:0:E:1\n; b Here:0:F:2\n"),
        ("a <<E |\nx\nE\nb", r"(a Here:0:E:x\n |1>0 b)"),
        ("a <<'' b\nx\n", r"a b Here:0:':x\n"),
        ("a <<'E F' 'b\nc'\nE\nE F", r"a 'b\nc' Here:0:E F':E\n"),
        ("a <<E \\\nb\nE", "a b Here:0:E:"),
        ("a <<E # b\nE", "a Here:0:E:"),
        ("a <<E\\ \nx\nE\\", r"a Here:0:E\\:x\n"),
        ("fn f {\n\ta <<E\n{'\nE\n\tb\n}", r"fn(f: a Here:0:E:{\'\n; b)"),
        ("if(a <<E) {\nx\nE\n\tb <<E\ny\nE\n}", r"if(a Here:0:E:x\n: {b Here:0:E:y\n})"),
        ("echo `{a <<E} <<F\nx\nE\ny\nF", r"echo `{a Here:0:E:x\n} Here:0:F:y\n"),
        ("switch(a){a <<E\nx\nE\ncase b;c <<E\ny\nE\n}", r"switch(a: [b: c Here:0:E:y\n])"),
        ("a (`{b <<E}\nx\nE\nc)", r"a (`{b Here:0:E:x\n} c)"),
        ("{a <<E}\nx\nE", r"{a Here:0:E:x\n}"),
    ]);
}

#[test]
fn errors_say_what_and_where() {
    let deep = |open: &str| open.repeat(MAX_DEPTH + 1);
    let long = "a".repeat(MAX_WORD + 1);
    let rows: &[(&str, &str)] = &[
        ("a )\n", "line 1: unexpected )"),
        ("}\n", "line 1: unexpected }"),
        ("{a)\n", "line 1: unexpected )"),
        ("if(a}\n", "line 1: unexpected }"),
        ("{\na\n) \n", "line 3: unexpected )"),
        ("& a\n", "line 1: unexpected &"),
        ("a | | b\n", "line 1: unexpected |"),
        ("a | ;\n", "line 1: unexpected ;"),
        ("&& a\n", "line 1: unexpected &"),
        ("a = b\n", "line 1: unexpected ="),
        ("a b=c\n", "line 1: unexpected ="),
        ("a {b}\n", "line 1: unexpected {"),
        ("{a} b\n", "line 1: unexpected word"),
        ("{a}{b}\n", "line 1: unexpected {"),
        ("fn a{b} c\n", "line 1: unexpected word"),
        ("fn a $b\n", "line 1: bad name"),
        ("fn\n", "line 1: missing name"),
        ("fn $x{a}\n", "line 1: bad name"),
        ("fn ''{a}\n", "line 1: bad name"),
        ("$x=1\n", "line 1: bad name"),
        ("a^b=1\n", "line 1: bad name"),
        ("x=\n", "line 1: missing value after ="),
        ("x= a\n", "line 1: missing value after ="),
        ("in a\n", "line 1: unexpected in"),
        ("not a\n", "line 1: unexpected not"),
        ("!\n", "line 1: unexpected newline"),
        ("a; @;\n", "line 1: unexpected ;"),
        ("~\n", "line 1: missing subject after ~"),
        ("if a\n", "line 1: unexpected word"),
        ("if=1\n", "line 1: unexpected ="),
        ("if(a) ;\n", "line 1: unexpected ;"),
        ("for i\n", "line 1: unexpected word"),
        ("for(i on a) b\n", "line 1: unexpected word"),
        ("for$x\n", "line 1: unexpected $"),
        ("if$x\n", "line 1: unexpected $"),
        ("if`{a} b\n", "line 1: unexpected `"),
        ("in'a'\n", "line 1: unexpected in"),
        ("{a}$x\n", "line 1: unexpected $"),
        ("for() b\n", "line 1: missing name"),
        ("for(i\nin a) c\n", "line 1: unexpected newline"),
        ("for(i in a\n;) c\n", "line 2: unexpected ;"),
        ("switch() {}\n", "line 1: unexpected )"),
        ("switch(a b) {}\n", "line 1: unexpected word"),
        ("switch(a) b\n", "line 1: unexpected word"),
        ("switch(a) {case b & c}\n", "line 1: unexpected &"),
        ("switch(a) {case b >c\n}\n", "line 1: unexpected >"),
        ("echo (a\nb", "line 2: unexpected end of input"),
        ("echo (a\n^b)\n", "line 2: unexpected ^"),
        ("echo $x(\n1)\n", "line 1: unexpected newline"),
        ("echo $x(1\n2)\n", "line 1: unexpected newline"),
        ("echo (a;b)\n", "line 1: unexpected ;"),
        ("echo $\n", "line 1: missing variable name"),
        ("echo $.c\n", "line 1: missing variable name"),
        ("echo $ x\n", "line 1: missing variable name"),
        ("echo $# x\n", "line 1: missing variable name"),
        ("echo a^\n", "line 1: unexpected newline"),
        ("^a\n", "line 1: unexpected ^"),
        ("echo `a\n", "line 1: unexpected word"),
        ("a >\n", "line 1: missing file name"),
        ("a >>{b}\n", "line 1: missing file name"),
        ("a >[x]b\n", "line 1: bad descriptor"),
        ("a >[]b\n", "line 1: bad descriptor"),
        ("a >[1b\n", "line 1: bad descriptor"),
        ("a >[4294967296]b\n", "line 1: bad descriptor"),
        ("a >>[2=1]\n", "line 1: bad descriptor"),
        ("a <>[2=]\n", "line 1: bad descriptor"),
        ("a <<[2=1]b\n", "line 1: bad descriptor"),
        ("a |[2=] b\n", "line 1: bad descriptor"),
        ("a <<$x\n", "line 1: bad here document marker"),
        ("a <<'b\nc'\n", "line 2: bad here document marker"),
        ("a <<\n", "line 1: bad here document marker"),
        ("a 'b\n\nc' )\n", "line 3: unexpected )"),
        ("a \\\n)\n", "line 2: unexpected )"),
        ("a <<E |\n1\n2\nE\n)\n", "line 5: unexpected )"),
        ("a 'b", "line 1: unexpected end of input"),
        ("{a\n", "line 1: unexpected end of input"),
        ("a |", "line 1: unexpected end of input"),
        ("a <<E\nb", "line 2: unexpected end of input"),
        (&deep("{"), "line 1: nested too deeply"),
        (&deep("! "), "line 1: nested too deeply"),
        (&deep("$"), "line 1: nested too deeply"),
        (&format!("a {}", deep("(")), "line 1: nested too deeply"),
        (&deep("`{"), "line 1: nested too deeply"),
        (&deep("if(a) "), "line 1: nested too deeply"),
        (&long, "line 1: word too long"),
        (&format!("'{long}'"), "line 1: word too long"),
        (&format!("${long}"), "line 1: word too long"),
    ];
    check_rows(rows, |(text, expected)| {
        if cfg!(miri) && text.len() > MAX_WORD {
            return None;
        }
        let found = outcome(&parse(text.as_bytes(), true));
        let text = text.get(..40).unwrap_or(text);
        (found != *expected).then(|| format!("{text:?}: {found}, not {expected}"))
    });
}

/// What each line of commands of a script reads as, up to the first error.
#[test]
fn scripts_are_read() {
    let rows = [
        ("a; b & c", "a; b&; c"),
        ("a;b\nc", "a; b / c"),
        ("a &\nb", "a& / b"),
        ("a & b &", "a&; b&"),
        (";;a;;b;", "a; b"),
        ("a &; b", "a&; b"),
        ("a & & b", "line 1: unexpected &"),
        ("# hi", ""),
        ("echo a # b 'c\nd", "echo a / d"),
        ("echo 'a # b'", "echo 'a # b'"),
        ("a\\\nb", "a b"),
        ("a \\\n b", "a b"),
        ("\\\na", "a"),
        ("a\\\n", "a"),
        ("a\\", "a"),
        ("echo a\\b \\ c", "echo a\\\\b \\\\ c"),
        ("echo 'a\\\nb'", "echo 'a\\\\\\nb'"),
        ("a |\\\n b", "(a |1>0 b)"),
        ("a >\\\nf", "a Write:1:f"),
        ("if\\\n(a)\\\nb", "if(a: b)"),
        ("for(i\\\nin\\\na) b", "for(i in a: b)"),
        ("fn\\\na\\\n{b}", "fn(a: b)"),
        ("x=1\\\ny=2 a", "x=1 y=2 a"),
        ("echo $x\\\n(1)", "echo $x (1)"),
        ("echo a\\\n^b", "echo a^b"),
        ("# a \\\nb", " / b"),
        ("a | b && c || d", "((a |1>0 b) And c Or d)"),
        ("a || b && c", "(a Or b And c)"),
        ("a && b | c", "(a And (b |1>0 c))"),
        ("! a | b", "not((a |1>0 b))"),
        ("@ a | b", "sub((a |1>0 b))"),
        ("! a && b", "(not(a) And b)"),
        ("a && ! b || c", "(a And not(b) Or c)"),
        ("a && b &", "(a And b)&"),
        ("a | b &", "(a |1>0 b)&"),
        ("! ! a", "not(not(a))"),
        ("! @ a", "not(sub(a))"),
        ("@ {a; b} | c", "sub(({a; b} |1>0 c))"),
        ("a | b | c", "(a |1>0 b |1>0 c)"),
        ("{a && b} | c", "({(a And b)} |1>0 c)"),
        ("a |\nb", "(a |1>0 b)"),
        ("a &&\n\n# x\nb", "(a And b)"),
        ("a ||\nb", "(a Or b)"),
        ("a\n| b", "a / line 1: unexpected |"),
        ("a | ", "line 1: unexpected end of input"),
        ("a | ; b", "line 1: unexpected ;"),
        ("!a", "!a"),
        ("@{a}", "sub({a})"),
        ("!$x", "not($x)"),
        ("x=1 y=2 cmd", "x=1 y=2 cmd"),
        ("x=(a b)", "x=(a b)"),
        ("x=()", "x=()"),
        ("x=''", "x=''"),
        ("x =a", "line 1: unexpected ="),
        ("x=$y.c a", "x=$y^.c a"),
        ("x=1;y=2", "x=1; y=2"),
        ("x=1 | a", "(x=1 |1>0 a)"),
        ("x=1 {a} | b", "(with(x=1: {a}) |1>0 b)"),
        ("x=1 a | b", "(x=1 a |1>0 b)"),
        ("x=1 for(i) a", "with(x=1: for(i: a))"),
        ("echo a=b", "line 1: unexpected ="),
        ("echo 'a=b' 'a='b", "echo 'a=b' 'a='^b"),
        ("a=b=c", "line 1: unexpected ="),
        ("'x'=1", "x=1"),
        ("'for'=1", "for=1"),
        ("*=(a b)", "*=(a b)"),
        ("x=1 >f y=2 a", "x=1 y=2 a Write:1:f"),
        (">f a b", "a b Write:1:f"),
        ("a >f b <g c", "a b c Write:1:f Read:0:g"),
        ("a>f<g", "a Write:1:f Read:0:g"),
        ("a >>f", "a Append:1:f"),
        ("a <>f", "a ReadWrite:0:f"),
        ("a >[2]f", "a Write:2:f"),
        ("a >[2] f", "a Write:2:f"),
        ("a >>[2]f", "a Append:2:f"),
        ("a <[3]f", "a Read:3:f"),
        ("a <>[3]f", "a ReadWrite:3:f"),
        ("a >[2=1]", "a Copy:2:1"),
        ("a <[4=5] <>[6=7]", "a Copy:4:5 Copy:6:7"),
        ("a >[2=] <[0=]", "a Close:2 Close:0"),
        ("a >[2=1] >/dev/null", "a Copy:2:1 Write:1:/dev/null"),
        ("a >[x]f", "line 1: bad descriptor"),
        ("a >[]f", "line 1: bad descriptor"),
        ("a >[2f", "line 1: bad descriptor"),
        ("a >[99999999999]f", "line 1: bad descriptor"),
        ("a > ;", "line 1: missing file name"),
        ("a >$x.c", "a Write:1:$x^.c"),
        ("{a} >f <g", "with(Write:1:f Read:0:g: {a})"),
        ("{a} >f | b", "(with(Write:1:f: {a}) |1>0 b)"),
        (">f {a} <g", "with(Write:1:f Read:0:g: {a})"),
        ("if(a){b} >f", "if(a: with(Write:1:f: {b}))"),
        ("a >{b; c}", "a >{b; c}"),
        ("a > >{b}", "a Write:1:>{b}"),
        ("a |[2] b", "(a |2>0 b)"),
        ("a |[3=1] b", "(a |1>3 b)"),
        ("a |[2=]b", "line 1: bad descriptor"),
        ("a|b", "(a |1>0 b)"),
        ("a <<E\nx $y\nE\nb", "a Here:0:E:x $y\\n / b"),
        ("a <<'E F' b\nx\nE F\n", "a b Here:0:E F':x\\n"),
        ("a <<E <<F\n1\nE\n2\nF\n", "a Here:0:E:1\\n Here:0:F:2\\n"),
        ("a <<E | b <<F; c\n1\nE\n2\nF\nd", "(a Here:0:E:1\\n |1>0 b Here:0:F:2\\n); c / d"),
        ("{a <<E; b\nx\nE\nc}", "{a Here:0:E:x\\n; b; c}"),
        ("fn f{a <<E}\nfor(\nE\nf", "fn(f: a Here:0:E:for(\\n) / f"),
        ("a <<E\nE", "a Here:0:E:"),
        ("a <<E\n E\nE \nE", "a Here:0:E: E\\nE \\n"),
        ("a <<E\nx", "line 2: unexpected end of input"),
        ("a <<[3]E\nE\n", "a Here:3:E:"),
        ("a <<$x\nE", "line 1: bad here document marker"),
        ("a <<\nE", "line 1: bad here document marker"),
        ("a <<E 'p\nq'\nx\nE", "a 'p\\nq' Here:0:E:x\\n"),
        ("a `{b <<E}\nx\nE", "a `{b Here:0:E:x\\n}"),
        ("if(a <<E) b\nx\nE", "if(a Here:0:E:x\\n: b)"),
        ("if(a <<E)\nx\nE\nb", "if(a Here:0:E:x\\n: b)"),
        ("switch(a <<E){}", "line 1: unexpected <"),
        ("switch(a){case b; c <<E\nx\nE\ncase d; e}", "switch(a: [b: c Here:0:E:x\\n] [d: e])"),
        ("a <<E # c\nx\nE", "a Here:0:E:x\\n"),
        ("a <<E \\\nb\nx\nE", "a b Here:0:E:x\\n"),
        ("a (<<E)", "line 1: unexpected <"),
        ("'it''s'", "'it\\'s'"),
        ("''''", "'\\''"),
        ("a 'b\nc' d", "a 'b\\nc' d"),
        ("a 'b\nc", "line 2: unexpected end of input"),
        ("a 'b\nc' )", "line 2: unexpected )"),
        ("cc -^$flags $stem^.c", "cc -^$flags $stem^.c"),
        ("a $#x $\"x $#x.c", "a $#x $\"x $#x^.c"),
        ("a'b'c", "a^'b'^c"),
        ("'a'$x", "'a'^$x"),
        ("$x$y", "$x^$y"),
        ("a`{b}c", "a^`{b}^c"),
        ("a $x(1) $x (1)", "a $<x>[1] $x (1)"),
        ("a $x(1).c", "a $<x>[1]^.c"),
        ("a (b c)d", "a (b c)^d"),
        ("a (b c)'d'(e)", "a (b c)^'d' (e)"),
        ("a b(c)", "a b (c)"),
        ("a $x^(1)", "a $x^(1)"),
        ("a b ^ c", "a b^c"),
        ("a ^b", "a^b"),
        ("a^", "line 1: unexpected newline"),
        ("a^^b", "line 1: unexpected ^"),
        ("$x_1*a.b", "$x_1*a^.b"),
        ("a $x-1", "a $x^-1"),
        ("a $", "line 1: missing variable name"),
        ("a $-x", "line 1: missing variable name"),
        ("a $'b c'd", "a $'b c'^d"),
        ("a $* $1 $10 $#* $\"* $*(2)", "a $* $1 $10 $#* $\"* $<*>[2]"),
        ("a $$x $$$x", "a $$x $$$x"),
        ("a $x(2 3-4 5- $y)", "a $<x>[2 3-4 5- $y]"),
        ("a $x(2\n3)", "line 1: unexpected newline"),
        ("a $x()", "a $<x>[]"),
        ("a $(b c)", "a $(b c)"),
        ("a $`{b}", "a $`{b}"),
        ("a (b (c d) ())", "a (b (c d) ())"),
        ("a (b\n# x\n c\n)", "a (b c)"),
        ("x=(\n a\n b\n) c", "x=(a b) c"),
        ("((echo) (hi there) everybody)", "((echo) (hi there) everybody)"),
        ("a (b", "line 1: unexpected end of input"),
        ("a `b", "line 1: unexpected word"),
        ("a `{b\nc}", "a `{b; c}"),
        ("if(a) b", "if(a: b)"),
        ("if(a; b &\nc) d", "if(a; b&; c: d)"),
        ("if(a)\n\nb", "if(a: b)"),
        ("if() a", "if(: a)"),
        ("if(a) b\nif not c", "if(a: b) / ifnot(c)"),
        ("if(a) b; if not c", "if(a: b); ifnot(c)"),
        ("{if(a) b\nif not {c}}", "{if(a: b); ifnot({c})}"),
        ("if(a)", "line 1: unexpected end of input"),
        ("if(a);", "line 1: unexpected ;"),
        ("in", "line 1: unexpected in"),
        ("'if' a", "'if' a"),
        ("echo if not for in ~ ! @", "echo if not for in ~ ! @"),
        ("for(i in a b) c", "for(i in a b: c)"),
        ("for(i in a\nb\n) c", "for(i in a b: c)"),
        ("for(i) {c}", "for(i: {c})"),
        ("for(i in) c", "for(i in : c)"),
        ("for(i in $*)c $i", "for(i in $*: c $i)"),
        ("for($i) c", "line 1: bad name"),
        ("for() c", "line 1: missing name"),
        ("for(i a) c", "line 1: unexpected word"),
        ("while() b", "while(: b)"),
        ("while(! a) {b; c}", "while(not(a): {b; c})"),
        ("switch($x){case a b; c; d\ncase *; e}", "switch($x: [a b: c; d] [*: e])"),
        ("switch($x)\n{\ncase a\n\tb\n}", "switch($x: [a: b])"),
        ("switch(a){case b;}", "switch(a: [b: ])"),
        (
            "switch(a){case b; switch(c){case d; e}; f\ncase g}",
            "switch(a: [b: switch(c: [d: e]); f] [g: ])",
        ),
        ("switch(a){case b; {case c; d}}", "switch(a: [b: {case c; d}])"),
        ("switch(a){case b; c &\ncase d}", "switch(a: [b: c&] [d: ])"),
        ("switch(a b){}", "line 1: unexpected word"),
        ("switch((a b)){}", "switch((a b):)"),
        ("switch(){}", "line 1: unexpected )"),
        ("{a; b}", "{a; b}"),
        ("{\na\nb\n}", "{a; b}"),
        ("{}", "{}"),
        ("fn a{b; c}", "fn(a: b; c)"),
        ("fn a {\nb\n}", "fn(a: b)"),
        ("fn a; b", "fn(a); b"),
        ("fn a{}", "fn(a: )"),
        ("fn a{fn b{c}}", "fn(a: fn(b: c))"),
        ("fn a{b} >f", "line 1: unexpected >"),
        ("~ $x a b*", "match($x: a b*)"),
        ("~ (a b) c", "match((a b): c)"),
        ("~ $#* 0 || a", "(match($#*: 0) Or a)"),
        ("~ a", "match(a: )"),
        ("! ~ $x a", "not(match($x: a))"),
        ("if(~ $x 'a*' [~b]) c", "if(match($x: 'a*' [~b]): c)"),
        ("~ $x a >f", "with(Write:1:f: match($x: a))"),
        ("switch(a){case b; >f case c}", "switch(a: [b: case c Write:1:f])"),
        ("switch(a){case b; 'case' c}", "switch(a: [b: 'case' c])"),
        ("a\n\n b )", "a /  / line 1: unexpected )"),
        ("{\na\n) }", "line 3: unexpected )"),
    ];
    check_rows(&rows, |(text, expected)| {
        let mut at = 0;
        let mut seen = Vec::new();
        while at < text.len() {
            let parsed = parse(&text.as_bytes()[at..], true);
            seen.push(outcome(&parsed));
            let Parsed::Complete(list, len) = &parsed else { break };
            if let Err(wrong) = check_print(list) {
                return Some(wrong);
            }
            at += len;
        }
        let whole = parse(text.as_bytes(), true);
        for len in (0..text.len()).step_by(if cfg!(miri) { 7 } else { 1 }) {
            let part = parse(&text.as_bytes()[..len], false);
            if matches!(part, Parsed::Error(_)) && part != whole {
                return Some(format!("{:?}: {}", &text[..len], outcome(&part)));
            }
        }
        let seen = seen.join(" / ");
        (seen != *expected).then(|| format!("{text:?}: {seen}, not {expected}"))
    });
}

#[test]
fn limits_are_reached() {
    let depth = MAX_DEPTH - 1;
    let lines = [
        format!("{}a{}\n", "{".repeat(depth - 1), "}".repeat(depth - 1)),
        format!("{}a\n", "if(b) ".repeat(depth - 1)),
        format!("a {}{}\n", "(".repeat(depth), ")".repeat(depth)),
        format!("a {}\n", "b".repeat(if cfg!(miri) { 100 } else { MAX_WORD })),
        format!("a{}\n", " | a".repeat(MAX_DEPTH * 3)),
        format!("a{}\n", "^b".repeat(MAX_DEPTH * 3)),
    ];
    check_rows(&lines, |line| match parse(line.as_bytes(), false) {
        Parsed::Complete(list, _) => check_print(&list).err(),
        parsed => Some(outcome(&parsed)),
    });
    let nested = format!("{}a{}", "(".repeat(depth - 1), ")".repeat(depth - 1));
    assert_eq!(Fake::new().eval(&nested), "<a>");
    if cfg!(miri) {
        return;
    }
    let long = "a ".repeat(MAX_COMMAND / 2);
    assert!(matches!(parse(&long.as_bytes()[2..], false), Parsed::NeedMore));
    assert_eq!(outcome(&parse(long.as_bytes(), false)), "line 1: command too long");
    let body = format!("a <<E\n{long}");
    assert_eq!(outcome(&parse(body.as_bytes(), false)), "line 2: command too long");
}

#[test]
fn a_line_is_read_at_a_time() {
    let input = b"a\nb {\n} \n  \nfn f {\nb <<E\n}\nE\n}; c\nd";
    let mut at = 0;
    let mut seen = Vec::new();
    while at < input.len() {
        let Parsed::Complete(list, len) = parse(&input[at..], true) else {
            at += input[at..].iter().position(|&byte| byte == b'\n').unwrap() + 1;
            seen.push("error".to_string());
            continue;
        };
        at += len;
        seen.push(show(&list));
    }
    let expected = ["a", "error", "error", "", r"fn(f: b Here:0:E:}\n); c", "d"];
    assert_eq!(seen, expected);
    assert_eq!(parse(b"", true), Parsed::Complete(List::default(), 0));
    assert_eq!(parse(b"", false), Parsed::NeedMore);
}

fn bytes(items: &[&str]) -> Vec<Vec<u8>> {
    items.iter().map(|item| item.as_bytes().to_owned()).collect()
}

/// A shell with variables, files in memory, and `echo`.
struct Fake {
    variables: BTreeMap<Vec<u8>, Vec<Vec<u8>>>,
    /// Paths of files, and of directories with a `/` at the end.
    files: Vec<&'static str>,
}

impl Fake {
    fn new() -> Fake {
        let mut variables = BTreeMap::new();
        let mut set = |name: &str, value: &[&str]| {
            variables.insert(name.as_bytes().to_owned(), bytes(value));
        };
        set("*", &["one", "two", "three"]);
        set("ifs", &[" \t\n"]);
        set("x", &["a"]);
        set("l", &["1", "2", "3"]);
        set("name", &["l"]);
        set("star", &["*"]);
        set("empty", &[""]);
        set("a b", &["blank"]);
        set("two", &["p q", "r"]);
        set("tmp", &["/tmp"]);
        let files = vec![
            "/", "/tmp/", "/tmp/a.c", "/tmp/b.c", "/tmp/c.h", "./", "a.c", "b.c", ".hid", "d/",
            "d/a.c", "d/e/", "d/e/f.c", "*", "[x", "d2/", "d2/a.c", "\u{e9}",
        ];
        Fake { variables, files }
    }

    fn eval(&mut self, text: &str) -> String {
        let text = format!("echo {text}\n");
        let Parsed::Complete(list, _) = parse(text.as_bytes(), false) else {
            return format!("{text}: not a command");
        };
        let Command::Simple(simple) = &list.items[0].command else { unreachable!() };
        match arguments(&simple.words[1..], self) {
            Ok(values) => show_values(&values),
            Err(error) => error.to_string(),
        }
    }
}

fn show_values(values: &[Vec<u8>]) -> String {
    let values: Vec<_> =
        values.iter().map(|value| format!("<{}>", String::from_utf8_lossy(value))).collect();
    values.concat()
}

impl Directories for Fake {
    fn names(&mut self, directory: &[u8]) -> Result<Vec<Vec<u8>>, Error> {
        if directory == b"/error" {
            return Err(Error::new("interrupted"));
        }
        let prefix = match directory {
            b"." => String::new(),
            b"/" => "/".to_string(),
            _ => format!("{}/", core::str::from_utf8(directory).unwrap()),
        };
        let mut names = vec![b".".to_vec(), b"..".to_vec()];
        if !prefix.is_empty() && !self.files.contains(&&*prefix) {
            names.clear();
        }
        for file in self.files.iter().rev() {
            if let Some(name) = file.strip_prefix(&*prefix) {
                let name = name.strip_suffix('/').unwrap_or(name);
                if !name.is_empty() && !name.contains('/') && name != "." {
                    names.push(name.as_bytes().to_owned());
                    names.push(name.as_bytes().to_owned());
                }
            }
        }
        Ok(names)
    }

    fn exists(&mut self, path: &[u8]) -> Result<bool, Error> {
        let path = core::str::from_utf8(path).unwrap();
        Ok(self.files.iter().any(|file| {
            *file == path || !path.ends_with('/') && file.strip_suffix('/') == Some(path)
        }))
    }
}

impl World for Fake {
    fn variable(&self, name: &[u8]) -> &[Vec<u8>] {
        assert!(value::number(name).is_none());
        self.variables.get(name).map_or(&[], |value| value)
    }

    fn output(&mut self, commands: &List) -> Result<Vec<u8>, Error> {
        let mut output = Vec::new();
        for item in &commands.items {
            let Command::Simple(simple) = &item.command else {
                return Err(Error::new("only simple commands"));
            };
            let values = arguments(&simple.words, self)?;
            output.extend(join(&values[1..])?);
            if values[0] == b"echo" {
                output.push(b'\n');
            }
        }
        Ok(output)
    }

    fn pipe_name(&mut self, end: End, commands: &List) -> Result<Vec<u8>, Error> {
        Ok(format!("/fd/{end:?}-{}", show(commands)).into_bytes())
    }
}

#[track_caller]
fn check_values(fake: &mut Fake, rows: &[(&str, &str)]) {
    let fake = core::cell::RefCell::new(fake);
    check_rows(rows, |(text, expected)| {
        let found = fake.borrow_mut().eval(text);
        (found != *expected).then(|| format!("{text}: {found}, not {expected}"))
    });
}

#[test]
fn words_come_to_lists() {
    const CARET: &str = "mismatched list lengths in concatenation";
    const NAME: &str = "variable name not singleton";
    check_values(
        &mut Fake::new(),
        &[
            ("a 'b c' ''", "<a><b c><>"),
            ("(a (b c) () ((d)))", "<a><b><c><d>"),
            ("()", ""),
            ("$x $l", "<a><1><2><3>"),
            ("$none", ""),
            ("$empty", "<>"),
            ("$'a b' $(x) $`{echo x}", "<blank><a><a>"),
            ("$$name", "<1><2><3>"),
            ("$l", "<1><2><3>"),
            ("$$l", NAME),
            ("$() ", NAME),
            ("$$none", NAME),
            ("$#(a b)", NAME),
            ("$\"$none", NAME),
            ("$*", "<one><two><three>"),
            ("$1 $3 $4 $0 $99999999999999999999999", "<one><three>"),
            ("$1(1) $1(2) $#1 $#4 $\"2", "<one><1><0><two>"),
            ("$l(2)", "<2>"),
            ("$l(3 1 1)", "<3><1><1>"),
            ("$l(2-3) $l(2-)", "<2><3><2><3>"),
            ("$l(2-9 0 4 9- 0-1)", "<2><3><1>"),
            ("$l(3-2 a -2 1-2-3 '' - 1x * 1-x)", ""),
            ("$l($l(2))", "<2>"),
            ("$l(`{echo 1 3})", "<1><3>"),
            ("$l()", ""),
            ("$l(99999999999999999999999 2-99999999999999999999999)", "<2><3>"),
            ("$$name(1)", "<1><2><3>"),
            ("$($name)(1)", "<1>"),
            ("$#l $#none $#empty $#$name $#*", "<3><0><1><3><3>"),
            ("$\"l $\"none $\"two", "<1 2 3><><p q r>"),
            ("a^b", "<ab>"),
            ("a^$l", "<a1><a2><a3>"),
            ("$l^a", "<1a><2a><3a>"),
            ("$l.c -$l", "<1.c><2.c><3.c><-1><-2><-3>"),
            ("(a b c)^$l", "<a1><b2><c3>"),
            ("(a b)^(1 2)^z", "<a1z><b2z>"),
            ("(a b)$x `{echo a b}.c $l(1 2).c", "<aa><ba><a.c><b.c><1.c><2.c>"),
            ("()^()", ""),
            ("()^a", CARET),
            ("a^$none", CARET),
            ("(a b)^()", CARET),
            ("(a b)^$l", CARET),
            ("''^$l", "<1><2><3>"),
            ("`{echo a  b}", "<a><b>"),
            ("`{echo '  a' ; echo 'b\tc'}", "<a><b><c>"),
            ("`{echo}", ""),
            ("`{print}", ""),
            ("a^`{echo $l}", "<a1><a2><a3>"),
            ("`{a | b}", "only simple commands"),
            ("<{a b} >{c}", "</fd/Output-a b></fd/Input-c>"),
        ],
    );
}

/// Words with variables of their own, among other files.
#[test]
fn words_come_to_lists_of_names() {
    type Row = (&'static str, &'static [(&'static str, &'static [&'static str])], &'static str);
    let rows: &[Row] = &[
        ("a b 'c d'", &[], "<a><b><c d>"),
        ("$x", &[("x", &["a", "b"])], "<a><b>"),
        ("$x", &[], ""),
        ("''", &[], "<>"),
        ("$#x $#y $#z", &[("x", &["a", "b"]), ("z", &[""])], "<2><0><1>"),
        ("$\"x $\"y", &[("x", &["a", "b c"])], "<a b c><>"),
        ("$1 $2 $3 $0", &[("*", &["a", "b"])], "<a><b>"),
        ("$10", &[("*", &["1", "2", "3", "4", "5", "6", "7", "8", "9", "ten"])], "<ten>"),
        ("$#* $\"* $*", &[("*", &["a", "b"])], "<2><a b><a><b>"),
        ("$#1 $#5", &[("*", &["a", "b"])], "<1><0>"),
        ("$$x", &[("x", &["y"]), ("y", &["1", "2"])], "<1><2>"),
        ("$$x", &[("x", &["y", "z"])], "variable name not singleton"),
        ("$$x", &[], "variable name not singleton"),
        ("$(x)", &[("x", &["v"])], "<v>"),
        ("$'x y'", &[("x y", &["v"])], "<v>"),
        ("$x(2 3-4 5-)", &[("x", &["a", "b", "c", "d", "e", "f"])], "<b><c><d><e><f>"),
        ("$x(3 1 1)", &[("x", &["a", "b", "c"])], "<c><a><a>"),
        ("$x(0) $x(9) $x(2-1) $x(q) $x(-2)", &[("x", &["a", "b", "c"])], ""),
        ("$x(2-9)", &[("x", &["a", "b", "c"])], "<b><c>"),
        ("$x($y)", &[("x", &["a", "b", "c"]), ("y", &["3", "1"])], "<c><a>"),
        ("$x($#x)", &[("x", &["a", "b", "c"])], "<c>"),
        ("$*(2-)", &[("*", &["a", "b", "c"])], "<b><c>"),
        ("$x()", &[("x", &["a"])], ""),
        ("$x(99999999999999999999999)", &[("x", &["a"])], ""),
        ("$$x(2)", &[("x", &["p", "q"]), ("q", &["v"])], "<v>"),
        ("(a b)^(c d)", &[], "<ac><bd>"),
        ("a^(b c)", &[], "<ab><ac>"),
        ("(a b)^c", &[], "<ac><bc>"),
        ("(a b)^(c d e)", &[], "mismatched list lengths in concatenation"),
        ("a^()", &[], "mismatched list lengths in concatenation"),
        ("()^(a b)", &[], "mismatched list lengths in concatenation"),
        ("()^()", &[], ""),
        ("$x.c", &[("x", &["p", "q"])], "<p.c><q.c>"),
        ("-$x", &[("x", &["p", "q"])], "<-p><-q>"),
        ("$x.c", &[], "mismatched list lengths in concatenation"),
        ("$x''", &[("x", &[""])], "<>"),
        ("(a b)^(1 2)^.c", &[], "<a1.c><b2.c>"),
        ("(a (b c) ())", &[], "<a><b><c>"),
        ("$x$y", &[("x", &["1", "2"]), ("y", &["a", "b"])], "<1a><2b>"),
        ("`{print ' a  b\n\tc\n'}", &[], "<a><b><c>"),
        ("`{print 'a:b::c'}", &[("ifs", &[":"])], "<a><b><c>"),
        ("`{print 'a:b c'}", &[("ifs", &[":", " "])], "<a><b><c>"),
        ("`{print 'a b\n'}", &[("ifs", &[])], "<a b\n>"),
        ("`{print 'a b\n'}", &[("ifs", &[""])], "<a b\n>"),
        ("`{print ''}", &[], ""),
        ("`{print 'xéy'}", &[("ifs", &["é"])], "<x><y>"),
        ("a`{print 'b c'}", &[], "<ab><ac>"),
        ("`{print '*.c'}", &[], "<*.c>"),
        ("*", &[], "<.hid><a.c><b.c><c.h><lib><src><x*y><é>"),
        ("*.c", &[], "<a.c><b.c>"),
        ("'*'.c", &[], "<*.c>"),
        ("'*.c'", &[], "<*.c>"),
        ("?.c", &[], "<a.c><b.c>"),
        ("?", &[], "<é>"),
        ("[ab].c", &[], "<a.c><b.c>"),
        ("[~a].*", &[], "<b.c><c.h>"),
        ("[a-b].?", &[], "<a.c><b.c>"),
        ("[b-a].c", &[], "<[b-a].c>"),
        ("['a-b'].c", &[], "<a.c><b.c>"),
        ("[a.c", &[], "<[a.c>"),
        ("*.zz", &[], "<*.zz>"),
        ("$x", &[("x", &["*.c"])], "<*.c>"),
        ("$x^/*.c", &[("x", &["/tmp"])], "</tmp/1.c></tmp/2.c>"),
        ("$x/*.c", &[("x", &["/tmp", "src"])], "</tmp/1.c></tmp/2.c><src/m.c><src/n.c>"),
        ("$x^.c", &[("x", &["*"])], "<*.c>"),
        ("$x*", &[("x", &["*"]), ("x*", &["v"])], "<v>"),
        ("$x^*", &[("x", &["*"])], "<**>"),
        ("*'*'*", &[], "<x*y>"),
        ("*/*.c", &[], "<lib/m.c><src/m.c><src/n.c>"),
        ("*/m.c", &[], "<lib/m.c><src/m.c>"),
        ("*/deep/*", &[], "<src/deep/z.c>"),
        ("src/*", &[], "<src/deep><src/m.c><src/n.c>"),
        ("src*.c", &[], "<src*.c>"),
        ("*/", &[], "<lib/><src/>"),
        (".*", &[], "<.><..><.hid>"),
        ("..*", &[], "<..>"),
        (".?", &[], "<..>"),
        ("[.]*", &[], "<.hid>"),
        ("?hid", &[], "<.hid>"),
        ("../*", &[], "<../up>"),
        ("./*.c", &[], "<./a.c><./b.c>"),
        ("/*", &[], "</bin></tmp>"),
        ("//*", &[], "<//bin><//tmp>"),
        ("/*/rc", &[], "</bin/rc>"),
        ("/error/*", &[], "interrupted"),
        ("(*.c c.h *.c)", &[], "<a.c><b.c><c.h><a.c><b.c>"),
        ("(a b)*", &[], "<a.c><b.c>"),
        ("zz^(*.c)", &[], "<zz*.c>"),
    ];
    let files = [
        "/",
        "/tmp/",
        "/tmp/1.c",
        "/tmp/2.c",
        "/tmp/3.h",
        "/bin/",
        "/bin/rc",
        "/bin/ls",
        "./",
        "../",
        "../up",
        ".hid",
        "a.c",
        "b.c",
        "c.h",
        "x*y",
        "\u{e9}",
        "src/",
        "src/m.c",
        "src/n.c",
        "src/deep/",
        "src/deep/z.c",
        "lib/",
        "lib/m.c",
        "lib/q.a",
    ];
    check_rows(rows, |(text, variables, expected)| {
        let mut fake = Fake { variables: BTreeMap::new(), files: files.to_vec() };
        fake.variables.insert(b"ifs".to_vec(), bytes(&[" \t\n"]));
        for (name, value) in *variables {
            fake.variables.insert(name.as_bytes().to_owned(), bytes(value));
        }
        let found = fake.eval(text);
        (found != *expected).then(|| format!("{text}: {found}, not {expected}"))
    });
}

#[test]
fn backquotes_split_by_ifs() {
    let mut fake = Fake::new();
    let mut check = |ifs: &[&str], rows: &[(&str, &str)]| {
        fake.variables.insert(b"ifs".to_vec(), bytes(ifs));
        check_values(&mut fake, rows);
    };
    check(&[""], &[("`{echo a b}", "<a b\n>"), ("`{print}", "<>")]);
    check(&[], &[("`{echo a b}", "<a b\n>")]);
    check(&["\n"], &[("`{echo a b; echo; echo c}", "<a b><c>")]);
    check(&["\u{e9}", ":"], &[("`{print 'a\u{e9}b:\u{e8}'}", "<a><b><\u{e8}>")]);
}

#[test]
fn patterns_expand_to_names() {
    check_values(
        &mut Fake::new(),
        &[
            ("*.c", "<a.c><b.c>"),
            ("'*'.c", "<*.c>"),
            ("'*'", "<*>"),
            ("a'*'b*", "<a*b*>"),
            ("$star $star.c", "<*><*.c>"),
            ("`{echo '*'}", "<*>"),
            ("'*'^*", "<*>"),
            ("'['^*", "<[x>"),
            ("*", "<*><.hid><[x><a.c><b.c><d><d2><\u{e9}>"),
            (".*", "<.><..><.hid>"),
            ("'.'*", "<.><..><.hid>"),
            ("[.]*", "<.hid>"),
            ("?", "<*><d><\u{e9}>"),
            ("??", "<[x><d2>"),
            ("*.x *.y", "<*.x><*.y>"),
            ("*.x'*'", "<*.x*>"),
            ("$tmp^/*.c", "</tmp/a.c></tmp/b.c>"),
            ("/tmp/*.c", "</tmp/a.c></tmp/b.c>"),
            ("/t*/[ab].c", "</tmp/a.c></tmp/b.c>"),
            ("/*", "</tmp>"),
            ("//t*", "<//tmp>"),
            ("*/a.c", "<d/a.c><d2/a.c>"),
            ("d*/*.c", "<d/a.c><d2/a.c>"),
            ("*/e/*.c", "<d/e/f.c>"),
            ("*/e/", "<d/e/>"),
            ("d//a.*", "<d//a.c>"),
            ("[ad]*", "<a.c><d><d2>"),
            ("[~ad]*.c", "<b.c>"),
            ("(*.c)^x", "<*.cx>"),
            ("[x", "<[x>"),
            ("*[x", "<*[x>"),
            ("d[/]a.c", "<d[/]a.c>"),
            ("$l(*)", ""),
            ("nothing/*", "<nothing/*>"),
            ("/error/*", "interrupted"),
        ],
    );
}

fn pattern(text: &str) -> Text {
    let mut fake = Fake::new();
    let Parsed::Complete(list, _) = parse(format!("~ x {text}\n").as_bytes(), false) else {
        panic!("{text}");
    };
    let Command::Match { patterns: words, .. } = &list.items[0].command else { panic!("{text}") };
    patterns(words, &mut fake).unwrap().remove(0)
}

#[test]
fn patterns_match_strings() {
    let rows: &[(&str, &[u8], bool, bool)] = &[
        ("abc", b"abc", true, true),
        ("abc", b"abcd", false, false),
        ("abc", b"ab", false, false),
        ("''", b"", true, true),
        ("*", b"", true, true),
        ("*", b"a/b", true, false),
        ("a*c", b"ac", true, true),
        ("a*c", b"abcbc", true, true),
        ("a*c", b"abcb", false, false),
        ("*a*b*", b"xxaxxbxx", true, true),
        ("*a*b*", b"xxbxxaxx", false, false),
        ("**", b"ab", true, true),
        ("a?c", b"abc", true, true),
        ("a?c", b"a/c", true, false),
        ("?", b"", false, false),
        ("?", "\u{e9}".as_bytes(), true, true),
        ("?", b"\xff", true, true),
        ("?", b"\xc3x", false, false),
        ("*\u{e9}", "a\u{e9}".as_bytes(), true, true),
        ("'\u{e9}'^?", "\u{e9}\u{1f600}".as_bytes(), true, true),
        ("[abc]", b"b", true, true),
        ("[abc]", b"d", false, false),
        ("[a-c]x", b"bx", true, true),
        ("[a-c]", b"-", false, false),
        ("[c-a]", b"b", false, false),
        ("[~a-c]", b"d", true, true),
        ("[~a-c]", b"b", false, false),
        ("[~a-c]", b"", false, false),
        ("[a~]", b"~", true, true),
        ("['~'a]", b"~", true, true),
        ("[-a]", b"-", true, true),
        ("[a-]", b"-", true, true),
        ("[a-]", b"a", true, true),
        ("[a'-'c]", b"b", false, false),
        ("[a'-'c]", b"-", true, true),
        ("[']']", b"]", true, true),
        ("[]", b"]", false, false),
        ("[]a]", b"a]", false, false),
        ("[~]", b"]", true, true),
        ("[*?[]", b"[", true, true),
        ("[\u{e0}-\u{ef}]", "\u{e9}".as_bytes(), true, true),
        ("[~a]", b"/", true, false),
        ("[/]", b"/", true, false),
        ("a[b", b"a[b", true, true),
        ("a*[b", b"a*[b", true, true),
        ("[~~]", b"a", true, true),
        ("[~~]", b"~", false, false),
        ("a[~x]c", b"abc", true, true),
        ("a*X?", b"aXbXc", true, true),
        ("a*[b", b"ac[b", false, false),
        ("'*'", b"a", false, false),
        ("a'*'b*", b"a*bc", true, true),
        ("a'*'b*", b"axbc", false, false),
        ("$star", b"a", false, false),
        ("$star", b"*", true, true),
        ("*", b".", true, false),
        ("*", b"..", true, false),
        ("*", b".a", true, true),
        ("*", b"...", true, true),
        (".*", b"..", true, true),
        ("?.", b"..", true, false),
        ("*/*", b"a/b", true, true),
        ("*/*", b"a/..", true, false),
        ("*/*", b"a/b/c", true, false),
        ("/*", b"/a", true, true),
        ("*/", b"a/", true, true),
    ];
    check_rows(rows, |(text, string, is_match, is_path)| {
        let text = pattern(text);
        let found = (Pattern::new(&text).matches(string), matches_path(&text, string));
        let shown = (text.bytes().escape_ascii(), string.escape_ascii());
        (found != (*is_match, *is_path)).then(|| format!("{} on {}: {found:?}", shown.0, shown.1))
    });
}

#[test]
fn any_element_of_a_subject_may_match() {
    let rows: &[(&[&str], &[&str], bool)] = &[
        (&["a"], &["a"], true),
        (&["a", "b/c"], &["x", "b*"], true),
        (&["a", "b"], &["c", "d"], false),
        (&["a", "b"], &["'a b'"], false),
        (&[], &["*", "''"], false),
        (&[""], &["''"], true),
        (&["a"], &[], false),
    ];
    check_rows(rows, |(subject, patterns, expected)| {
        let texts: Vec<Text> = patterns.iter().map(|text| pattern(text)).collect();
        let found = matches_any(&bytes(subject), &texts);
        (found != *expected).then(|| format!("{subject:?} on {patterns:?}: {found}"))
    });
}

#[test]
fn matching_takes_no_exponential_time() {
    let len = if cfg!(miri) { 100 } else { 20_000 };
    let string = "a".repeat(len);
    let stars = pattern(&"a*".repeat(20));
    assert!(Pattern::new(&stars).matches(string.as_bytes()));
    let failing = pattern(&format!("{}b", "a*".repeat(20)));
    assert!(!Pattern::new(&failing).matches(string.as_bytes()));
    assert!(!matches_path(&failing, string.as_bytes()));
}

#[test]
fn quoting_is_kept_by_the_byte() {
    let rows: &[(&str, &str, &str)] = &[
        ("a'*'b*", "a*b*", "0100"),
        ("'*'^*", "**", "10"),
        ("$star^*", "**", "10"),
        ("*^`{echo '?'}", "*?", "01"),
        ("$#l^*", "3*", "10"),
        ("$\"l^*", "1 2 3*", "111110"),
    ];
    check_rows(rows, |(word, bytes, marks)| {
        let text = pattern(word);
        let found: String = text.marks().iter().map(|&mark| if mark { '1' } else { '0' }).collect();
        (text.bytes() != bytes.as_bytes() || found != *marks).then(|| format!("{word}: {found}"))
    });
}

#[test]
fn here_documents_are_filled_in() {
    let rows = [
        ("E", "a $x b\n", "a a b\n"),
        ("'E'", "a $x $x^b\n", "a $x $x^b\n"),
        ("E", "$x.c $x^b $x^^b a^b\n", "a.c ab a^b a^b\n"),
        ("E", "$l^$l\n", "1 2 31 2 3\n"),
        ("E", "$none^x$none\n", "x\n"),
        ("E", "$* $1 $9\n", "one two three one \n"),
        ("E", "$ $^ $$x $#x $'x'\n", "$ $^ $a $#x $'x'\n"),
        ("E", "'$x' \\$x\n", "'a' \\a\n"),
        ("E", "", ""),
    ];
    check_rows(&rows, |(marker, body, expected)| {
        let text = format!("a <<{marker}\n{body}E\n");
        let Parsed::Complete(list, _) = parse(text.as_bytes(), false) else { panic!("{text}") };
        let Command::Simple(simple) = &list.items[0].command else { panic!("{text}") };
        let [Redirection::Here { document, .. }] = &simple.redirections[..] else {
            panic!("{text}");
        };
        let found = here_document(document, &Fake::new()).unwrap();
        (found != expected.as_bytes()).then(|| format!("{text:?}: {}", found.escape_ascii()))
    });
}

#[test]
fn lists_go_to_the_environment_and_back() {
    let rows: [(&[&str], Option<&[u8]>); 5] = [
        (&[], None),
        (&[""], Some(b"")),
        (&["a"], Some(b"a")),
        (&["a b", "", "c"], Some(b"a b\x01\x01c")),
        (&["", ""], Some(b"\x01")),
    ];
    for (values, entry) in rows {
        let encoded = encode(&bytes(values)).unwrap();
        assert_eq!(encoded.as_deref(), entry);
        assert_eq!(encoded.map(|entry| decode(&entry)).unwrap_or_default(), bytes(values));
    }
    assert_eq!(decode(b"a\x01b"), bytes(&["a", "b"]));
}

#[test]
fn text_is_printed_to_be_read() {
    let rows: &[(&str, &str)] = &[
        ("a;b&c", "a; b & c\n"),
        ("fn f{a;b&}", "fn f {\n\ta\n\tb &\n}\n"),
        ("if(a;b)c|d", "if(a; b) c | d\n"),
        (
            "switch($x){case a b;c;case *;{d}}",
            "switch($x) {\ncase a b\n\tc\ncase *\n\t{\n\t\td\n\t}\n}\n",
        ),
        ("fn f{a<<E|b;c}\nx\nE", "fn f {\n\ta << E | b\nx\nE\n\tc\n}\n"),
        ("a >[2=1] >[3=]|[2]b|[3=4]c", "a >[2=1] >[3=] |[2] b |[3=4] c\n"),
        ("cc -$flags $stem.c", "cc -^$flags $stem^.c\n"),
        ("a b\\ ", "a b\\ \n"),
    ];
    check_rows(rows, |(text, expected)| {
        let Parsed::Complete(list, _) = parse(text.as_bytes(), true) else {
            return Some(text.to_string());
        };
        let mut found = String::from_utf8(print(&list)).unwrap();
        if text.starts_with("fn f{a<<") {
            let Parsed::Complete(list, _) = parse(b"fn f{a<<E|b;c\nx\nE\n}\n", false) else {
                return Some(text.to_string());
            };
            found = String::from_utf8(print(&list)).unwrap();
        }
        (found != *expected).then(|| format!("{text:?}: {found:?}"))
    });
}

#[test]
fn values_are_printed_as_assignments() {
    let rows: &[(&str, &[&str], &str)] = &[
        ("x", &["a"], "x=a\n"),
        ("x", &[], "x=()\n"),
        ("x", &[""], "x=''\n"),
        ("x", &["a b", "*", "it's", "c"], "x=('a b' '*' 'it''s' c)\n"),
        ("if", &["if", "\\"], "'if'=(if \\)\n"),
        ("x", &["\\"], "x=\\ \n"),
    ];
    for (name, values, expected) in rows {
        let text = print_assignment(name.as_bytes(), &bytes(values));
        assert_eq!(String::from_utf8_lossy(&text), *expected);
        let Parsed::Complete(list, _) = parse(&text, false) else { panic!("{expected}") };
        let Command::Simple(simple) = &list.items[0].command else { panic!("{expected}") };
        assert_eq!(simple.assignments[0].name, name.as_bytes());
        let value = core::slice::from_ref(&simple.assignments[0].value);
        assert_eq!(arguments(value, &mut Fake::new()).unwrap(), bytes(values));
    }
}

#[test]
fn a_function_goes_to_the_environment() {
    let text = b"fn f {\n\tcat <<E\n$x }\nE\n\tif(~ $1 a*) echo 'b c'\n}\n";
    let Parsed::Complete(list, _) = parse(text, false) else { panic!() };
    let Command::Function { names, body } = &list.items[0].command else { panic!() };
    let entry = print_function(&names[0], body);
    assert_eq!(parse(&entry, true), Parsed::Complete(list.clone(), entry.len()));
}

/// A tree that the parser never makes is printed as one that means the same.
#[test]
fn other_trees_are_printed_with_braces() {
    let simple = |word: &str| {
        Command::Simple(Simple {
            words: vec![Word::Literal(Literal::unquoted(word).unwrap())],
            ..Simple::default()
        })
    };
    let not = |command| Command::Not(Box::new(command));
    let pipeline = |first, second| {
        Command::Pipeline(Pipeline {
            first: Box::new(first),
            rest: vec![(Pipe { output: 1, input: 0 }, second)],
        })
    };
    let and = |first, second| {
        Command::AndOr(AndOr { first: Box::new(first), rest: vec![(Connective::And, second)] })
    };
    let a_if = || Command::If { condition: List::default(), body: Box::new(simple("a")) };
    let rows = [
        (pipeline(not(simple("a")), simple("b")), "({not(a)} |1>0 b)"),
        (pipeline(simple("a"), and(simple("b"), simple("c"))), "(a |1>0 {(b And c)})"),
        (and(a_if(), simple("b")), "({if(: a)} And b)"),
        (and(not(a_if()), simple("b")), "({not(if(: a))} And b)"),
        (not(and(simple("a"), simple("b"))), "not({(a And b)})"),
        (simple("for"), "'for'"),
        (Command::Simple(Simple::default()), "{}"),
    ];
    for (command, expected) in rows {
        let list = List { items: vec![Item { command, is_background: false }] };
        assert_eq!(outcome(&parse(&print(&list), false)), expected);
    }
}

/// A xorshift generator.
struct Random {
    state: u64,
    /// Also make trees that the parser never makes.
    is_wild: bool,
}

/// What may be read as a part of a command that comes before it.
#[derive(Clone, Copy, PartialEq)]
enum Follow {
    Nothing,
    AndOr,
    Pipe,
}

impl Random {
    fn new(is_wild: bool) -> Random {
        Random { state: 0x9e37_79b9_7f4a_7c15, is_wild }
    }

    fn below(&mut self, limit: usize) -> usize {
        self.state ^= self.state << 13;
        self.state ^= self.state >> 7;
        self.state ^= self.state << 17;
        (self.state >> 16) as usize % limit
    }

    fn one_in(&mut self, count: usize) -> bool {
        self.below(count) == 0
    }

    fn pick<'a>(&mut self, items: &[&'a [u8]]) -> &'a [u8] {
        items[self.below(items.len())]
    }

    fn some<T>(&mut self, limit: usize, mut make: impl FnMut(&mut Self) -> T) -> Vec<T> {
        (0..self.below(limit)).map(|_| make(self)).collect()
    }

    fn list(&mut self, depth: usize) -> List {
        let count = if depth == 0 || self.one_in(4) { 0 } else { 1 + self.below(2) };
        let mut item = || Item {
            command: self.command(depth - 1, 0, Follow::Nothing),
            is_background: self.one_in(4),
        };
        List { items: (0..count).map(|_| item()).collect() }
    }

    /// A command that may be `&&` and `||` of others at `level` 0, and a pipeline up to 1.
    fn command(&mut self, depth: usize, level: usize, follow: Follow) -> Command {
        let (level, follow) = if self.is_wild { (0, Follow::Nothing) } else { (level, follow) };
        let less = depth.saturating_sub(1);
        let kind = if depth == 0 { 0 } else { self.below(20) };
        let joint = 1 + self.below(2);
        match kind {
            8 | 9 if level == 0 && follow == Follow::Nothing => {
                let first = Box::new(self.command(less, 1, Follow::AndOr));
                let mut rest = Vec::new();
                for index in 1..=joint {
                    let follow = if index < joint { Follow::AndOr } else { Follow::Nothing };
                    let connective = [Connective::And, Connective::Or][self.below(2)];
                    rest.push((connective, self.command(less, 1, follow)));
                }
                Command::AndOr(AndOr { first, rest })
            }
            10 | 11 if level < 2 => {
                let first = Box::new(self.command(less, 2, Follow::Pipe));
                let mut rest = Vec::new();
                for index in 1..=joint {
                    let follow = if index < joint { Follow::Pipe } else { follow };
                    let output = 1 + self.below(3) as u32;
                    let pipe = Pipe { output, input: self.below(3) as u32 };
                    rest.push((pipe, self.command(less, 2, follow)));
                }
                Command::Pipeline(Pipeline { first, rest })
            }
            12..20 => self.compound(depth, follow),
            6 | 7 => {
                let mut assignments = self.some(2, |random| random.assignment(less));
                let redirections = self.some(2, |random| random.redirection(less));
                if assignments.is_empty() && redirections.is_empty() {
                    assignments.push(self.assignment(less));
                }
                let command = Box::new(self.compound(depth, follow));
                Command::Scoped(Scoped { assignments, redirections, command })
            }
            _ => {
                let assignments = self.some(2, |random| random.assignment(less));
                let mut words = self.some(4, |random| random.word(less));
                if words.is_empty() && self.one_in(2)
                    || words.is_empty() && assignments.is_empty()
                    || matches!(&words[..], [Word::Literal(word), ..] if is_special(word))
                {
                    words.insert(0, Word::Literal(Literal::quoted(self.pick(BYTES))));
                }
                let redirections = self.some(3, |random| random.redirection(less));
                if redirections.is_empty()
                    && matches!(&words[..], [Word::Literal(word), ..] if word.bytes() == b"case")
                {
                    words[0] = Word::Literal(Literal::quoted("case"));
                }
                Command::Simple(Simple { assignments, words, redirections })
            }
        }
    }

    fn names(&mut self) -> Vec<Vec<u8>> {
        let mut names = self.some(2, |random| random.name());
        names.push(self.name());
        names
    }

    /// A command that is neither simple nor joined of others.
    fn compound(&mut self, depth: usize, follow: Follow) -> Command {
        let less = depth - 1;
        let kinds = match follow {
            Follow::Pipe => 5,
            Follow::AndOr => 7,
            Follow::Nothing => 11,
        };
        match self.below(kinds) {
            0 => Command::Block(self.list(less)),
            1 => Command::Match {
                subject: self.word(less),
                patterns: self.some(3, |random| random.word(less)),
            },
            2 => {
                let cases = self.some(3, |random| Case {
                    patterns: random.some(3, |random| random.word(less)),
                    body: random.list(less),
                });
                Command::Switch { subject: self.word(less), cases }
            }
            3 => Command::Function { names: self.names(), body: Rc::new(self.list(less)) },
            4 => Command::RemoveFunction { names: self.names() },
            5 => Command::Not(Box::new(self.command(less, 1, follow))),
            6 => Command::Subshell(Box::new(self.command(less, 1, follow))),
            kind => {
                let body = Box::new(self.command(less, 0, Follow::Nothing));
                match kind {
                    7 => Command::If { condition: self.list(less), body },
                    8 => Command::IfNot(body),
                    9 => Command::While { condition: self.list(less), body },
                    _ => {
                        let words = self.some(3, |random| random.word(less));
                        let words = if self.one_in(3) { None } else { Some(words) };
                        Command::For { name: self.name(), words, body }
                    }
                }
            }
        }
    }

    fn name(&mut self) -> Vec<u8> {
        let name = self.pick(BYTES);
        if name.is_empty() { b"n".to_vec() } else { name.to_vec() }
    }

    fn assignment(&mut self, depth: usize) -> Assignment {
        Assignment { name: self.name(), value: self.word(depth) }
    }

    fn redirection(&mut self, depth: usize) -> Redirection {
        let descriptor = self.below(4) as u32;
        match self.below(6) {
            0 => Redirection::Copy { descriptor, of: self.below(100) as u32 },
            1 => Redirection::Close { descriptor },
            2 | 3 => {
                let is_quoted = self.one_in(2);
                let marker = if is_quoted { b"E 'F" } else { &b"E\\"[..] }.to_vec();
                let lines = self.some(3, |random| random.pick(LINES).to_vec());
                let body = lines.concat();
                let document = HereDocument { marker, is_quoted, body };
                Redirection::Here { descriptor, document }
            }
            _ => {
                let mode = [Mode::Read, Mode::Write, Mode::Append, Mode::ReadWrite][self.below(4)];
                Redirection::File { mode, descriptor, file: self.word(depth) }
            }
        }
    }

    fn word(&mut self, depth: usize) -> Word {
        if depth == 0 || self.one_in(2) {
            return self.literal();
        }
        if self.one_in(4) {
            let mut parts = vec![self.part(depth - 1), self.part(depth - 1)];
            parts.extend(self.some(2, |random| random.part(depth - 1)));
            return Word::Concatenation(parts);
        }
        self.part(depth)
    }

    fn literal(&mut self) -> Word {
        let bytes = self.pick(BYTES);
        let literal = if self.one_in(3) { None } else { Literal::unquoted(bytes) };
        Word::Literal(literal.unwrap_or_else(|| Literal::quoted(bytes)))
    }

    /// A word that is no concatenation.
    fn part(&mut self, depth: usize) -> Word {
        if depth == 0 {
            return self.literal();
        }
        let less = depth - 1;
        if self.is_wild && self.one_in(8) {
            return Word::Concatenation(self.some(3, |random| random.part(less)));
        }
        match self.below(9) {
            0 | 1 => {
                let has_subscripts = self.one_in(2);
                let mut name = self.variable_name(less);
                if has_subscripts && !self.is_wild && print::takes_subscripts(&name) {
                    name = Word::List(vec![name]);
                }
                let subscripts = has_subscripts.then(|| self.some(3, |random| random.word(less)));
                Word::Variable { name: Box::new(name), subscripts }
            }
            2 => Word::Count(Box::new(self.variable_name(less))),
            3 => Word::Joined(Box::new(self.variable_name(less))),
            4 => Word::Backquote(self.list(less)),
            5 => Word::PipeName(End::Output, self.list(less)),
            6 => Word::PipeName(End::Input, self.list(less)),
            7 => Word::List(self.some(4, |random| random.word(less))),
            _ => self.literal(),
        }
    }

    fn variable_name(&mut self, depth: usize) -> Word {
        let name = self.part(depth);
        match &name {
            _ if self.is_wild => name,
            Word::PipeName(..) => Word::List(vec![name]),
            Word::Literal(word) if !scan::is_name(word.bytes()) => {
                Word::Literal(Literal::quoted(word.bytes()))
            }
            _ => name,
        }
    }
}

/// Whether an unquoted word means something of its own at the start of a command.
fn is_special(word: &Literal) -> bool {
    !word.is_quoted() && scan::is_keyword(word.bytes())
}

const BYTES: &[&[u8]] = &[
    b"",
    b"a",
    b"b1",
    b"*",
    b"[~a-c]?",
    b"for",
    b"in",
    b"not",
    b"~",
    b"!",
    b"case",
    b"\\",
    b"a\\",
    b"it's",
    b"a b",
    b"\n",
    b"\\\n",
    b"#",
    b"$x",
    b"=",
    b"\"",
    b"/a.c",
    b"\xff",
    "\u{e9}".as_bytes(),
    b"-",
    b"{",
    b"2",
    b"<<E",
];

const LINES: &[&[u8]] = &[b"\n", b"$x^y\n", b"}'\n", b" E\\\n", b"E 'F \n", b"\\\n", b"\xff\n"];

#[test]
fn generated_trees_print_and_read_back() {
    let mut random = Random::new(false);
    for round in 0..if cfg!(miri) { 60 } else { 100_000 } {
        let list = random.list(1 + round % 5);
        if let Err(wrong) = check_print(&list) {
            panic!("{wrong}");
        }
    }
}

#[test]
fn any_tree_prints_as_one_that_reads_back() {
    let mut random = Random::new(true);
    for round in 0..if cfg!(miri) { 40 } else { 20_000 } {
        let text = print(&random.list(1 + round % 5));
        match parse(&text, false) {
            Parsed::Complete(list, len) if len == text.len() => check_print(&list).unwrap(),
            parsed => panic!("{}: {}", text.escape_ascii(), outcome(&parsed)),
        }
    }
}

/// Every part of a line of commands but the whole needs more.
#[test]
fn a_part_of_a_line_is_no_error() {
    let mut random = Random::new(false);
    for round in 0..if cfg!(miri) { 20 } else { 5_000 } {
        let text = print(&random.list(1 + round % 4));
        let len = random.below(text.len());
        let parsed = parse(&text[..len], false);
        let part = text[..len].escape_ascii();
        assert_eq!(parsed, Parsed::NeedMore, "{part}: {}", outcome(&parsed));
    }
}

/// Lines of commands come to the same however the input is cut up.
#[test]
fn input_may_come_in_pieces() {
    let mut random = Random::new(false);
    for round in 0..if cfg!(miri) { 5 } else { 2_000 } {
        let lists: Vec<List> = (0..3).map(|_| random.list(1 + round % 4)).collect();
        let text: Vec<u8> = lists.iter().flat_map(print).collect();
        for size in [1, 7, text.len()] {
            let mut input = Vec::new();
            let mut seen = Vec::new();
            for piece in text.chunks(size) {
                input.extend_from_slice(piece);
                loop {
                    match parse(&input, false) {
                        Parsed::Complete(list, len) => {
                            input.drain(..len);
                            seen.push(list);
                        }
                        Parsed::NeedMore => break,
                        Parsed::Error(error) => panic!("{}: {error}", text.escape_ascii()),
                    }
                }
            }
            assert!(input.is_empty(), "{}", text.escape_ascii());
            assert_eq!(seen, lists, "{}", text.escape_ascii());
        }
    }
}

#[test]
fn any_bytes_are_safe() {
    const LIKELY: &[&[u8]] = &[
        b" ", b"\n", b"a", b"x", b"'", b"$", b"#", b"\"", b"^", b"(", b")", b"{", b"}", b"`{",
        b"<", b">", b"[", b"]", b"=", b"1", b"|", b"&", b";", b"\\", b"\\\n", b"<<E", b"\nE\n",
        b"if(", b"if not ", b"for(", b" in ", b"while(", b"switch(", b"case ", b"fn ", b"~ ",
        b"! ", b"@ ", b"*", b"\xff", b"\0",
    ];
    let mut random = Random::new(false);
    let mut right = 0;
    for round in 0..if cfg!(miri) { 200 } else { 200_000 } {
        let mut text = Vec::new();
        for _ in 0..random.below(24) {
            match round % 2 {
                0 => text.push(random.below(256) as u8),
                _ => text.extend_from_slice(random.pick(LIKELY)),
            }
        }
        let shown = || text.escape_ascii();
        let part = parse(&text, false);
        let whole = parse(&text, true);
        assert_ne!(whole, Parsed::NeedMore, "{}", shown());
        if part != Parsed::NeedMore {
            assert_eq!(part, whole, "{}", shown());
        }
        if let Parsed::Error(error) = &whole {
            let lines = text.split(|&byte| byte == b'\n').count();
            assert!(error.line().is_some_and(|line| line <= lines), "{}: {error}", shown());
        }
        if let Parsed::Complete(list, len) = whole {
            assert!(len <= text.len(), "{}", shown());
            assert!(len > 0 || text.is_empty(), "{}", shown());
            check_print(&list).unwrap();
            right += 1;
        }
    }
    assert!(cfg!(miri) || right > 10_000, "{right}");
}
