use super::*;

/// Words, variables and lists.
#[test]
fn words_come_to_what_the_manual_says() {
    check(&[
        ("x=(a b c); echo $#x", "3\n", "", ""),
        ("echo $#nothing", "0\n", "", ""),
        ("x=(); echo $#x", "0\n", "", ""),
        ("x=''; echo $#x", "1\n", "", ""),
        ("x=(a b c); args $\"x", "<a b c>\n", "", ""),
        ("args $\"nothing", "<>\n", "", ""),
        ("x=(a b c d); echo $x(2 3)", "b c\n", "", ""),
        ("x=(a b c d); echo $x(2-3)", "b c\n", "", ""),
        ("x=(a b c d); echo $x(2-)", "b c d\n", "", ""),
        ("x=(a b c d); echo $x(4 1 1)", "d a a\n", "", ""),
        ("x=(a b); args $x(5)", "\n", "", ""),
        ("x=(a b); args $x(2-9)", "<b>\n", "", ""),
        ("x=(a b c); n=(1 3); echo $x($n)", "a c\n", "", ""),
        ("x=(a b c); echo $x($#x)", "c\n", "", ""),
        ("x=(a b c); echo $x(1)$x(2)", "ab\n", "", ""),
        ("x=(a b); echo $x (1)", "a b 1\n", "", ""),
        ("echo ((a) (b (c d)) e)", "a b c d e\n", "", ""),
        ("args ()", "\n", "", ""),
        ("args '' ()", "<>\n", "", ""),
        ("echo (a b)^(c d)", "ac bd\n", "", ""),
        ("echo (a b)^c", "ac bc\n", "", ""),
        ("echo a^(b c)", "ab ac\n", "", ""),
        ("x=(a b); echo -$x", "-a -b\n", "", ""),
        ("x=(a b); echo $x.c", "a.c b.c\n", "", ""),
        ("x=(a b); y=(1 2); echo $x$y", "a1 b2\n", "", ""),
        (
            "echo (a b)^(c d e); echo $status",
            "",
            "rc: mismatched list lengths in concatenation\n",
            "mismatched list lengths in concatenation",
        ),
        (
            "echo a^()",
            "",
            "rc: mismatched list lengths in concatenation\n",
            "mismatched list lengths in concatenation",
        ),
        ("args ()^()", "\n", "", ""),
        ("echo $*", "one two\n", "", ""),
        ("echo $1 $2 $3 $#*", "one two 2\n", "", ""),
        ("args $1^$2", "<onetwo>\n", "", ""),
        ("echo $*(2)", "two\n", "", ""),
        ("x=y; y=z; echo $$x", "z\n", "", ""),
        (
            "x=(a b); a=1; echo $$x",
            "",
            "rc: variable name not singleton\n",
            "variable name not singleton",
        ),
        ("args 'it''s'", "<it's>\n", "", ""),
        ("args 'a b'c", "<a bc>\n", "", ""),
        ("args '$x' '#' ';'", "<$x><#><;>\n", "", ""),
        ("args 'a\nb'", "<a\nb>\n", "", ""),
        ("args \\a", "<\\a>\n", "", ""),
        ("echo a \\\nb", "a b\n", "", ""),
        ("args a\\\nb", "<a><b>\n", "", ""),
        ("echo a # b ; echo c\necho d", "a\nd\n", "", ""),
        ("echo a#b", "a\n", "", ""),
        ("echo a;echo b;;echo c", "a\nb\nc\n", "", ""),
        ("x=a y=b; echo $x $y", "a b\n", "", ""),
        ("x=(a b) echo hi; echo $#x", "hi\n0\n", "", ""),
        ("x=1; x=2 eval 'echo $x'; echo $x", "2\n1\n", "", ""),
        ("x=1; x=$x^2; echo $x", "12\n", "", ""),
        ("x=1; x=2 {x=3; echo $x}; echo $x", "3\n1\n", "", ""),
        ("x=1 y=$x args $y", "<1>\n", "", ""),
        ("'a b'=c; echo $'a b'", "c\n", "", ""),
        ("x=*.c; echo $x", "a.c b.c\n", "", ""),
        ("x='*.c'; echo $x", "*.c\n", "", ""),
        ("x=/tmp echo $x^/*.c", "/tmp/a.c /tmp/b.c\n", "", ""),
        ("x=/tmp; echo $x^/*.c", "/tmp/a.c /tmp/b.c\n", "", ""),
        ("echo $status; false; echo $status; echo $status", "\nfalse\n\n", "", ""),
        ("echo $pid", "1\n", "", ""),
        ("p=$pid; @ {~ $pid $p}; ~ $p $pid", "", "", ""),
        ("*=(x y z); echo $2 $#*", "y 3\n", "", ""),
        ("echo $path", ". /bin\n", "", ""),
        ("args $ifs", "< \t\n>\n", "", ""),
        ("args $prompt", "<% >< >\n", "", ""),
    ]);
}

/// Patterns, against names and with `~` and `switch`.
#[test]
fn patterns_match_as_the_manual_says() {
    check(&[
        ("echo *.c", "a.c b.c\n", "", ""),
        ("echo ?.c", "a.c b.c\n", "", ""),
        ("echo [ab].c", "a.c b.c\n", "", ""),
        ("echo [~a].c", "b.c\n", "", ""),
        ("echo [b-z].c", "b.c\n", "", ""),
        ("echo *.none", "*.none\n", "", ""),
        ("echo '*'.c", "*.c\n", "", ""),
        ("echo */in", "d/in\n", "", ""),
        ("echo /tmp/*/in", "/tmp/d/in\n", "", ""),
        ("echo /b*/tr*", "/bin/true\n", "", ""),
        ("echo *in", "*in\n", "", ""),
        ("echo ./*.c", "./a.c ./b.c\n", "", ""),
        ("echo (a b)^.*", "a.c b.c\n", "", ""),
        ("for(i in *.c) echo $i", "a.c\nb.c\n", "", ""),
        ("~ a.c *.c", "", "", ""),
        ("~ a *.c", "", "", "no match"),
        ("~ (a b c) b", "", "", ""),
        ("~ () ()", "", "", "no match"),
        ("~ () a", "", "", "no match"),
        ("~ '' ''", "", "", ""),
        ("~ a/b *", "", "", ""),
        ("~ .x *", "", "", ""),
        ("~ x y x", "", "", ""),
        ("~ '*' '*'", "", "", ""),
        ("~ a '*'", "", "", "no match"),
        ("x='*'; ~ a $x", "", "", "no match"),
        ("~ $#* 2", "", "", ""),
        ("~ $#* [0-1]", "", "", "no match"),
        ("switch(a.c){case b; echo b; case *.c; echo c; case *; echo star}", "c\n", "", ""),
        ("switch(x){case a b x; echo yes; echo more; case *; echo no}", "yes\nmore\n", "", ""),
        ("switch(x){case a; echo a; case b; echo b}; echo end", "end\n", "", ""),
        ("switch(a/b){case *; echo star}", "star\n", "", ""),
        ("switch($none){case ''; echo null; case *; echo star}; echo end", "end\n", "", ""),
        ("switch(x){\ncase a\necho a\ncase x\necho x\n}", "x\n", "", ""),
        ("switch(x){case x; if(true){echo in}; case y; echo y}", "in\n", "", ""),
        ("x=(p q); switch(q){case $x; echo hit}", "hit\n", "", ""),
        ("switch(a){case '*'; echo quoted; case a; echo a}", "a\n", "", ""),
    ]);
}

/// Conditions, loops, functions and groups.
#[test]
fn control_flows_as_the_manual_says() {
    check(&[
        ("if(true) echo a", "a\n", "", ""),
        ("if(false) echo a", "", "", ""),
        ("if(false) echo a\nif not echo b", "b\n", "", ""),
        ("if(true) echo a\nif not echo b", "a\n", "", ""),
        ("if(true) false\nif not echo b", "", "", "false"),
        ("if(false) echo a; if not {echo b; echo c}", "b\nc\n", "", ""),
        ("if(false) {if(true) echo x}\nif not echo b", "b\n", "", ""),
        ("if(true) {if(false) echo x}\nif not echo b", "", "", ""),
        ("if(false) {echo x}\nif not if(true) echo c", "c\n", "", ""),
        ("if(false) a\nif not if(false) b\nif not echo c", "c\n", "", ""),
        ("if(false; true) echo last", "last\n", "", ""),
        ("if(true; false) echo last", "", "", ""),
        ("if() echo empty", "empty\n", "", ""),
        ("if(! false) echo a", "a\n", "", ""),
        ("if(~ a a && ~ b b) echo both", "both\n", "", ""),
        ("for(i in a b c) echo $i", "a\nb\nc\n", "", ""),
        ("for(i) echo $i", "one\ntwo\n", "", ""),
        ("for(i in ()) echo $i; echo end", "end\n", "", ""),
        ("for(i in a b) {x=$i}; echo $x $i", "b b\n", "", ""),
        ("for(i in 1 2) for(j in a b) echo $i$j", "1a\n1b\n2a\n2b\n", "", ""),
        ("x=(a b c); while(! ~ $#x 0) {echo $x; x=$x(2-)}", "a b c\nb c\nc\n", "", ""),
        ("while(false) echo no; echo end", "end\n", "", ""),
        ("for(i in a) false; echo $status", "false\n", "", ""),
        ("true && echo a", "a\n", "", ""),
        ("false && echo a", "", "", "false"),
        ("false || echo a", "a\n", "", ""),
        ("true || echo a", "", "", ""),
        ("false && echo a || echo b", "b\n", "", ""),
        ("true || echo a && echo b", "b\n", "", ""),
        ("true &&\necho a", "a\n", "", ""),
        ("! true", "", "", "false"),
        ("! false", "", "", ""),
        ("! false && echo a", "a\n", "", ""),
        ("! true | false", "", "", ""),
        ("{echo a; echo b}", "a\nb\n", "", ""),
        ("{false}; echo $status", "false\n", "", ""),
        ("{x=1}; echo $x", "1\n", "", ""),
        ("x=1; @ {x=2; echo $x}; echo $x", "2\n1\n", "", ""),
        ("@ {cd /; pwd}; pwd", "/\n/tmp\n", "", ""),
        ("@ {exit a}; echo $status", "a\n", "", ""),
        ("@ false", "", "", "false"),
        ("fn f {echo $1 $#*}; f a b; echo $*", "a 2\none two\n", "", ""),
        ("fn f {echo $1}; f; f x", "\nx\n", "", ""),
        ("fn f {shift; echo $*}; f a b c; echo $*", "b c\none two\n", "", ""),
        ("fn f {echo f}; fn f; f", "", "rc: f: file does not exist\n", "file does not exist"),
        ("fn true {false}; true", "", "", "false"),
        ("fn f {y=1}; f; echo $y", "1\n", "", ""),
        ("fn f {if(! ~ $#* 0) {echo $#*; shift; f $*}}; f a b c", "3\n2\n1\n", "", ""),
        ("fn f {false}; f || echo failed", "failed\n", "", ""),
        ("fn f {cat}; echo a | f", "a\n", "", ""),
        ("fn sigexit {echo bye}; echo a", "a\nbye\n", "", ""),
        ("fn sigexit {echo bye}; fn sigexit; echo a", "a\n", "", ""),
        ("fn f {fn sigexit {echo bye}}; f; exit z", "bye\n", "", "z"),
        ("if(true)\necho a", "a\n", "", ""),
        ("for(i in a\nb) echo $i", "a\nb\n", "", ""),
    ]);
}

/// Redirections, pipelines and here documents.
#[test]
fn files_and_pipes_are_as_the_manual_says() {
    check(&[
        ("echo a >x; cat x", "a\n", "", ""),
        ("echo a >x; echo b >x; cat x", "b\n", "", ""),
        ("echo a >x; echo b >>x; cat x", "a\nb\n", "", ""),
        ("echo a >>new; cat new", "a\n", "", ""),
        ("cat <two", "one\ntwo\n", "", ""),
        ("cat < two", "one\ntwo\n", "", ""),
        (">x echo a; cat x", "a\n", "", ""),
        ("echo >x a b; cat x", "a b\n", "", ""),
        ("warn e >[2]x; cat x", "e\n", "", ""),
        ("warn e >[2=1]", "e\n", "", ""),
        ("{echo o; warn e} >x >[2=1]; cat x", "o\ne\n", "", ""),
        ("{echo o; warn e} >[2=1] >x; echo -; cat x", "e\n-\no\n", "", ""),
        ("fds >[2=]", "0 1\n", "", ""),
        ("fds <[0=]", "1 2\n", "", ""),
        ("fds >[5]x", "0 1 2 5\n", "", ""),
        ("fds <[3]two; fds", "0 1 2 3\n0 1 2\n", "", ""),
        ("cat <[3]two <[0=3]", "one\ntwo\n", "", ""),
        ("{echo a; echo b} >x; cat x", "a\nb\n", "", ""),
        ("fn f {echo a; echo b}; f >x; echo -; cat x", "-\na\nb\n", "", ""),
        ("eval echo a >x; echo -; cat x", "-\na\n", "", ""),
        ("whatis nothing >[2]x; ~ `{cat x} *not*; echo end", "end\n", "", ""),
        ("for(i in a b) echo $i >x; cat x", "b\n", "", ""),
        ("for(i in a b) {echo $i} >>x; cat x", "a\nb\n", "", ""),
        ("if(true) {echo a} >x; echo -; cat x", "-\na\n", "", ""),
        ("x=n; echo a >$x; cat n", "a\n", "", ""),
        ("echo a >x^y; cat xy", "a\n", "", ""),
        ("cat <none; echo $status", "", "rc: none: file does not exist\n", "file does not exist"),
        (
            "echo a >x <none; echo $status; cat x",
            "",
            "rc: none: file does not exist\n",
            "file does not exist",
        ),
        (
            "x=(a b); echo a >$x",
            "",
            "rc: redirection needs one file name\n",
            "redirection needs one file name",
        ),
        (">x; echo end; cat x >[1=2]", "end\n", "", ""),
        ("echo a | cat", "a\n", "", ""),
        ("echo a | cat | cat", "a\n", "", ""),
        ("echo a |\ncat", "a\n", "", ""),
        ("warn e |[2] cat", "e\n", "", ""),
        ("{warn e; echo o} |[2] cat >x; cat x", "o\ne\n", "", ""),
        ("echo a |[0=1] cat", "a\n", "", ""),
        ("false | true", "", "", "false|"),
        ("true | true", "", "", ""),
        ("true | false; echo $status", "|false\n", "", ""),
        ("exit a | exit b | exit c; echo $status", "a|b|c\n", "", ""),
        ("true | true && echo yes", "yes\n", "", ""),
        ("false | true || echo no", "no\n", "", ""),
        ("echo a | x=1; echo $#x", "0\n", "", ""),
        ("echo a | {cat; echo b}", "a\nb\n", "", ""),
        ("{echo a; echo b} | cat", "a\nb\n", "", ""),
        ("cat <<E\na\nb\nE\necho c", "a\nb\nc\n", "", ""),
        ("x=v; cat <<E\n$x '$x' $x^y\nE\n", "v 'v' vy\n", "", ""),
        ("x=v; cat <<'E'\n$x $x^y\nE\n", "$x $x^y\n", "", ""),
        ("x=(a b); cat <<E\n$x\nE\n", "a b\n", "", ""),
        ("cat <<E\n$1.$none.\nE\n", "one..\n", "", ""),
        ("cat <<E | cat\na\nE\necho b", "a\nb\n", "", ""),
        ("cat <<E\nE\necho b", "b\n", "", ""),
        ("cat <<A; cat <<B\na\nA\nb\nB\n", "a\nb\n", "", ""),
        ("{cat} <<E\na\nE\n", "a\n", "", ""),
        ("cat <<E\n E\nEE\nE\n", " E\nEE\n", "", ""),
    ]);
}

/// Commands as arguments, and in the background.
#[test]
fn commands_in_commands_are_as_the_manual_says() {
    check(&[
        ("args `{echo a b; echo c}", "<a><b><c>\n", "", ""),
        ("args `{cat /dev/null}", "\n", "", ""),
        ("ifs=:; args `{echo a:b}", "<a><b\n>\n", "", ""),
        ("ifs=''; args `{echo a b}", "<a b\n>\n", "", ""),
        ("{ifs=:; args `{echo -a:b}}", "<-a><b\n>\n", "", ""),
        ("x=`{echo a b}; echo $#x", "2\n", "", ""),
        ("x=`{false}; echo $status", "false\n", "", ""),
        ("echo x`{echo a b}y", "xay xby\n", "", ""),
        ("echo `{echo `{echo a}}", "a\n", "", ""),
        ("x=1; y=`{x=2; echo $x}; echo $x $y", "1 2\n", "", ""),
        ("echo `{echo '*.c'}", "*.c\n", "", ""),
        ("cat <{echo a}", "a\n", "", ""),
        ("cat <{echo a} <{echo b}", "a\nb\n", "", ""),
        ("args <{true}", "</fd/63>\n", "", ""),
        ("echo a | copy >{cat}", "a\n", "", ""),
        ("true &; ~ $#apid 1 && echo yes", "yes\n", "", ""),
        ("exit a &; wait $apid; echo $status", "a\n", "", ""),
        ("exit a & wait $apid; echo $status", "a\n", "", ""),
        ("true & wait; echo $status", "\n", "", ""),
        ("wait; echo $status", "\n", "", ""),
        ("false; true &; echo $status", "false\n", "", ""),
        ("echo a & wait", "a\n", "", ""),
        ("cat & wait", "", "", ""),
        ("{x=1} & wait; echo $#x", "0\n", "", ""),
        (
            "exit a & x=$apid; exit b & wait $x; echo $status; wait $apid; echo $status",
            "a\nb\n",
            "",
            "",
        ),
    ]);
}

/// The commands that the shell runs itself.
#[test]
fn builtins_are_as_the_manual_says() {
    check(&[
        ("cd /; pwd", "/\n", "", ""),
        ("home=/lib; cd; pwd", "/lib\n", "", ""),
        ("cd", "", "rc: cd: no $home\n", "no $home"),
        (
            "cd none; echo $status; pwd",
            "none: file does not exist\n/tmp\n",
            "rc: cd: none: file does not exist\n",
            "",
        ),
        ("cdpath=(. /); cd lib; pwd", "/lib\n/lib\n", "", ""),
        ("cdpath=/; cd ./d; pwd", "/tmp/d\n", "", ""),
        ("cd a b", "", "rc: cd: too many arguments\n", "too many arguments"),
        ("eval 'x=1; echo $x'", "1\n", "", ""),
        ("eval echo '$x'^y", "\n", "", ""),
        ("x='$y'; y=v; eval echo $x", "v\n", "", ""),
        ("eval", "", "", ""),
        ("eval 'false'; echo $status", "false\n", "", ""),
        (
            "eval 'echo ('; echo end",
            "",
            "rc: line 1: unexpected end of input\n",
            "line 1: unexpected end of input",
        ),
        ("exec echo a; echo no", "a\n", "", ""),
        ("exec exit a; echo no", "", "", "a"),
        ("exec none; echo $status", "file does not exist\n", "rc: none: file does not exist\n", ""),
        ("exec >x; echo a; exec >[1=2]; cat x >[1=2]", "", "a\n", ""),
        ("exit", "", "", ""),
        ("false; exit", "", "", "false"),
        ("exit why; echo no", "", "", "why"),
        ("{exit why}; echo no", "", "", "why"),
        ("eval 'exit why'; echo no", "", "", "why"),
        ("exit ''", "", "", ""),
        ("shift; echo $*", "two\n", "", ""),
        ("shift 2; echo $#*", "0\n", "", ""),
        ("shift 5; echo $#*", "0\n", "", ""),
        ("shift 0; echo $#*", "2\n", "", ""),
        ("*=(a b c d); shift 3; echo $*", "d\n", "", ""),
        (". script a b; echo $x; g; echo $*", "script a b\nscript\ng\none two\n", "", ""),
        (". script; echo $status", "script\nfalse\n", "", ""),
        (". ./script a", "script a\n", "", "false"),
        (". /tmp/none", "", "rc: .: /tmp/none: file does not exist\n", "file does not exist"),
        (". wrong; echo end", "before\n", "rc: line 2: unexpected )\n", "line 2: unexpected )"),
        ("flag x; echo $status", "flag not set\n", "", ""),
        ("flag e +; flag e && echo set", "set\n", "", ""),
        ("flag e +; false; echo no", "", "", "false"),
        ("flag e +; flag e -; false; echo yes", "yes\n", "", ""),
        ("rfork s; echo $status", "\n", "", ""),
        ("rfork n; echo $status", "bad flags\n", "rc: rfork: bad flags\n", ""),
        ("rfork q", "", "rc: rfork: bad flags\n", "bad flags"),
        ("whatis cd", "builtin cd\n", "", ""),
        ("whatis echo", "/bin/echo\n", "", ""),
        ("x=1; whatis x", "x=1\n", "", ""),
        ("x=(a 'b c'); whatis x", "x=(a 'b c')\n", "", ""),
        ("x=''; whatis x", "x=''\n", "", ""),
        ("x=(); whatis x", "x=()\n", "", ""),
        ("fn f {echo a}; eval `{whatis f}; f", "a\n", "", ""),
        ("fn f {echo a; echo b}; ifs=''; x=`{whatis f}; fn f; eval $x; f", "a\nb\n", "", ""),
        (
            "whatis none; echo $status",
            "file does not exist\n",
            "rc: whatis: none: file does not exist\n",
            "",
        ),
        ("fn echo {args $*}; echo a; builtin echo b", "<a>\nb\n", "", ""),
        ("fn cd {echo mine}; builtin cd /; pwd; cd", "/\nmine\n", "", ""),
        ("none; echo $status", "file does not exist\n", "rc: none: file does not exist\n", ""),
        ("/bin/echo a", "a\n", "", ""),
        ("d/in", "", "rc: d/in: exec header invalid\n", "exec header invalid"),
        (
            "path=/other; tool; echo $status",
            "",
            "rc: echo: file does not exist\n",
            "file does not exist",
        ),
        ("path=(/bin /other); tool && echo ok", "ok\n", "", ""),
        ("x=echo; $x a", "a\n", "", ""),
        ("x=(echo a b); $x", "a b\n", "", ""),
        ("''", "", "rc: file does not exist\n", "file does not exist"),
        ("()", "", "", ""),
        ("echo a; echo )", "", "rc: line 1: unexpected )\n", "line 1: unexpected )"),
        ("x=(a b); env", "x=a\\x01b\n", "", ""),
        ("x=1; x=(); env", "", "", ""),
        ("x=1 env; env", "x=1\n", "", ""),
        ("fn f {echo a}; env", "fn#f=fn f {\\n\\techo a\\n}\\n\n", "", ""),
    ]);
}

/// What the flags do.
#[test]
fn flags_are_as_the_manual_says() {
    check_flags(
        &["-e"],
        &[
            ("false; echo no", "", "", "false"),
            ("if(false) echo a; echo b", "b\n", "", ""),
            ("while(false) echo a; echo b", "b\n", "", ""),
            ("false && echo a; echo b", "b\n", "", ""),
            ("false || echo a; echo b", "a\nb\n", "", ""),
            ("true && false; echo no", "", "", "false"),
            ("! true; echo b", "b\n", "", ""),
            ("! false; echo b", "b\n", "", ""),
            ("fn f {false; echo in}; f; echo no", "", "", "false"),
            ("if(true) {false; echo no}; echo no", "", "", "false"),
            ("fn f {false; echo in}; if(f) echo t", "in\nt\n", "", ""),
            ("@ {false; echo no}; echo no", "", "", "false"),
            ("false | true; echo no", "", "", "false|"),
            ("none; echo no", "", "rc: none: file does not exist\n", "file does not exist"),
            ("fn sigexit {echo bye}; false; echo no", "bye\n", "", "false"),
            ("~ a b; echo no", "", "", "no match"),
        ],
    );
    check_flags(
        &["-x"],
        &[
            ("echo a", "a\n", "echo a\n", ""),
            ("x=v; echo $x", "v\n", "x=v\necho v\n", ""),
            ("echo 'a b'", "a b\n", "echo 'a b'\n", ""),
            ("if(true) echo a", "a\n", "true\necho a\n", ""),
        ],
    );
    check_flags(&["-s"], &[("false; true", "", "false\n", ""), ("echo a", "a\n", "", "")]);
    check_flags(&["-v"], &[("echo a", "a\n", "echo a", "")]);
    check_flags(&["-l"], &[("echo a", "a\n", "", "")]);
    check_flags(&["-ex"], &[("false; echo a", "", "false\n", "false")]);
}

/// Descriptors that commands inside one another share.
#[test]
fn descriptors_reach_the_commands_that_need_them() {
    check(&[
        ("fn f {x=`{cat $1}; echo $x}; f <{echo a}", "a\n", "", ""),
        ("fn f {cat <{cat $1}}; f <{echo a}", "a\n", "", ""),
        ("fn f {cat $1 | cat}; f <{echo a}", "a\n", "", ""),
        ("fn f {@ {cat $1}}; f <{echo a}", "a\n", "", ""),
        ("fn f {copy $1}; echo a | f >{cat}", "a\n", "", ""),
        ("rc -c 'echo b | cat; cat $1' <{echo a}", "b\na\n", "", ""),
        ("rc -c '{echo b} >/dev/null; cat $*' <{echo a} <{echo c}", "a\nc\n", "", ""),
        ("rc -c 'cat <{echo b} $1' <{echo a}", "b\na\n", "", ""),
        ("echo a >[40=1]", "", "rc: 1: descriptor too large\n", "descriptor too large"),
        ("echo a >[40]x", "", "rc: x: descriptor too large\n", "descriptor too large"),
        ("echo a >[1=40]", "", "rc: 40: descriptor too large\n", "descriptor too large"),
        ("cat <[33]two", "", "rc: two: descriptor too large\n", "descriptor too large"),
        ("echo a |[40] cat; echo b", "", "rc: descriptor too large\n", "descriptor too large"),
        ("echo a >x >[2=9]; echo b", "", "rc: 9: bad file descriptor\n", "bad file descriptor"),
        (
            "fn f {if(! ~ $#* 40) f $* a >[1=1]; echo $#*}; f; echo no",
            "",
            "rc: 1: too many open files\n",
            "too many open files",
        ),
        (
            "x=(a a a a a a a a); x=($x $x $x $x $x $x $x $x $x); for(i in $x) ~ <{true} x; echo $#x",
            "72\n",
            "",
            "",
        ),
        (
            "x=(a a a a a a a a); x=($x $x $x $x $x $x $x $x $x); for(i in $x) {~ a a <<E\nx\nE\n}; echo $#x",
            "72\n",
            "",
            "",
        ),
        (
            "x=(a a a a a a a a); x=($x $x $x $x $x $x $x $x $x); for(i in $x) {exit b &}; wait $apid; echo $status",
            "b\n",
            "",
            "",
        ),
    ]);
}

/// An interrupt gives up the line, whatever the flags make of a command that failed.
#[test]
fn an_interrupt_is_not_a_failure() {
    let lines = ["x=`{note interrupt}\n", "{note interrupt; false}\n", "echo $x a\n"];
    let mut fake = Fake::new(&lines);
    let found = outcome(&mut fake, &["-ie"]);
    assert_eq!((&*found.0, &*found.2), ("a\n", ""));
    let mut fake = Fake::new(&[]);
    let found = outcome(&mut fake, &["-ec", "x=`{note interrupt}; echo no"]);
    assert_eq!((&*found.0, &*found.2), ("", "interrupt"));
}

/// Less usual combinations.
#[test]
fn constructs_combine() {
    check(&[
        (". <{echo echo a}", "a\n", "", ""),
        (". <{echo 'echo b | cat; echo $1'} x", "b\nx\n", "", ""),
        ("exec <two; line; cat", "one\ntwo\n", "", ""),
        ("rc -c cat <two", "one\ntwo\n", "", ""),
        ("rc -c 'exit bad' | cat; echo $status", "bad|\n", "", ""),
        ("a=(1 2 3) for(i in $a) echo $i; echo $#a", "1\n2\n3\n0\n", "", ""),
        ("a=1 if(~ $a 1) echo yes", "yes\n", "", ""),
        ("! ! true", "", "", ""),
        ("! ! false", "", "", "false"),
        ("{echo a; echo b} | {cat} >x; echo -; cat x", "-\na\nb\n", "", ""),
        ("while(true) exit 3", "", "", "3"),
        ("while(true) {echo a; exit}", "a\n", "", ""),
        ("for(i in 1 2 3) {if(~ $i 2) exit $i; echo $i}", "1\n", "", "2"),
        (
            "if(false) echo a; echo b; if not echo c",
            "b\n",
            "rc: if not does not follow if\n",
            "if not does not follow if",
        ),
        ("if(false) echo a\n\n# text\nif not echo c", "c\n", "", ""),
        ("echo a&&echo b", "a\nb\n", "", ""),
        ("echo hi>x;cat<x", "hi\n", "", ""),
        ("args $\"*", "<one two>\n", "", ""),
        ("x='*'; echo $$x", "one two\n", "", ""),
        ("x=2; echo $$x", "two\n", "", ""),
        ("fn f {fn sigexit; echo a}; fn sigexit {echo no}; f", "a\n", "", ""),
        ("fn f {return}; f", "", "rc: return: file does not exist\n", "file does not exist"),
        ("*=(a b) echo $*; echo $*", "a b\none two\n", "", ""),
        ("cat <<E >x\na\nE\ncat x", "a\n", "", ""),
        ("cat <<E; echo $status\n$status\nE\n", "\n\n", "", ""),
        ("{cat <<E; echo b} | cat\na\nE\n", "a\nb\n", "", ""),
        ("fn f {cat <<E | cat\n$*\nE\n}\nf a b\nf c", "a b\nc\n", "", ""),
        ("x=`{cat <<E\na b\nE\n}; echo $#x", "2\n", "", ""),
        (
            "echo $x^a",
            "",
            "rc: mismatched list lengths in concatenation\n",
            "mismatched list lengths in concatenation",
        ),
        ("echo a >x; {cat; echo b >>x} <x; cat x", "a\na\nb\n", "", ""),
        ("{warn a; warn b >[2]/dev/null} >[2]x; cat x", "a\n", "", ""),
        ("{fds >[3=1]; fds} >[4=2]", "0 1 2 3 4\n0 1 2 4\n", "", ""),
        ("echo a >[1=]; echo b", "b\n", "", ""),
        ("wait abc; echo $status", "no such child\n", "rc: wait: no such child\n", ""),
        ("wait 1; echo $status", "no such child\n", "rc: wait: no such child\n", ""),
        ("shift x; echo $*", "one two\n", "rc: shift: bad number\n", ""),
        ("x=(a b c); x=($x(1) z $x(3)); echo $x", "a z c\n", "", ""),
        ("cd d; echo *; cd ..; echo d/*", "in\nd/in\n", "", ""),
        ("path=(); echo a", "", "rc: echo: file does not exist\n", "file does not exist"),
        ("fn f {x=1 g}; fn g {echo $x; x=2}; f; echo $#x", "1\n0\n", "", ""),
        ("true && {false; true} && echo a", "a\n", "", ""),
        ("switch(a){case b\ncase a\necho a}", "a\n", "", ""),
        ("echo a; @ {echo b | cat} | cat; echo c", "a\nb\nc\n", "", ""),
        ("exit a | cat; echo $status; ~ $status *a*", "a|\n", "", "no match"),
        ("x=`{echo a >[1=2]}; echo $#x", "0\n", "a\n", ""),
        ("status=bad; echo $status; true", "bad\n", "", ""),
        ("status=bad; if(true) echo $status", "\n", "", ""),
    ]);
}

/// What the shell itself can't do ends a script, but a command that fails doesn't.
#[test]
fn an_error_of_the_shell_ends_a_script() {
    const UNEQUAL: &str = "mismatched list lengths in concatenation";
    const UNEQUAL_LINE: &str = "rc: mismatched list lengths in concatenation\n";
    const NO_FILE: &str = "file does not exist";
    check(&[
        ("echo a; echo b^(); echo no", "a\n", UNEQUAL_LINE, UNEQUAL),
        ("x=(a b)^(c d e); echo no", "", UNEQUAL_LINE, UNEQUAL),
        ("x=()^a echo no; echo no", "", UNEQUAL_LINE, UNEQUAL),
        ("for(i in a^()) echo no; echo no", "", UNEQUAL_LINE, UNEQUAL),
        ("switch(a^()){case *; echo no}; echo no", "", UNEQUAL_LINE, UNEQUAL),
        ("switch(a){case a^(); echo no}; echo no", "", UNEQUAL_LINE, UNEQUAL),
        ("~ a a^(); echo no", "", UNEQUAL_LINE, UNEQUAL),
        ("if(echo a^()) echo no; if not echo no", "", UNEQUAL_LINE, UNEQUAL),
        ("! echo a^() || echo no", "", UNEQUAL_LINE, UNEQUAL),
        ("fn f {echo a^(); echo no}; f; echo no", "", UNEQUAL_LINE, UNEQUAL),
        ("eval 'echo a^()'; echo no", "", UNEQUAL_LINE, UNEQUAL),
        ("fn sigexit {echo bye}; echo a^()", "bye\n", UNEQUAL_LINE, UNEQUAL),
        (
            "echo $$none; echo no",
            "",
            "rc: variable name not singleton\n",
            "variable name not singleton",
        ),
        ("echo a\0b; echo no", "", "rc: null in argument\n", "null in argument"),
        ("cat <none; echo no", "", "rc: none: file does not exist\n", NO_FILE),
        ("{echo no} >none/x; echo no", "", "rc: none/x: file does not exist\n", NO_FILE),
        ("cd / <none; echo no", "", "rc: none: file does not exist\n", NO_FILE),
        ("echo a >[2=9]; echo no", "", "rc: 9: bad file descriptor\n", "bad file descriptor"),
        ("echo a >x/y || echo no", "", "rc: x/y: file does not exist\n", NO_FILE),
        (
            "eval 'echo ('; echo no",
            "",
            "rc: line 1: unexpected end of input\n",
            "line 1: unexpected end of input",
        ),
        (". wrong; echo no", "before\n", "rc: line 2: unexpected )\n", "line 2: unexpected )"),
        (
            "if not echo a; echo no",
            "",
            "rc: if not does not follow if\n",
            "if not does not follow if",
        ),
        (
            "@ {echo a^(); echo no}; echo $status",
            "mismatched list lengths in concatenation\n",
            UNEQUAL_LINE,
            "",
        ),
        (
            "x=`{echo a; cat <none; echo no}; echo $x $status",
            "a file does not exist\n",
            "rc: none: file does not exist\n",
            "",
        ),
        (
            "cat <none | cat; echo $status",
            "file does not exist|\n",
            "rc: none: file does not exist\n",
            "",
        ),
        ("none; echo go on", "go on\n", "rc: none: file does not exist\n", ""),
        ("cd none; echo go on", "go on\n", "rc: cd: none: file does not exist\n", ""),
        (". none; echo go on", "go on\n", "rc: .: none: file does not exist\n", ""),
        (
            "shift x; wait 99; echo go on",
            "go on\n",
            "rc: shift: bad number\nrc: wait: no such child\n",
            "",
        ),
        ("exec none; echo go on", "go on\n", "rc: none: file does not exist\n", ""),
        (
            "whatis none; false; echo go on",
            "go on\n",
            "rc: whatis: none: file does not exist\n",
            "",
        ),
    ]);
}

/// An interactive shell gives up only the line.
#[test]
fn an_error_of_the_shell_ends_a_line() {
    let rows: InputRows = &[
        (
            &["-i"],
            &["echo a^(); echo no\n", "echo $status\n"],
            (
                "mismatched list lengths in concatenation\n",
                "% rc: mismatched list lengths in concatenation\n% % ",
                "",
            ),
        ),
        (
            &["-i"],
            &["{cat <none; echo no} >x; echo no\n", "fds\n"],
            ("0 1 2\n", "% rc: none: file does not exist\n% % ", ""),
        ),
        (
            &["-i"],
            &["eval 'echo ('; echo no\n", "echo a\n"],
            ("a\n", "% rc: line 1: unexpected end of input\n% % ", ""),
        ),
        (
            &["-i"],
            &[". wrong; echo no\n", "echo a\n"],
            ("before\na\n", "% rc: line 2: unexpected )\n% % ", ""),
        ),
        (
            &["-i"],
            &["echo a^()\necho a\n"],
            ("a\n", "% rc: mismatched list lengths in concatenation\n% ", ""),
        ),
        (
            &["-ie"],
            &["echo a^()\n", "echo a\n"],
            ("a\n", "% rc: mismatched list lengths in concatenation\n% % ", ""),
        ),
        (
            &["-i"],
            &["fn f {if(! ~ $#* 40) f $* a >[1=1]; echo $#*}; f\n", "echo a\n"],
            ("a\n", "% rc: 1: too many open files\n% % ", ""),
        ),
        (
            &[],
            &["cat <none\n", "echo no\n"],
            ("", "rc: none: file does not exist\n", "file does not exist"),
        ),
    ];
    let mut wrong = String::new();
    for (arguments, input, expected) in rows {
        let found = outcome(&mut Fake::new(input), arguments);
        if (&*found.0, &*found.1, &*found.2) != *expected {
            wrong += &format!("{arguments:?} {input:?}: {found:?}\n");
        }
    }
    assert!(wrong.is_empty(), "\n{wrong}");
}

/// Redirections with no command make their files, and nothing else.
#[test]
fn redirections_alone_do_not_stay() {
    check(&[
        (">x; echo a; cat x >[1=2]", "a\n", "", ""),
        ("echo a >x; >x; cat x >[1=2]; echo b", "b\n", "", ""),
        ("echo a >x; >>x; cat x >[1=2]", "", "a\n", ""),
        (">>new; echo a; cat new >[1=2]", "a\n", "", ""),
        ("<two; cat", "input\nmore\n", "", ""),
        ("<none; echo no", "", "rc: none: file does not exist\n", "file does not exist"),
        (">[5]x; fds", "0 1 2\n", "", ""),
        ("x=1 >y; echo $x; cat y >[1=2]", "1\n", "", ""),
        ("exec >x; echo a; cat x >[1=2]", "", "a\n", ""),
    ]);
}

#[test]
fn functions_have_many_names() {
    check(&[
        ("fn f g {echo $*}; f a; g b", "a\nb\n", "", ""),
        (
            "fn f g h {echo a}; fn f h; g; whatis f",
            "a\n",
            "rc: whatis: f: file does not exist\n",
            "file does not exist",
        ),
        ("fn f 'a b' {echo a}; 'a b'", "a\n", "", ""),
        ("fn f g {echo a}; fn f; env", "fn#g=fn g {\\n\\techo a\\n}\\n\n", "", ""),
        ("fn h {fn f g {echo a}}; whatis h", "fn h {\n\tfn f g {\n\t\techo a\n\t}\n}\n", "", ""),
    ]);
}

#[test]
fn cd_says_where_cdpath_led() {
    check(&[
        ("cdpath=/; cd bin; pwd", "/bin\n/bin\n", "", ""),
        ("cdpath=(/none /tmp/); cd /; cd d", "/tmp/d\n", "", ""),
        ("cdpath=. cd d; pwd", "/tmp/d\n", "", ""),
        ("cdpath=('' /); cd d; pwd", "/tmp/d\n", "", ""),
        ("cdpath=/; cd d; pwd", "/tmp/d\n", "", ""),
        ("cdpath=/; cd /bin; cd ./.; pwd", "/bin\n", "", ""),
    ]);
}

#[test]
fn an_empty_list_is_a_value() {
    check(&[
        ("x=(); whatis x", "x=()\n", "", ""),
        ("x=a; x=(); whatis x; echo $#x", "x=()\n0\n", "", ""),
        (
            "x=() whatis x; whatis x",
            "x=()\n",
            "rc: whatis: x: file does not exist\n",
            "file does not exist",
        ),
        ("x=(); x=a true; whatis x; env", "x=()\n", "", ""),
        ("x=a true; whatis x", "", "rc: whatis: x: file does not exist\n", "file does not exist"),
        ("*=(); whatis '*'", "'*'=()\n", "", ""),
    ]);
}
