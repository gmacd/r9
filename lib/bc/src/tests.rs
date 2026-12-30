use std::cmp::Ordering;
use std::format;
use std::string::{String, ToString};
use std::vec::Vec;

use crate::number::Stop;
use crate::{CALLS_MAX, Calculator, ERR_INTERRUPTED, Error, Number, World};

/// A program in memory, and what it prints.  It is interrupted after `patience` steps.
struct Paper<'a> {
    lines: std::str::Lines<'a>,
    output: String,
    patience: usize,
}

impl World for Paper<'_> {
    fn read_line(&mut self, line: &mut Vec<u8>) -> Result<bool, Error> {
        let next = self.lines.next();
        line.extend_from_slice(next.unwrap_or_default().as_bytes());
        Ok(next.is_some())
    }

    fn write(&mut self, bytes: &[u8]) {
        self.output.push_str(std::str::from_utf8(bytes).expect("text"));
    }

    fn report(&mut self, line: usize, err: Error) {
        self.output.push_str(&format!("<{line}: {err}>"));
    }

    fn is_interrupted(&mut self) -> bool {
        self.patience = self.patience.wrapping_sub(1);
        self.patience == 0
    }
}

fn run_on(calculator: &mut Calculator, program: &str) -> String {
    let mut paper = Paper { lines: program.lines(), output: String::new(), patience: 0 };
    calculator.run(&mut paper);
    paper.output
}

fn run(program: &str) -> String {
    run_on(&mut Calculator::default(), program)
}

/// `number` in `base`, with nobody to interrupt it.
fn text(number: &Number, base: u32) -> String {
    number.text(base, &mut || false).expect("a text")
}

/// The results of `program`, with blanks between them.
fn values(program: &str) -> String {
    run(program).trim_end().replace('\n', " ")
}

#[test]
fn operators_have_their_scales() {
    for (program, wanted) in [
        ("1+2*3; (1+2)*3; 7-2-1; 2^3^2; -2^2; 2 - -3", "7 9 4 512 -4 5"),
        ("7/2; -7/2; 7%2; -7%2; 7%-2; -7%-2", "3 -3 1 -1 1 -1"),
        ("scale=3; 7/2; 1/3; -1/3; 2/3; 7%2; 1%.3", "3.500 .333 -.333 .666 0 .0001"),
        ("1.5+1.25; 1.50; .5-.5; 1.25*1.25; 1.25*2; 1.5*1.5", "2.75 1.50 0 1.56 2.50 2.2"),
        ("scale=3; 1.25*1.25; 1.5*1.5; 1.5^3; 1.5^-1; 2^-2; 2^.9", "1.562 2.25 3.375 .666 .250 1"),
        (".1^-3; .5^-2; scale=3; .01^-2; .3^-1", "1000 4 10000.000 3.333"),
        ("1^99999999999.7; .1^0; 4^-.5; 1.10*2.1", "1 1 1 2.31"),
        ("1.5^2; 1.55^2; 2^-1; 0^0; 0^3; 1^99999999999; (-1)^99999999999", "2.2 2.40 0 1 0 1 -1"),
        ("sqrt(2); sqrt(16); sqrt(0); sqrt(2.00); scale=5; sqrt(2)", "1 4 0 1.41 1.41421"),
        ("length(0); length(.05); length(100); length(12.340)", "0 1 3 5"),
        ("scale(0); scale(.05); scale(100); scale(12.340); scale", "0 2 0 3 0"),
        ("2^-1*8; 8/-2*2; 3*-2+1; - -5; -(-5)", "0 -8 -5 5 5"),
        (
            "999999999+1; 1000000000-1; 10^18-1; -5+3; 3-5; -3-5",
            "1000000000 999999999 999999999999999999 -2 -2 -8",
        ),
    ] {
        assert_eq!(values(program), wanted, "{program}");
    }
}

#[test]
fn places_are_assigned_and_changed() {
    for (program, wanted) in [
        ("a=5; a; a+=2; a; a-=1; a; a*=3; a; a/=4; a; a%=3; a; a=2; a^=5; a", "5 7 6 18 4 1 32"),
        ("a=b=3; a; b; (a=4); 1+a=6; a", "3 3 4 7 6"),
        ("a++; ++a; a--; --a; a", "0 2 2 0 0"),
        ("a[1]=5; a[1.9]++; a[1]; ++a[1]; a[2]; a[0]-=3; a[0]; a", "5 6 7 0 -3 0"),
        ("a[i++]+=2; i; a[0]; a[i++]++; i; a[1]", "1 2 0 2 1"),
        ("scale=2.9; scale; scale++; scale; scale+=4; scale", "2 2 3 7"),
        ("7; .; .+1; a=9; .", "7 7 8 8"),
        ("a[65535]=1; a[65535]", "1"),
        ("a[2]=1; a[2]+=5; a[2]; a[0]; a[5]", "6 0 0"),
    ] {
        assert_eq!(values(program), wanted, "{program}");
    }
}

#[test]
fn bases_are_read_and_printed() {
    for (program, wanted) in [
        ("ibase=16; FF; .8; A.8; ibase=A; 10", "255 .5 10.5 10"),
        ("FF; 1A", "165 20"),
        ("FFFFFFFFF", "1666666665"),
        ("ibase=2; 101; 1.1; .01; .011", "5 1.5 .25 .375"),
        ("obase=16; 255; -255; 0; 3.5; .1; .05", "FF -FF 0 3.8 .1 .0C"),
        ("obase=2; 5; .5; -2.25", "101 .1000 -10.0100000"),
        ("obase=3; .1; .3", ".002 .022"),
        ("obase=100; 1234; 5.05; 0", " 12 34  05. 05 0"),
        ("obase=1000; 1234; .5", " 001 234 . 500"),
        ("obase=17; 20", " 01 03"),
        ("obase=16; 10^20", "56BC75E2D63100000"),
        ("ibase; obase; ibase=8; obase=10; 17", "10 10 17"),
    ] {
        assert_eq!(values(program), wanted, "{program}");
    }
}

#[test]
fn long_numbers_are_folded_and_can_be_read_again() {
    let output = run("2^300");
    let lines: Vec<&str> = output.lines().collect();
    assert_eq!((lines.len(), lines[0].len(), lines[1].len()), (2, 71, 21));
    assert_eq!(run(&format!("{}-2^300", output.trim_end())), "0\n");
    assert_eq!(run("10^69").len(), 71);
    assert_eq!(run("10^70").len(), 74);
}

#[test]
fn statements_run_as_they_stand() {
    for (program, wanted) in [
        ("for(i=1; i<=3; i++) print i\ni", "1 2 3 4"),
        ("while(i<3) {\ni++\nprint i }", "1 2 3"),
        ("for(i=0; 1; i++) { if(i==2) break; if(i<2) print i }; i", "0 1 2"),
        ("while(1) { while(1) break; print 1; break; print 2 }", "1"),
        ("if(1>2) print 1; if(2>1) print 2; if(0) print 3; if(4) print 4", "2 4"),
        ("if(1!=1) print 1; if(1<=1) print 2; if(1>=2) print 3; if(1==1.0) print 4", "2 4"),
        ("if(-1<1) print 1; if(-2<-1) print 2; if(-1>-2) print 3; if(1<-1) print 4", "1 2 3"),
        ("if(1)\n\nprint 1", "1"),
        ("if(1) { 5; print 6; a=7 }; a", "6 7"),
        ("while(i++<5); i", "6"),
        ("1 /* 2\n3 */ + 4", "5"),
        ("1 + \\\n2; 12\\\n34", "3 1234"),
        ("{ }; ; ;; 1", "1"),
        ("1; quit; 2", "1"),
        ("if(0) quit\n2", ""),
    ] {
        assert_eq!(values(program), wanted, "{program}");
    }
    assert_eq!(run("\"a b\"; 1; \"c\nd\"; print 2"), "a b1\nc\nd2\n");
    let mut silent = Calculator::default();
    silent.is_silent = true;
    assert_eq!(run_on(&mut silent, "1; a=2; a++; ++a; print a; \"x\""), "4\nx");
}

#[test]
fn functions_keep_what_is_theirs() {
    for (program, wanted) in [
        ("define f(x) { return x * x }; f(3); f(f(2)) + 1", "9 17"),
        (
            "define f(n) {\nif (n < 2) return 1\nreturn n * f(n - 1)\n}\nf(20)",
            "2432902008176640000",
        ),
        ("define f() { }; define g() { return }; f(); g()", "0 0"),
        ("a=1; define f(a) { a=5; b=a }; f(2); a; b", "0 1 5"),
        (
            "a=1; define f() { auto a, c[]\n auto d\n print a; a=2; c[1]=3; g() }
          define g() { print a; print c[1]; return 9 }; f(); a; c[1]",
            "0 2 3 0 1 0",
        ),
        ("define f(a[]) { a[0]=5; return a[1] }; b[0]=1; b[1]=2; f(b[]); b[0]", "2 1"),
        ("define f(a[], a) { return a[0]+a }; a[0]=1; a=7; f(a[ ], 2); a", "3 7"),
        ("define f(x) { while(1) { if(x>3) return x; x++ } }; f(1) + f(9)", "13"),
        ("define f(x)\n{\nreturn (x)\n}\nf(4)", "4"),
        ("define f(x) { return x }; define f(x) { return 2*x }; f(4)", "8"),
        ("define f(n) { if (n == 0) return 0; return f(n-1) }; f(999)", "0"),
    ] {
        assert_eq!(values(program), wanted, "{program}");
    }
}

#[test]
fn errors_are_told_and_leave_the_rest() {
    for (program, wanted) in [
        ("1/0\n2", "<1: division by zero>2\n"),
        ("1%0; 3\n2", "<1: division by zero>2\n"),
        ("0^-1", "<1: division by zero>"),
        ("sqrt(-1)", "<1: square root of a negative number>"),
        ("1 +\n2", "<1: syntax error>2\n"),
        ("(1", "<1: syntax error>"),
        ("1 2", "<1: syntax error>"),
        ("a b", "<1: syntax error>"),
        ("5 = 3", "<1: syntax error>"),
        ("else", "<1: unknown word>"),
        ("1 & 2", "<1: unknown character>"),
        ("if(!1) 2", "<1: there is no ! operator>"),
        ("a[-1]", "<1: an index has to be from 0 to 65535>"),
        ("a[65536]=1", "<1: an index has to be from 0 to 65535>"),
        (
            "ibase=17; ibase=1; obase=1\nobase=-2\nscale=-1\nscale=100001\nscale",
            "<1: ibase has to be from 2 to 16><2: obase has to be from 2 to 1000000>\
          <3: scale has to be from 0 to 100000><4: scale has to be from 0 to 100000>0\n",
        ),
        ("f(1)", "<1: no such function>"),
        (
            "define f(x) { return x }\nf()\nf(1,2)\nf(a[])",
            "<2: other arguments than the function has><3: other arguments than the function has>\
          <4: other arguments than the function has>",
        ),
        ("return 1", "<1: return outside of a function>"),
        ("break", "<1: break outside of a loop>"),
        ("define f(a, a) { }", "<1: a name is there twice>"),
        ("define f() { print 1; auto a }", "<1: auto has to be the first in a function>"),
        ("{ define f() { } }", "<1: a function in a statement>"),
        ("define f(x) {\nreturn x", "<2: unexpected end of the file>"),
        ("{ 1", "<1: unexpected end of the file>"),
        ("/* 1", "<1: unexpected end of the file>"),
        ("\"a", "<1: unexpected end of the file>"),
        ("for(;;) 1", "<1: syntax error>"),
        ("9^9^9^9", "<1: too many digits>"),
        (
            "scale=5\ndefine f() { scale=9; return 1/0 }\nf()\nscale\nscale=7; 1/0\nscale",
            "<3: division by zero>5\n<5: division by zero>7\n",
        ),
    ] {
        assert_eq!(run(program), wanted, "{program}");
    }
}

/// The estimate lets this one through, so it ends in the middle of the calculation.
#[test]
#[cfg_attr(miri, ignore)]
fn a_power_that_gets_too_long_is_an_error() {
    assert_eq!(run("10^1000000"), "<1: too many digits>");
}

#[test]
fn an_error_in_a_function_puts_all_back() {
    let program = "a=1; b[0]=2; scale=3; c=0
        define f(a, b[]) { auto c; scale=9; ibase=2; b[0]=0; c=1; d=4; return g(1) }
        define g(a) { return 1/0 }
        f(5, b[])
        a; b[0]; c; scale; ibase; d";
    assert_eq!(run(program), "<4: division by zero>1\n2\n0\n3\n10\n4\n");
}

#[test]
fn what_is_too_deep_is_an_error() {
    let many = if cfg!(miri) { 500 } else { 100_000 };
    let deep = format!("define f(n) {{ return f(n+1) }}\nf(0)\n{}", CALLS_MAX);
    assert_eq!(run(&deep), "<2: too many calls in each other>1000\n");
    for (open, close) in [
        ("(", ")"),
        ("{", "}"),
        ("- ", ""),
        ("2^", ""),
        ("a[", "]"),
        ("a=", ""),
        ("if(1) ", ""),
        ("sqrt(", ")"),
    ] {
        let nest =
            |depth: usize| run(&format!("{}1{}\n7", open.repeat(depth), close.repeat(depth)));
        assert!(!nest(20).contains("too many brackets"), "{open}");
        assert!(nest(many).ends_with("in each other>7\n"), "{open}");
    }
    let long = format!("{}1", "1+".repeat(many));
    assert_eq!(run(&long), format!("{}\n", many + 1));
}

#[test]
fn an_interrupt_ends_one_statement() {
    for program in ["while(1) a++\n5", "define f(x) { x=8; while(1) a++ }\nx=2; f(1)\nx"] {
        let mut paper = Paper { lines: program.lines(), output: String::new(), patience: 5000 };
        assert!(Calculator::default().run(&mut paper));
        assert!(paper.output.contains(&format!("{ERR_INTERRUPTED}>")), "{}", paper.output);
        assert!(paper.output.ends_with("5\n") || paper.output.ends_with("2\n"));
    }
}

/// The digits of well known numbers, cut and not rounded.
#[test]
fn the_library_is_right_to_the_last_digit() {
    let mut calculator = Calculator::default();
    calculator.load_library().expect("the library");
    for (program, wanted) in [
        ("scale", "50"),
        ("e(1)", "2.71828182845904523536028747135266249775724709369995"),
        ("4*a(1)", "3.14159265358979323846264338327950288419716939937508"),
        ("l(2)", ".69314718055994530941723212145817656807550013436025"),
        ("s(1)", ".84147098480789650665250232163029899962256306079837"),
        ("c(1)", ".54030230586813971740093660744297660373231042061792"),
        ("j(0,1)", ".76519768655796655144971752610266322090927428975532"),
        (
            "scale=10; e(0); c(0); s(0); a(0); l(1); j(0,0); j(1,0)",
            "1.0000000000 1.0000000000 0 0 0 1.0000000000 0",
        ),
        (
            "e(-1); e(10); e(100)",
            ".3678794411 22026.4657948067 \
          26881171418161354484126255515800135873611118.7737419224",
        ),
        (
            "s(-1); s(100); s(10^20); c(100); c(-1)",
            "-.8414709848 -.5063656411 -.6452512852 .8623188722 .5403023058",
        ),
        ("e(-1000000); e(-25); e(-23)", "0 0 .0000000001"),
        ("j(-2,3); j(2.7,3)", ".4860912605 .4860912605"),
        (
            "ibase=2; s(1); c(1); a(1); l(10); j(0,1)",
            ".8414709848 .5403023058 .7853981633 .6931471805 .7651976865",
        ),
        ("ibase=A; a(-1); a(1000); a(.001)", "-.7853981633 1.5697963271 .0009999996"),
        (
            "l(10); l(.1); l(10^50); l(.000000000000000000001)",
            "2.3025850929 -2.3025850929 115.1292546497 -48.3542869528",
        ),
        (
            "j(1,2); j(-1,2); j(2,-3); j(3,-3); j(0,30)",
            ".5767248077 -.5767248077 .4860912605 -.3090627222 -.0863679835",
        ),
        ("ibase=2; e(1); ibase; ibase=A; e(1); scale", "2.7182818284 2 2.7182818284 10"),
        ("a=5; t=6; n=7; z=8; e(1); a(1); a; t; n; z", "2.7182818284 .7853981633 5 6 7 8"),
    ] {
        assert_eq!(
            run_on(&mut calculator, program).trim_end().replace('\n', " "),
            wanted,
            "{program}"
        );
    }
    assert_eq!(
        run_on(&mut calculator, "l(0)\nl(-1)\nscale"),
        "<1: division by zero><2: square root of a negative number>10\n"
    );
}

/// The rule that ties a division to its remainder, for lengths around the limbs.
#[test]
fn quotients_and_remainders_fit() {
    let mut seed = 1u64;
    let mut random = |most: u64| {
        seed = seed.wrapping_mul(6_364_136_223_846_793_005).wrapping_add(1);
        (seed >> 33) % most
    };
    let rounds = if cfg!(miri) { 40 } else { 20_000 };
    for _ in 0..rounds {
        let mut make = || {
            let len = random(60) + 1;
            let kind = random(4);
            let digits = (0..len).map(|_| match kind {
                0 => '9',
                1 => {
                    if random(9) == 0 {
                        '1'
                    } else {
                        '0'
                    }
                }
                _ => char::from(b'0' + random(10) as u8),
            });
            let digits: String = digits.collect();
            Number::parse(&digits, 10, &mut || false).expect("a number")
        };
        let (a, b) = (make(), make());
        if b.is_zero() {
            continue;
        }
        let quotient = a.divide(&b, 0, &mut || false).expect("a quotient");
        let rest = a.remainder(&b, 0, &mut || false).expect("a rest");
        assert!(rest.compare(&b).expect("an order").is_lt() && !text(&rest, 10).starts_with('-'));
        let back = quotient.multiply(&b, 0, &mut || false).and_then(|product| product.add(&rest));
        assert_eq!(back.expect("the first").compare(&a), Ok(Ordering::Equal));
        let root = a.root(0, &mut || false).expect("a root");
        let next = root.add(&1.into()).expect("the next");
        let square = |number: &Number| number.multiply(number, 0, &mut || false).expect("a square");
        assert!(square(&root).compare(&a).expect("an order").is_le());
        assert!(square(&next).compare(&a).expect("an order").is_gt());
        assert_eq!(
            Number::parse(&text(&a, 16), 16, &mut || false).expect("read again").compare(&a),
            Ok(Ordering::Equal)
        );
    }
}

#[test]
fn whole_numbers_become_indices() {
    let number = |text: &str| Number::parse(text, 10, &mut || false).expect("a number");
    assert_eq!(number("4294967295.9").index(), Some(u32::MAX));
    assert_eq!(number("4294967296").index(), None);
    assert_eq!(number("0.5").negate().index(), Some(0));
    assert_eq!(number("1").negate().index(), None);
    assert_eq!(text(&Number::from(u32::MAX), 10), u32::MAX.to_string());
}

/// An interrupt ends a calculation in the middle of one operation, at whatever point it comes.
#[test]
fn an_interrupt_ends_one_operation() {
    let number = |text| Number::parse(text, 10, &mut || false).expect("a number");
    let (long, exponent) = (number(&"7".repeat(if cfg!(miri) { 40 } else { 400 })), number("40"));
    let calculate = |stop: Stop| {
        let power = long.power(&exponent, 0, stop)?;
        let rest = power.remainder(&long, 5, stop)?;
        let root = power.root(9, stop)?.multiply(&power, 0, stop)?.add(&rest)?;
        Number::parse(&long.text(2, stop)?, 2, stop)?.compare(&long)?;
        root.divide(&long, 5, stop)?.text(2, stop)
    };
    let mut asked = 0;
    let whole = calculate(&mut || {
        asked += 1;
        false
    });
    assert!(whole.is_ok() && asked > if cfg!(miri) { 1000 } else { 10_000 }, "asked {asked} times");
    for end in (1..asked).step_by(if cfg!(miri) { asked / 2 } else { asked / 9 }) {
        let mut count = 0;
        let cut = calculate(&mut || {
            count += 1;
            count == end
        });
        assert_eq!((cut, count), (Err(ERR_INTERRUPTED), end));
    }
}

/// Each loop over the digits of a number asks whether to go on, once for each round.
#[test]
fn each_long_operation_asks() {
    let number = |text: &str| Number::parse(text, 10, &mut || false).expect("a number");
    let (long, half) = (number(&"7".repeat(900)), number(&"3".repeat(450)));
    let ones = "1".repeat(100);
    let fraction = number(&format!(".{}", "3".repeat(30)));
    let asks = |least: usize, name: &str, operation: &dyn Fn(Stop) -> bool| {
        let mut asked = 0;
        let is_done = operation(&mut || {
            asked += 1;
            false
        });
        assert!(is_done && asked >= least, "{name}: asked {asked} times");
        let is_done = operation(&mut || true);
        assert!(!is_done, "{name}: not ended");
    };
    asks(100, "product", &|stop| long.multiply(&long, 0, stop).is_ok());
    asks(50, "quotient", &|stop| long.divide(&half, 0, stop).is_ok());
    asks(100, "remainder", &|stop| long.remainder(&half, 0, stop).is_ok());
    asks(300, "power", &|stop| long.power(&number("3"), 0, stop).is_ok());
    let below = number("0").subtract(&number("3")).expect("a number");
    asks(350, "negative power", &|stop| long.power(&below, 3600, stop).is_ok());
    let places = number(&format!("{}.{}", "7".repeat(900), "7".repeat(20)));
    asks(50, "quotient with fewer places", &|stop| places.divide(&half, 0, stop).is_ok());
    asks(50, "root", &|stop| long.root(0, stop).is_ok());
    asks(100, "digits", &|stop| Number::parse(&ones, 2, stop).is_ok());
    asks(210, "places", &|stop| Number::parse(&format!(".{ones}"), 2, stop).is_ok());
    asks(2900, "text", &|stop| long.text(2, stop).is_ok());
    asks(100, "text of a fraction", &|stop| fraction.text(2, stop).is_ok());
}

/// A program has few steps here, so nearly all it asks comes from inside one operation.
#[test]
fn an_interrupt_reaches_each_operation_of_a_program() {
    let (long, half) = ("7".repeat(900), "3".repeat(450));
    for (least, program) in [
        (50, format!("z={long}*{long}")),
        (25, format!("z={long}/{half}")),
        (50, format!("z={long}%{half}")),
        (150, format!("z={long}^3")),
        (50, format!("z=sqrt({long})")),
        (50, format!("ibase=2\nz={}", "1".repeat(100))),
        (1450, format!("obase=2\n{long}")),
        (125, "7".repeat(20_000)),
    ] {
        let run = |patience: usize| {
            let output = String::new();
            let mut paper = Paper { lines: program.lines(), output, patience };
            Calculator::default().run(&mut paper);
            (patience - paper.patience.min(patience), paper.output)
        };
        let shown = &program[..program.len().min(12)];
        let (asked, output) = run(usize::MAX);
        assert!(asked >= least && !output.contains('<'), "{shown}: asked {asked} times");
        let (_, output) = run(asked / 2);
        assert!(output.contains(": interrupted>"), "{shown}: not ended");
    }
}

#[test]
fn a_text_is_printed_as_it_is() {
    struct Raw(Option<&'static [u8]>, Vec<u8>);
    impl World for Raw {
        fn read_line(&mut self, line: &mut Vec<u8>) -> Result<bool, Error> {
            let next = self.0.take();
            line.extend_from_slice(next.unwrap_or_default());
            Ok(next.is_some())
        }

        fn write(&mut self, bytes: &[u8]) {
            self.1.extend_from_slice(bytes);
        }

        fn report(&mut self, _: usize, err: Error) {
            panic!("{err}");
        }

        fn is_interrupted(&mut self) -> bool {
            false
        }
    }
    let mut raw = Raw(Some(b"\"\xff\xfe\""), Vec::new());
    Calculator::default().run(&mut raw);
    assert_eq!(raw.1, b"\xff\xfe");
}
