//! What stored code may not do (ARCHITECTURE 6.8), one case for each rule that this
//! compiler's own code keeps and only a tool that knows the format could break: a
//! function of a module's interface file is changed, the file's hashes and its number of
//! places made to match, and `check` says in what way it is wrong.
//!
//! `stored.rs` changes files at random; this names the rule each change breaks.

use std::path::Path;

use enrang_driver::interface::{DIR, FileText};
use enrang_driver::{CheckOptions, Session, check_with};
use enrang_testkit::{Harness, TempDir};

use crate::support::target;

/// The module whose code is changed.
const LIB: &str = r##"public class Animal {
  public n: i64 = 1;
  private hidden: string = "s";
  private secret(): string { return "secret"; }
  public name(): string { return "animal"; }
}
public class Dog extends Animal { public m: i64 = 3; }
public class Made { public n: i64; public constructor(n: i64) { this.n = n; } }
public class Under extends Made { public k: i64 = 5; }
public class Lower extends Under { public j: i64 = 6; }
public class Sub extends Made { public constructor() { super(4); } }
public abstract class Shape { public n: i64 = 1; public abstract area(): string; }
public final class Plain { public a: i64; public b: i64 = 2; public c: Level; }
public final class Point implements Copy { public x: i64 = 4; }
public class Ends { public n: i64 = 0; public destructor() { console.log("end"); } }
public class Two { public a: i64 = 1; public b: string; public constructor(b: string) { this.b = b; } }
public enum Level { High, Low }
public interface Named { name(): string; }
public const START: Point = new Point { x: 9 };
private unsafe let ticks: i64 = 0;
private unsafe function risky(x: isize): isize { return x; }

public function add(a: i64, b: i64): i64 { return a + b; }
public function invert(a: bool): bool { return !a; }
public function text(a: string): string { return a; }
public function optional(a: isize, b: isize = 4): isize { return a + b; }
public function calls(): isize { return optional(1); }
public function total(xs: &i64[]): i64 {
  let sum = 0;
  for (const x of xs) { sum += *x; }
  return sum;
}
public function at(xs: &i64[], i: isize): i64 { return xs[i]; }
public function store(xs: &i64[], i: isize, to: &isize): i64 { return xs[i]; }
public function one(x: isize): isize { return x; }
public function set(a: &string): void { *a = "x"; }
public function captures(k: i64): i64 { const f = (x: i64) => x + k; return f(1); }
public function handed(): i64 { const f: fn(x: i64) => i64 = (x: i64) => x * 2; return f(1); }
public function negate(a: i64): i64 { return -a; }
public function named(): i64 { const f: fn(a: i64) => i64 = negate; return f(1); }
public function apply(f: (x: i64) => i64): i64 { return f(1); }
public function applied(): i64 { return apply(negate); }
public function passed(f: fn(x: i64) => i64): i64 { return apply(f); }
public function danger(f: unsafe fn(x: i64) => i64): i64 { unsafe { return f(1); } }
public function dog(): Dog { return new Dog(); }
public function under(): Under { return new Under(3); }
public function plain(): Plain { return new Plain { a: 1, c: Level.Low }; }
public function made(): Made { return new Made(1); }
public function sub(): Sub { return new Sub(); }
public function again(s: &Sub): void { }
public function boxed(): Box<i64> { return new Box<i64>(1); }
public function shown(x: i64): string { return `a${x}b`; }
public function across(p: Point): i64 { return p.x; }
public function size(): usize { return sizeOf<i64>(); }
public function start(): Point { return START; }
public function touch(): i64 { unsafe { ticks += 1; return ticks; } }
public function speak(a: &Animal): string { return a.name(); }
public function area(a: &Shape): string { return a.area(); }
public function tell<T extends Named>(a: &T): string { return a.name(); }
public function leave(e: &Ends): void { }
"##;

/// A function of [`LIB`], a text of its code for another, and what is wrong then.
type Forgery = (
    &'static str,
    &'static [(&'static str, &'static str)],
    &'static str,
);

const FORGERIES: &[Forgery] = &[
    // Types, locals and constants.
    (
        "fn ::add",
        &[("_1: i64;", "_1: _;")],
        "holds code that can't be read: no type `_`",
    ),
    (
        "fn ::add",
        &[("copy _2", "const true: i64")],
        "holds code that can't be read: not a constant of type `i64`",
    ),
    (
        "fn ::add",
        &[("copy _2", "const void: i64")],
        "holds code that can't be read: not a constant of type `i64`",
    ),
    (
        "fn ::add",
        &[("copy _2", "const \"a\": i64")],
        "holds code that can't be read: not a constant of type `i64`",
    ),
    (
        "fn ::add",
        &[("copy _2", "const nan(1): i64")],
        "holds code that can't be read: not a constant of type `i64`",
    ),
    (
        "fn ::add",
        &[("copy _2", "const 99999999999999999999: i64")],
        "is not what this compiler writes for what it holds",
    ),
    (
        "fn ::add",
        &[("copy _2", "const static_addr(::START): i64")],
        "holds a constant that is no `i64` in `add`",
    ),
    (
        "fn ::invert",
        &[("copy _1", "const overridden(0): bool")],
        "holds a constant that is no `bool` in `invert`",
    ),
    (
        "fn ::named",
        &[("const fn ::negate:", "const fn ::risky:")],
        "holds a constant that is no `fn(i64) => i64` in `named`",
    ),
    (
        "fn ::named",
        &[("const fn ::negate:", "const fn ::invert:")],
        "holds a constant that is no `fn(i64) => i64` in `named`",
    ),
    (
        "fn ::named",
        &[("const fn ::negate:", "const fn ::Named::name:")],
        "calls `Named.name`, which has no code, in `named`",
    ),
    (
        "fn ::touch",
        &[(
            "_1 = const static_addr(::ticks): *i64 @ r0;",
            "_1 = const static_addr(::ticks): *i64;",
        )],
        "uses `ticks`, an `unsafe let`, outside `unsafe`, in `touch`",
    ),
    (
        "fn ::optional",
        &[("  defaults _3;\n", "")],
        "does not count the arguments it was given in `optional`",
    ),
    (
        "arrow#0 of fn ::handed",
        &[
            ("(_1: &[],", "(_1: &[i64],"),
            ("_1: &[] env", "_1: &[i64] env"),
        ],
        "does not hold what it captures in `handed`",
    ),
    (
        "fn ::add",
        &[("  bb0: {", "  let _3: i64 arg;\n  bb0: {")],
        "takes other arguments in `add`",
    ),
    (
        "fn ::at",
        &[("_3 = copy _2;", "_3 = copy _3;")],
        "makes a value from itself in `at`",
    ),
    (
        "fn ::speak",
        &[("_2 = &*_1", "_2 = &*_2")],
        "makes a value from itself in `speak`",
    ),
    // Loops, storage and parameters that a call may leave out.
    (
        "fn ::total",
        &[
            ("check_bounds(copy _3, copy _4);", "nop;"),
            ("&(*_1)[_3] [for", "&*_6 [for"),
        ],
        "has a loop over no elements in `total`",
    ),
    (
        "fn ::total",
        &[("_3 = const 0: isize;", "_3 = const 1: isize;")],
        "changes the counter of a loop in `total`",
    ),
    (
        "fn ::total",
        &[(
            "add(copy _3, const 1: isize)",
            "add(copy _3, const 0: isize)",
        )],
        "changes the counter of a loop in `total`",
    ),
    (
        "fn ::total",
        &[(
            "add(copy _3, const 1: isize)",
            "add(copy _4, const 1: isize)",
        )],
        "changes the counter of a loop in `total`",
    ),
    (
        "fn ::total",
        &[("_7 = copy _2;", "_3 = const 0: isize;")],
        "changes the counter of a loop in `total`",
    ),
    (
        "fn ::total",
        &[("_7 = copy _2;", "_3 = add(copy _3, const 1: isize);")],
        "changes the counter of a loop in `total`",
    ),
    (
        "fn ::total",
        &[(
            "    goto bb1;\n  }\n  bb4",
            "    _3 = copy _4;\n    goto bb1;\n  }\n  bb4",
        )],
        "changes the counter of a loop in `total`",
    ),
    (
        "fn ::total",
        &[(
            "    storage_dead(_6);\n",
            "    storage_dead(_6);\n    _7 = copy *_6;\n",
        )],
        "uses a variable outside its block in `total`",
    ),
    (
        "fn ::optional",
        &[("otherwise: bb1", "otherwise: bb2")],
        "uses a parameter that a call may leave out in `optional`",
    ),
    (
        "fn ::optional",
        &[("    goto bb2;", "    _3 = const 2: isize;\n    goto bb2;")],
        "uses a parameter that a call may leave out in `optional`",
    ),
    (
        "fn ::Two::#ctor",
        &[("    field_init((*_1).a, const 1: i64);\n", "")],
        "leaves the field `a` without its value in the constructor of `Two`",
    ),
    // What code can see.
    (
        "fn ::handed",
        &[("arrow_fn#0", "const fn ::START: fn(i64) => i64")],
        "calls `START`, which is no function, in `handed`",
    ),
    (
        "fn ::area",
        &[("virtual ::Shape::area [copy _2]", "::Shape::area")],
        "calls `Shape.area`, which has no code, in `area`",
    ),
    (
        "fn ::speak",
        &[("_0 = virtual", "_0 = copy (*_1).hidden;\n    _0 = virtual")],
        "uses the field `hidden` of `Animal`, which it can't see, in `speak`",
    ),
    (
        "fn ::speak",
        &[("virtual ::Animal::name [copy _2]", "::Animal::secret")],
        "uses `Animal.secret`, which it can't see, in `speak`",
    ),
    // Statements.
    (
        "fn ::text",
        &[("move _1", "copy _1")],
        "copies a `string`, which only moves, in `text`",
    ),
    (
        "fn ::store",
        &[("    check_bounds", "    _5 = copy _4;\n    check_bounds")],
        "checks an index against an old length in `store`",
    ),
    (
        "fn ::store",
        &[(
            "    check_bounds",
            "    *_3 = const 1: isize;\n    check_bounds",
        )],
        "checks an index against an old length in `store`",
    ),
    (
        "fn ::set",
        &[("    *_1 = const \"x\": string;\n", "")],
        "drops a value it does not replace in `set`",
    ),
    (
        "fn ::set",
        &[("(*_1) [assign]", "(*_1)")],
        "drops a value that is not its own in `set`",
    ),
    (
        "fn ::add",
        &[("    return;", "    storage_dead(_1);\n    return;")],
        "ends an argument before the function in `add`",
    ),
    (
        "fn ::size",
        &[("<i64>()", "<i64>(const 1: i64)")],
        "uses `SizeOf` at types it does not take in `size`",
    ),
    (
        "fn ::add",
        &[("    return;", "    asm(\"nop\");\n    return;")],
        "runs `asm` outside `unsafe` in `add`",
    ),
    // Values.
    (
        "fn ::negate",
        &[("checked_neg(", "not(")],
        "computes with a `i64` in `negate`",
    ),
    (
        "fn ::invert",
        &[("not(", "checked_neg(")],
        "computes with a `bool` in `invert`",
    ),
    (
        "fn ::invert",
        &[("not(", "neg(")],
        "computes with a `bool` in `invert`",
    ),
    (
        "fn ::invert",
        &[("not(", "bit_not(")],
        "computes with a `bool` in `invert`",
    ),
    (
        "fn ::invert",
        &[("not(copy _1)", "add(copy _1, copy _1)")],
        "computes with a `bool` in `invert`",
    ),
    (
        "fn ::invert",
        &[("not(copy _1)", "checked_add(copy _1, copy _1)")],
        "computes with a `bool` in `invert`",
    ),
    (
        "fn ::handed",
        &[("arrow_fn#0", "arrow_fn#1")],
        "names an arrow that does not fit its type in `handed`",
    ),
    (
        "fn ::captures",
        &[("arrow#0", "arrow#1")],
        "makes a closure of code that does not fit it in `captures`",
    ),
    (
        "fn ::applied",
        &[("fn ::negate", "fn ::invert")],
        "makes a closure of code that does not fit it in `applied`",
    ),
    (
        "fn ::applied",
        &[("fn ::negate", "fn ::risky")],
        "makes a closure of code that does not fit it in `applied`",
    ),
    (
        "fn ::applied",
        &[("fn ::negate", "fn ::START")],
        "calls `START`, which is no function, in `applied`",
    ),
    (
        "fn ::start",
        &[("const 9:", "const 10:")],
        "makes a `Point` with no constructor in `start`",
    ),
    (
        "fn ::Made::#ctor",
        &[(
            "  bb0: {",
            "  let _3: bool temp;\n  bb0: {\n    _3 = const overridden(n): bool;",
        )],
        "reads which fields a class below sets in the constructor of `Made`",
    ),
    // Calls.
    (
        "fn ::calls",
        &[(
            "::optional(const 1: isize, const 1: isize)",
            "::risky(const 1: isize)",
        )],
        "calls `risky` outside `unsafe` in `calls`",
    ),
    (
        "fn ::calls",
        &[("::optional(", "foreign ::optional(")],
        "calls `optional` as a foreign function in `calls`",
    ),
    (
        "fn ::calls",
        &[(
            "const 1: isize, const 1: isize",
            "const 1: isize, const 2: isize",
        )],
        "calls a function with other arguments in `calls`",
    ),
    (
        "fn ::calls",
        &[(
            "const 1: isize, const 1: isize",
            "const 1: isize, const 3: isize",
        )],
        "calls a function with other arguments in `calls`",
    ),
    (
        "fn ::calls",
        &[("const 1: isize, const 1: isize", "const 0: isize")],
        "calls a function with other arguments in `calls`",
    ),
    (
        "fn ::calls",
        &[("::optional(const 1: isize, const 1: isize)", "::risky()")],
        "calls `risky` outside `unsafe` in `calls`",
    ),
    (
        "fn ::calls",
        &[("::optional(const 1: isize, const 1: isize)", "::one()")],
        "calls a function with other arguments in `calls`",
    ),
    (
        "fn ::plain",
        &[("(move _2)", "(move _2, const 1: i64)")],
        "calls a function with other arguments in `plain`",
    ),
    (
        "fn ::danger",
        &[("-> bb1 @ r0", "-> bb1")],
        "calls an `unsafe` function pointer outside `unsafe` in `danger`",
    ),
    (
        "fn ::leave",
        &[(
            "  bb0: {\n    return;\n  }\n",
            "  let _2: &::Ends temp;\n  bb0: {\n    _2 = &*_1 [reborrow];\n    _0 = ::Ends::#dtor(move _2) -> bb1;\n  }\n  bb1: {\n    return;\n  }\n",
        )],
        "calls a destructor in `leave`",
    ),
    (
        "fn ::leave",
        &[(
            "  bb0: {\n    return;\n  }\n",
            "  let _2: bool temp;\n  bb0: {\n    _2 = const true: bool;\n    _0 = form expect toBe(copy _2, copy _2) -> bb1;\n  }\n  bb1: {\n    return;\n  }\n",
        )],
        "holds a test in `leave`",
    ),
    // Construction.
    (
        "fn ::made",
        &[("    set_table(_0, ::Made);\n", "")],
        "makes a `Made` with no method table in `made`",
    ),
    (
        "fn ::made",
        &[("[auto-borrow]", "[reborrow]")],
        "makes an object in no way a class allows in `made`",
    ),
    (
        "fn ::under",
        &[("implicit_ctor ::Under(", "implicit_ctor ::Made(")],
        "makes an object in no way a class allows in `under`",
    ),
    (
        "fn ::under",
        &[("implicit_ctor ::Under(", "implicit_ctor ::Lower(")],
        "makes an object in no way a class allows in `under`",
    ),
    (
        "fn ::plain",
        &[("leaving(b)", "leaving(b, c)")],
        "leaves out the field `c`, which has no default, in `plain`",
    ),
    (
        "fn ::plain",
        &[("    _0.a = const 1: i64;\n", "")],
        "makes a `Plain` with a field left out in `plain`",
    ),
    (
        "fn ::again",
        &[(
            "  bb0: {\n    return;\n  }\n",
            "  let _2: &::Sub temp;\n  let _3: &::Made temp;\n  bb0: {\n    _2 = &*_1 [auto-borrow];\n    _3 = convert(upcast, move _2);\n    _0 = ::Made::#ctor(move _3, const 1: i64) -> bb1;\n  }\n  bb1: {\n    return;\n  }\n",
        )],
        "makes an object in no way a class allows in `again`",
    ),
    (
        "fn ::sub",
        &[
            (
                "let _2: void temp;",
                "let _2: void temp;\n  let _3: &::Made temp;",
            ),
            (
                "    _2 = ::Sub::#ctor(move _1)",
                "    _3 = convert(upcast, move _1);\n    _2 = ::Made::#ctor(move _3, const 1: i64)",
            ),
        ],
        "makes an object in no way a class allows in `sub`",
    ),
    (
        "fn ::under",
        &[("_2 = implicit_ctor ::Under(move _1) -> bb1;", "goto bb1;")],
        "makes an object in no way a class allows in `under`",
    ),
    (
        "fn ::under",
        &[(
            "_5 = ::Made::#ctor(move _4, const 3: i64) -> bb2;",
            "goto bb2;",
        )],
        "makes an object in no way a class allows in `under`",
    ),
    (
        "fn ::made",
        &[
            ("_1: &", "_1: *"),
            ("&_0 [auto-borrow]", "addr_of _0"),
            (
                "::Made::#ctor(move _1, const 1: i64)",
                "named_fill ::Made leaving(n)(move _1)",
            ),
        ],
        "makes an object in no way a class allows in `made`",
    ),
    (
        "fn ::boxed",
        &[(
            "\"alloc/box\"::Box<i64>::#ctor(move _1, const 1: i64)",
            "named_fill \"alloc/box\"::Box<i64> leaving()(move _1)",
        )],
        "makes an object in no way a class allows in `boxed`",
    ),
    // The verifier's rules, which all code keeps: some that a tool would break.
    (
        "fn ::shown",
        &[(
            "form template(const \"a\": &string, move _2, const \"b\": &string)",
            "form log(move _2)",
        )],
        "breaks the code's own rules: a call returning `void` into `string` in `shown`",
    ),
    (
        "fn ::shown",
        &[(
            "form template(const \"a\": &string, move _2, const \"b\": &string)",
            "form concat()",
        )],
        "breaks the code's own rules: form `concat` needs `&string` and `&string` in `shown`",
    ),
    (
        "fn ::across",
        &[("copy _1.x", "cast(enum_to_int, copy _1, i64)")],
        "breaks the code's own rules: EnumToInt does not cast `Point` to `i64` in `across`",
    ),
    (
        "fn ::optional",
        &[("[0: bb2, otherwise: bb1]", "[0: bb2]")],
        "goes nowhere for some value in `optional`",
    ),
    (
        "fn ::at",
        &[("    check_bounds(copy _3, copy _4);\n", "")],
        "breaks the code's own rules: an index with no bounds check on its length in `at`",
    ),
];

/// Functions that only the processor calls.
const HANDLERS: &str = "@interrupt private function onTimer(frame: &InterruptFrame): void { }
public function handler(): InterruptHandler { return onTimer; }
public function plain(frame: &InterruptFrame): void { }
public function given(): fn(frame: &InterruptFrame) => void { return plain; }
";

const HANDLER_FORGERIES: &[Forgery] = &[
    (
        "fn ::plain",
        &[(
            "  bb0: {\n    return;\n  }\n",
            "  let _2: &\"os/prelude\"::InterruptFrame temp;\n  bb0: {\n    _2 = &*_1 [reborrow];\n    _0 = ::onTimer(move _2) -> bb1;\n  }\n  bb1: {\n    return;\n  }\n",
        )],
        "calls `onTimer`, an `@interrupt` function, in `plain`",
    ),
    (
        "fn ::handler",
        &[("fn ::onTimer", "fn ::plain")],
        "holds a constant that is no `InterruptHandler` in `handler`",
    ),
    (
        "fn ::given",
        &[("fn ::plain", "fn ::onTimer")],
        "holds a constant that is no `fn(&InterruptFrame) => void` in `given`",
    ),
];

/// Calls of generic functions and of interfaces' members.
const GENERIC: &str = "public enum Level { High, Low }
public interface Named { name(): string; }
public class Animal { public name(): string { return \"animal\"; } }
public class Two { public a: i64 = 1; }
public function same(a: Level | null, b: i64[] | null): bool { return a == a; }
public function tell<T extends Named>(a: &T): string { return a.name(); }
public function told(a: Animal, b: Two): string { return tell(&a); }
public function spoken(a: &Named): string { return a.name(); }
public function heard(a: Animal, b: Two): string { return spoken(&a); }
public function named(a: Animal, b: Two): Box<Named> { return new Box<Named>(a); }
public function direct(a: Level | null, b: &Two): string { if (a == a) { return \"x\"; } return \"y\"; }
public class Odd { public name(): i64 { return 1; } }
public function odd(a: Animal, b: Odd): Box<Named> { return new Box<Named>(a); }
public class Bag<T> { public n: i64 = 0; public tell(x: &T): string where T extends Named { return x.name(); } }
public function bagged(a: &Animal, b: &Two, g: &Bag<Animal>, h: &Bag<Two>): string { return g.tell(a); }
public final class Sorted<T extends Named> { public n: i64 = 0; }
public function count<T>(): i64 { return 1; }
public function counted(): i64 { return count<i64>(); }
public function counts(): i64 { return count<Sorted<Animal>>(); }
public function given<T>(x: &T): i64 { return 1; }
public function giver(): fn(x: &i64) => i64 { return given; }
public function loud(a: Box<Named>, b: Box<Two>): string { return a.name(); }
";

const GENERIC_FORGERIES: &[Forgery] = &[
    (
        "fn ::same",
        &[
            ("_3: &(::Level | null)", "_3: &(i64[] | null)"),
            ("_4: &(::Level | null)", "_4: &(i64[] | null)"),
            ("_3 = &_1", "_3 = &_2"),
            ("_4 = &_1", "_4 = &_2"),
            ("Eq<::Level | null>", "Eq<i64[] | null>"),
        ],
        "breaks a rule of the language: `i64[]` does not satisfy `Eq`: `equals` is missing",
    ),
    (
        "fn ::direct",
        &[
            ("_4: &(::Level | null)", "_4: &::Two"),
            ("_5: &(::Level | null)", "_5: &::Two"),
            ("_4 = &_1 [auto-borrow]", "_4 = &*_2 [reborrow]"),
            ("_5 = &_1 [auto-borrow]", "_5 = &*_2 [reborrow]"),
            ("Eq<::Level | null>", "Eq<::Two>"),
        ],
        "breaks a rule of the language: `Two` does not satisfy `Eq`: `equals` is missing",
    ),
    (
        "fn ::told",
        &[
            ("_3: &::Animal", "_3: &::Two"),
            ("_3 = &_1", "_3 = &_2"),
            ("::tell<::Animal>", "::tell<::Two>"),
        ],
        "breaks a rule of the language: `Two` does not satisfy its bound",
    ),
    (
        "fn ::told",
        &[("::tell<::Animal>", "::tell<::Animal, ::Two>")],
        "breaks the code's own rules: `tell` takes 1 type arguments, given 2, in `told`",
    ),
    (
        "fn ::heard",
        &[
            ("_3: &::Animal", "_3: &::Two"),
            ("_3 = &_1", "_3 = &_2"),
            ("::spoken<::Animal>", "::spoken<::Two>"),
        ],
        "breaks a rule of the language: `Two` does not satisfy its bound",
    ),
    (
        "fn ::named",
        &[
            ("_3: Box<::Animal>", "_3: Box<::Two>"),
            ("_4: &Box<::Animal>", "_4: &Box<::Two>"),
            (
                "Box<::Animal>::#ctor(move _4, move _1)",
                "Box<::Two>::#ctor(move _4, move _2)",
            ),
        ],
        "breaks the code's own rules: BoxToInterface does not convert `Box<Two>` to `Box<Named>` in `named`",
    ),
    (
        "fn ::odd",
        &[
            ("_3: Box<::Animal>", "_3: Box<::Odd>"),
            ("_4: &Box<::Animal>", "_4: &Box<::Odd>"),
            (
                "Box<::Animal>::#ctor(move _4, move _1)",
                "Box<::Odd>::#ctor(move _4, move _2)",
            ),
        ],
        "breaks a rule of the language: `Odd` does not satisfy `Named`: `name` has another signature",
    ),
    (
        "fn ::bagged",
        &[
            ("_5: &::Animal", "_5: &::Two"),
            ("_5 = &*_1", "_5 = &*_2"),
            ("_6: &::Bag<::Animal>", "_6: &::Bag<::Two>"),
            ("_6 = &*_3", "_6 = &*_4"),
            ("::Bag<::Animal>::tell", "::Bag<::Two>::tell"),
        ],
        "breaks a rule of the language: `Two` does not satisfy its bound",
    ),
    (
        "fn ::counted",
        &[("::count<i64>", "::count<&i64>")],
        "breaks a rule of the language: `T` can't stand for `&i64`",
    ),
    (
        "fn ::counted",
        &[("::count<i64>", "::count<::Named>")],
        "breaks a rule of the language: `T` can't stand for `Named`",
    ),
    (
        "fn ::counted",
        &[("  bb0: {", "  let _1: (&i64)[] temp;\n  bb0: {")],
        "breaks the code's own rules: _1 can't be a `(&i64)[]` in `counted`",
    ),
    (
        "fn ::counted",
        &[("  bb0: {", "  let _1: [::Named, i64] temp;\n  bb0: {")],
        "breaks a rule of the language: an interface type by value outside a parameter is not supported yet",
    ),
    (
        "fn ::counted",
        &[("  bb0: {", "  let _1: ::Sorted<::Two> temp;\n  bb0: {")],
        "breaks a rule of the language: `Two` does not satisfy `Named`",
    ),
    (
        "fn ::counted",
        &[("::count<i64>", "::count<::Named[]>")],
        "breaks a rule of the language: `T` can't stand for `Named[]`",
    ),
    (
        "fn ::counted",
        &[("::count<i64>", "::count<Box<\"core/prelude\"::Clone>>")],
        "breaks a rule of the language: an interface type by value outside a parameter is not supported yet",
    ),
    (
        "fn ::giver",
        &[("::given<i64>", "::given<i64, i64>")],
        "holds a constant that is no `fn(&i64) => i64` in `giver`",
    ),
    (
        "fn ::giver",
        &[("::given<i64>", "::given")],
        "holds a constant that is no `fn(&i64) => i64` in `giver`",
    ),
    (
        "fn ::loud",
        &[("_3: &::Named", "_3: &::Two"), ("_3 = &*_1", "_3 = &*_2")],
        "breaks a rule of the language: `Two` does not satisfy `Named`: `name` is missing",
    ),
    (
        "fn ::counts",
        &[("::Sorted<::Animal>", "::Sorted<::Two>")],
        "breaks a rule of the language: `Two` does not satisfy `Named`",
    ),
];

/// Functions of another program's file.
const FOREIGN: &str =
    "@dll(\"kernel32.dll\") private declare function Beep(tone: u32, time: u32): bool;
public function beep(): bool { unsafe { return Beep(440, 100); } }
public function same(a: u32, b: u32): bool { return a == b; }
";

const FOREIGN_FORGERIES: &[Forgery] = &[
    (
        "fn ::beep",
        &[("foreign ::Beep", "::Beep")],
        "calls `Beep`, which has no code, in `beep`",
    ),
    (
        "fn ::beep",
        &[("foreign ::Beep", "foreign ::same")],
        "calls `same` as a foreign function in `beep`",
    ),
    (
        "fn ::beep",
        &[("bb1 @ r0", "bb1")],
        "calls `Beep` outside `unsafe` in `beep`",
    ),
    (
        "fn ::beep",
        &[(", const 100: u32", "")],
        "calls a function with other arguments in `beep`",
    ),
];

/// What `check` says of the program in `dir`; `None` when it passes.
fn said(dir: &TempDir, on: &str) -> Option<String> {
    let mut session = Session::new();
    let options = CheckOptions {
        project: Some(dir.path().to_path_buf()),
        ..CheckOptions::default()
    };
    let entry = Path::new("main.en");
    let done = check_with(&mut session, dir.path(), entry, target(on), &options);
    let errors = session.dcx.take();
    let shown = (errors.iter()).map(|d| format!("{}: {}\n", d.code.name(), d.message));
    done.is_err().then(|| shown.collect())
}

/// What `check` says of the file `shared` with `edits` made in the code of `function`.
fn forged(dir: &TempDir, on: &str, shared: &str, (function, edits, _): Forgery) -> String {
    let (mut file, _) = FileText::parse(shared).expect("`check` wrote it");
    let start = file.bodies.find(&format!("{function} ")).expect(function);
    let end = start + file.bodies[start..].find("\n}\n").expect("its end") + 1;
    let at = file.bodies[..start].matches("\n}\n").count();
    let mut code = file.bodies[start..end].to_owned();
    for (old, new) in edits {
        assert_eq!(code.matches(old).count(), 1, "{old:?} in\n{code}");
        code = code.replace(old, new);
    }
    file.bodies.replace_range(start..end, &code);
    let mut places: Vec<String> = file.places.lines().map(str::to_owned).collect();
    loop {
        file.places = places.iter().map(|l| format!("{l}\n")).collect();
        dir.write("lib.eni", &file.render());
        let shown = said(dir, on).unwrap_or_default();
        if shown.contains("names more places than") {
            let cut = places[at].rfind(' ').expect("a place");
            places[at].truncate(cut);
        } else if shown.contains("names fewer places than") {
            places[at] += " 1:1-1";
        } else {
            return shown;
        }
    }
}

pub fn register(h: &mut Harness) {
    for (name, on, lib, forgeries) in [
        ("code", "vm64", LIB, FORGERIES),
        ("interrupts", "i386-none", HANDLERS, HANDLER_FORGERIES),
        ("calls", "vm64", GENERIC, GENERIC_FORGERIES),
        (
            "foreign functions",
            "x86_64-windows",
            FOREIGN,
            FOREIGN_FORGERIES,
        ),
    ] {
        h.case(format!("stored/forged {name}"), move || {
            let dir = TempDir::new("forged");
            dir.write("main.en", "import * as lib from \"./lib\";\n");
            dir.write("lib.en", lib);
            assert_eq!(said(&dir, on), None);
            let file = dir.path().join(DIR).join("lib.eni");
            let shared = std::fs::read_to_string(file).expect("a file");
            std::fs::remove_file(dir.path().join("lib.en")).expect("the source");
            dir.write("lib.eni", &shared);
            assert_eq!(said(&dir, on), None);
            let mut wrong = String::new();
            for &forgery in forgeries {
                let shown = forged(&dir, on, &shared, forgery);
                let (function, edits, what) = forgery;
                let want = format!("EN0316: the interface file of `lib.en` {what}\n");
                if shown != want {
                    wrong += &format!("{function} {edits:?}\n  want {want}  got  {shown}\n");
                }
            }
            assert!(wrong.is_empty(), "{wrong}");
        });
    }
}
