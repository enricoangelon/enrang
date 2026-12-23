//! The header of a program that is run and compared (TESTING 12).

use enrang_testkit::{Harness, Text, mask_addresses, program_header};

pub fn register(h: &mut Harness) {
    h.case("program/a header reads back", || {
        let text = "//! covers: H33\n//! stdout: a\\nb \\\\\n//! panic: \"it's \"x\" at 1\" at 7:15\n\
                    //! allocs: 3\n//! max-memory: 16MB\n//! row: F13\n//! row: F8\n//! cells: vm32\n\
                    let x = 1;\n//! exit: 9\n";
        let h = program_header(text).expect("a header");
        assert_eq!(h.stdout, Some(Text::Inline("a\nb \\\n".to_owned())));
        let panic = h.panic.as_ref().expect("a panic");
        assert_eq!((panic.line, panic.col), (7, 15));
        assert_eq!(panic.message, "it's \"x\" at 1");
        assert_eq!((h.allocs, h.max_memory), (Some(3), Some(16 << 20)));
        assert_eq!(h.rows, ["F13", "F8"]);
        assert_eq!(h.status(), 101, "`exit` after the header is code's");
        assert!(h.cells.on_vm("vm32") && !h.cells.on_vm("vm64"));
        assert!(h.states_a_run());
    });
    h.case("program/no header states nothing", || {
        let h =
            program_header("//! covers: H33\n//! target: vm64\nlet x = 1;\n").expect("a header");
        assert!(!h.states_a_run() && h.rows.is_empty() && h.status() == 0);
    });
    h.case("program/a broken header is refused", || {
        for (text, why) in [
            ("//! stdut: a", "has an unknown header `//! stdut`"),
            ("//! exit: 0\n//! exit: 0", "says `//! exit:` twice"),
            ("//! oracle: yes", "has an unknown header `//! oracle`"),
            (
                "//! cells: vm65",
                "`//! cells: vm65` is not a value of `cells`",
            ),
            (
                "//! panic: x at 1:2",
                "`//! panic: x at 1:2` is not a value of `panic`",
            ),
            ("//! stdout: \\q", "unknown escape `\\q`"),
            (
                "//! fault: WildPointer\n//! panic: \"x\" at 1:2",
                "states a panic and a fault",
            ),
        ] {
            assert_eq!(program_header(text).expect_err(text), why);
        }
    });
    h.case("program/addresses are masked", || {
        assert_eq!(mask_addresses("p 0x7f00, q 0x1\n0x"), "p 0x_, q 0x_\n0x");
    });
}
