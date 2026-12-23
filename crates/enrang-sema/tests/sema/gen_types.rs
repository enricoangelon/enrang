//! GenTypes (TESTING 14, plan g.1; owner 5A): the generated well-typed programs of
//! `enrang_testkit` pass phase 2 with no diagnostic, and one mutation of each gives
//! exactly the code it was made to give, at the line it changed; nothing panics.
//!
//! `scaled(200)` programs by default, a tenth of TESTING 23's 2k as TESTING 14 sets
//! the default scale; `ENRANG_SCALE=10` runs the full volume. A failure prints
//! `ENRANG_SEED` and the program.

use enrang_base::Span;
use enrang_sema::LibSource;
use enrang_testkit::{
    Harness, MutationKind, TypedProgram, catch_panic, in_parallel, rng_for, scaled, seed,
    typed_program,
};

use crate::support::{Run, run_with};

/// The 1-based line of a span's start in a run.
fn line_of(run: &Run, span: Span) -> usize {
    run.map.loc(span.lo).line as usize
}

/// Checks `text`, failing if phase 2 panics.
fn checked(text: &str) -> Result<Run, String> {
    let mut run = None;
    if let Some(message) = catch_panic(|| {
        run = Some(run_with(
            &[("m.en", text)],
            LibSource::Embedded,
            enrang_target::host_target(),
        ));
    }) {
        return Err(format!("phase 2 panicked: {message}"));
    }
    Ok(run.expect("set when the run returns"))
}

/// A generated program passes, and each of its mutants gives exactly its code at
/// its line.
fn verify(p: &TypedProgram) -> Result<usize, String> {
    let text = p.text(None);
    let run = checked(&text)?;
    if !run.diags.is_empty() {
        return Err(format!(
            "the program is rejected:\n{text}\n{}",
            run.rendered()
        ));
    }
    for m in &p.mutations {
        let mutant = p.text(Some(m));
        let run = checked(&mutant)?;
        let codes = run.codes();
        let line = p.line_of_stmt(m.line);
        let at_line = run
            .diags
            .first()
            .is_some_and(|d| line_of(&run, d.primary.span) == line);
        if codes.is_empty() || codes.iter().any(|c| c != m.kind.code()) || !at_line {
            return Err(format!(
                "{:?} at line {line} should give {} there:\n{mutant}\n{}",
                m.kind,
                m.kind.code(),
                run.rendered()
            ));
        }
    }
    Ok(p.mutations.len())
}

pub fn register(h: &mut Harness) {
    h.case(
        "gen_types/generated programs pass and their mutants give their codes",
        || {
            let mut rng = rng_for("sema/gen_types");
            let programs: Vec<TypedProgram> =
                (0..scaled(200)).map(|_| typed_program(&mut rng)).collect();
            for (n, result) in in_parallel(&programs, verify).into_iter().enumerate() {
                if let Err(message) = result {
                    panic!("program {n} of ENRANG_SEED={}: {message}", seed());
                }
            }
            let mut kinds = [0usize; 4];
            for p in &programs {
                for m in &p.mutations {
                    kinds[m.kind as usize] += 1;
                }
            }
            assert!(
                kinds.iter().all(|&count| count > 0),
                "every mutation kind was made: {kinds:?}"
            );
        },
    );
    h.case("gen_types/a broken program or mutant is caught", || {
        let mut p = TypedProgram::default();
        let line = p.stmt("const v: i64 = 1;".to_owned());
        p.stmt("console.log(v);".to_owned());
        assert_eq!(verify(&p), Ok(0));
        p.offer(
            MutationKind::ChangeType,
            line,
            "const v: string = 1;".to_owned(),
        );
        assert_eq!(verify(&p), Ok(1));
        let mut wrong = p.clone();
        wrong.mutations[0].kind = MutationKind::DropArm;
        assert!(verify(&wrong).is_err(), "the wrong code is caught");
        let mut elsewhere = p.clone();
        elsewhere.mutations[0].text = "const v: i64 = 1;".to_owned();
        assert!(
            verify(&elsewhere).is_err(),
            "a mutant that passes is caught"
        );
        let mut rejected = p.clone();
        rejected.stmts[0] = "const v: i64 = \"s\";".to_owned();
        assert!(verify(&rejected).is_err(), "a rejected program is caught");
    });
}
