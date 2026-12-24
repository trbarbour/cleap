# Step CAF1: which Cubical results CLeaP can rely on (24 December)

Source: `doc/TASK-CAF1.md`, assigned by Tim through PR 436. Report `doc/reports/REPORT-CAF1.md`. Base `3d9e090`: the pilot's measurements were repeated after CA8 to CA9C landed. Everything is under `agda/caf1/`. The pilot, its check, the pin, the library and CI are unchanged, and nothing was sent outside the project.

| Requirement of the brief | Met by | Verified by |
| --- | --- | --- |
| 1: isolated runs, pinned compilers, one-commit comparisons | `toolchain.nix`, `run.sh` | Every run is on a copy, with its own home, library list and interfaces |
| 1: one command for the matrix, a second for the pilot | `run.sh observe`; `agda/scripts/check.sh` | `recorded/observed.txt` |
| 2: issue 9032, before and after identifying variables, valid face | `I9032`, `FaceDistinct`, `FaceEqualDropped`, `FaceEqualKept`, `IntervalNotBoolean` | `fix9032` against `master` |
| 2: issue 9031, universe assumptions, first invalid judgement, same-level control | `GlueSmall`, `I9031`, `SameLevelGlue`, `LiftedGlue` | `fix9031` against `master`; 22 library modules in `pilot.sh` |
| 2: issue 8974, fixing revision, Glue and composition, valid boundary | `I8974Glue`, `I8974HComp`, `Contractible`, `GlueAgree` | `fix8974` against `before8974` |
| 2: issue 6990, erased match apart from univalence, proved against printed, explicit map | `ErasedMatch`, `ErasedIndex`, `ErasedMatchInErased`; `I6990`, `I6990Proof`, `MainI6990`; `MainExplicit` | Compiled and run on eight compilers |
| 2: erased, compatible, full and no-Glue modes, with and without erasure | `in_mode` in `run.sh`; `From9032` … for erased imports | 9 modes for each of 15 probes |
| 2: observation apart from criterion | `observe` never fails; `judge` does | `judge` fails on all eight |
| 3: transitive imports and options; the name check; an indirect path | `exposure.sh`, `LibraryGlue`, `FalseClient`, `GlueTransport` | `recorded/exposure.txt` |
| 4: the pilot's tests on candidates | `pilot.sh`, `one-level.patch` | `recorded/pilot-*.txt` |

## Decisions, and what was rejected

**Modes are set by rewriting the first line of a copy**, so one text is judged in all of them. Probes that need two modes are checked as written.

**A refusal is recorded with its error and place.** A missing primitive (`InfectiveImport` in `Prelude`) is thereby told from the refusal of a faulty term.

**The proofs of the empty type for 9031 and 8974 are ours.** Upstream's tests stop at the first false step. Carrying it on shows that the step matters.

**The candidate joins two pull requests by their changes under `src/`.** They conflict only in the change log.

**Kept apart: `--without-K` alone.** It accepts more of issue 6990, but it doesn't claim to work with Cubical modules, and they can't import it. `judge` leaves it out.

**Rejected: a list of allowed Cubical modules or names as a guarantee.** Issue 8974 lies in the comparison of ordinary Glue terms.

**Rejected: a contradiction from the negated `∀ φ` inside `mkGComp`.** Not found, and not looked for beyond the computed term. The report states it as a question.

**`judge` isn't in CI.** It takes an hour to build, and no pin should have to pass or fail it until a candidate exists.

## Left open

- No fix exists for issue 6990. `-W error` is the guard.
- The whole Cubical library under one universe level. Only the 22 modules that name Glue were checked, with what they import.
- Upstream's discussions of 9031, 9032 and the two pull requests, which we couldn't read.
