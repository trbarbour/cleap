# Step CAF4: an example for Agda issue 6990 (24 December)

Source: `doc/TASK-CAF4.md`, assigned by Tim through PR 477. Report `doc/reports/REPORT-CAF4.md`, drafts `doc/NOTE-AGDA-UPSTREAM.md`. Base `c524fd6`. Everything run is under `agda/caf4/`. The pilot, its check, CAF1, CAF2, the pin and CI are unchanged. Nothing was sent outside the project.

| Requirement of the brief | Met by | Verified by |
| --- | --- | --- |
| Scope: current issue, linked work and tests; an equivalent test | Report, section 2 | Searches of the issues and of the tests at `153f16c7` |
| 1: standalone, only builtins, no library or registration | `example/` | `--no-libraries`, or a library file without dependencies; `replay.sh` sets an empty `AGDA_DIR` |
| 1: erased proof, tied to the value that is printed | `flipped-is-false` and `answer` in `Flipped.agda` | Agda; the generated Haskell in the report, section 3 |
| 1: proof against evaluation | Report, section 3 | `Path flipped false` and `Path flipped true` by a constant path are both refused; Agda's normal form stops at `unbox` |
| 1: output apart, proof closure checked first | `Print.agda`, `Main*.agda` | `replay.sh` copies them only after the proofs were checked |
| 2: four policies, three compilers, fresh directories | `replay.sh`, `compilers.nix` | `expected.tsv`, `recorded/runs.txt` |
| 2: control and literals in every row; stale programs and failed controls rejected | `program`, and the last loop of `replay.sh` | Two stand-in compilers: exit codes 1 and 2 |
| 2: tests by upstream's conventions | `upstream-tests/` | Upstream's `agda-tests` on a copy |
| 3: independent replay | Report, section 5 | Another thread, at `c3b6082` |
| 3: unsent comment of at most 250 words | `doc/NOTE-AGDA-UPSTREAM.md`, section 1: 219 words | Its two files were extracted from the page, compiled and run on all three versions |
| 4: 9033, 9034, 8974, 3753 | Report, section 7; note, section 2 | |

## Decisions, and what was rejected

**The path is built in the program's own mode.** Agda allows `primGlue` in erased definitions under `--erased-cubical`, so no module in full Cubical mode is needed. CAF1 had two.

**`Unbox` stays a module of its own.** The override can then change exactly one module, and the control doesn't depend on the faulty clause, so it still runs under `-W error`. The comment joins the proof modules, because two files are easier to paste than four.

**A shell script, not CAF2's tools.** A reader outside the project needs only Agda and GHC. It compares a whole table and doesn't grade compilers.

**The controls are checked apart from the table.** Otherwise a broken printer and a fixed compiler would give the same exit code.

**No test that runs the program is proposed upstream.** Once the clause is refused the program can't be compiled.

## Left open

- Tim's decision about the comment, and a person's reading of the live issue before it is sent.
- A one-line correction of `REPORT-CAF1.md`, section 5 (issue 8974 already has a full contradiction). That file isn't this step's.
