# Step CA1: a pilot of KiCS in Cubical Agda (23 December)

Source: `doc/TASK-CA1.md`, `doc/STREAMS.md` (Tim, PR 370). Report `doc/reports/REPORT-CA1.md`. All code is under `agda/`. Nothing in the Lean build changed.

| Part | Requirement | Verified by |
| --- | --- | --- |
| `agda/toolchain.nix` | Brief, "Compare two routes": versions pinned, clean environment | `check.sh` enters it and nothing else |
| `Kics.Source`: `_⁇_`, `failure`, `share`, opaque where the host's equation would be false | L11 | `Kics.Sharing` |
| `Kics.Lift`: `liftData`, `liftFun`, typed refusals, `shown` | Brief 1; L3, L5, L6, L9 | The host's own checks; `expected/generated.txt`; `test/refused/` |
| `Copies`, `firstCopy`, `reaches`: refusal of a copied choice | Brief 2; L5 | `LetShared`, `CopyUnderBinder`, `CopyWithBinder`, `CopyBesideFresh`, `CopyInsideFresh`, `FreshVariable`; accepted: `differentBinders`; `let-goes-wrong` shows the fault it prevents |
| `Kics.Runtime`: `Derivation`, `search`, `sound`, `complete` | Brief 3; L13 | Agda |
| `Verdict`, `NoAnswer`, `absence` | Brief 3; L19: a cut never establishes absence | `CutIsNotAbsence`, `failed-sum-absent`, `coin-has-answer` |
| `Kics.Tests` | Contract, by normalisation | `refl` |
| `driver/Main.agda`, `expected/answers.txt` | Contract, by compiled execution | `check.sh`, in two modes |
| `Univalence.Selection` | Brief 4 | Agda; `Transport`, `CompileUnivalence`, `CoreImportsCubical` |
| `scripts/check.sh`, route step | Both routes, the same experiment | One text, one option apart; the expected refusal to compile is itself checked |

The script was tried on four faults put in by hand: a warning in a source file, a wrong expected answer, a fixture made acceptable and a fixture with another reason. It failed on each, for the right reason.

## Decisions, and what was rejected

**One text for all routes.** Two copies of the core would have drifted apart, and a difference between the routes could then have come from the copies.

**Sharing by a constant.** Agda's `let` was rejected because reflection can't see it; `with` because it names an auxiliary function and drags matching in; a source-text front end because the pilot asks about reflection.

**Refuse copies by default.** Accepting them silently gives wrong answers for `let`. Always treating them as shared gives wrong answers for `coin + coin`. The two can't be told apart, so the writer decides. The test compares free variables counted from the outside and variables bound inside the copy counted from the inside (corrected after `doc/REVIEW-CA0-CA1.md`), so a copy moved under a binder is recognised. The writer decides at one occurrence, with `fresh`, and not for a whole declaration: a waiver on the declaration would also have covered a binding lost later. Any doubt about whether a call can choose leads to a refusal.

**Lifting is a pure function** from what was read to a refusal or clauses. Only reading, defining and printing act. What was lifted before is an argument and not a hidden table.

**No fuel in lifted functions.** Without unknowns every lifted value is finite, so structural recursion carries over and only the search needs a budget.

**A verdict with proofs** and not a flag, so that a client can't forget to look at the flag.

**Derivations by recursion on the tree** and not as an indexed family, since matching on such families doesn't compute under transport in Cubical Agda.

**The layout is CA0's.** Its pin, library file and check script stay, and the script grew the routes and a line `-- because:` for a fixture whose error name alone says too little.

## Dead ends

- `_?_` is not a legal name in Agda, hence `_⁇_`.
- `-W error` makes Agda check the whole cubical library again, when given on the command line, which takes a minute. In the library file it doesn't.
- A refusal that carried a term couldn't always be printed, since the term had left its scope. Refusals carry names and descriptions.

## Left open

Independent source semantics, a proof that identities are disjoint, correspondence of source and target, unknowns and narrowing, and polymorphic types. The later steps in `doc/STREAMS.md` are proposals and not commissioned.
