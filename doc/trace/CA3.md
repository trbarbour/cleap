# Step CA3: source terms, names and observers from the declarations (23 December)

Source: `doc/REVIEW-CA2.md`, section 2, and the brief `doc/TASK-CA3.md`, after Tim's request of 23 December to plan the next tasks and proceed. Report `doc/reports/REPORT-CA3.md`. All code is under `agda/`. Nothing in the Lean build changed.

| Part | Requirement | Verified by |
| --- | --- | --- |
| `Link.Statement`: `Agrees`, `AgreesFor`, `Preserves`, `agrees-by` | CA3.0; L17, L18 | Agda; proved for thirteen closed programs in `Agreement` |
| `Link.Reify`: the fragment, `reifyClauses` | CA3.1, A1 to A5; L15 | `Agreement`: terms equal to the handwritten ones; refused: `IndependentCalls`, `Accumulator`, `SwappedRecursion`, `MatchOnPair` |
| `Link.Certify`: `certify`, `check`, `links` | CA3.2, A6 to A8; L24 | Refused: `WrongTarget`, `WrongMeaning`, `ChangedBody`, `MissingEntry`, `SecondEntry`, `SharedTarget`, `CopiesAccepted`, `CopyCertified`; `twice-wrong` in `Link.Faults` |
| `Link.Certify`: `certifyType`, generated observers | CA3.3, A9 | `judge` in `Link.Faults`; refused: `WrongObserver`, `TypeWithTwo` |
| `Meaning.Unfold` | A5: the one allowed difference | `refl` in `Agreement` |
| `check.sh`: `independent` | CA3.4, A10; L15 | A copy with an indirect import, refused by its path in each run |
| Source terms and associations, printed | T1, T7 | `expected/generated.txt` |

`Kics.Examples` now generates everything through `certify`. The text of the 22 declarations it generated before is unchanged.

## Decisions, and what was rejected

**A registry that is checked again before each use.** Hiding its constructor was the alternative. Reflection can get around that, and it would show neither a changed body nor a wrong name inside the registry. Computing an entry again costs 0.01 s.

**Clauses are compared with their variables numbered as the patterns bind them**, since the host reorders the variables of a clause.

**The statement for a declaration takes its names from the registry**, so that a term and a program can't be paired wrongly in the statement itself.

**At most one recursive call in a clause, also across the branches of a choice.** A rule by paths would accept more, and no example needs it.

**No pair elimination in the source language.** The generator can lift it. The brief leaves the language as it is.

## Left open

The theorem, which needs a lifting of source terms that is a function (CA4). A fault that the generator would make twice, and that no example shows (CA4). Unknowns and narrowing.
