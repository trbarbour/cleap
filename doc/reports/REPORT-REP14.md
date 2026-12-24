# Report: step REP14 (does inserting a closed program at a use agree with binding its code first?)

24 December 2026 · Claude for Timothy Barbour · Brief `doc/TASK-LEAN-PARALLEL-478.md`, REP14 · Started from `b3d2053` · New modules `Cleap/Bridge/REP14Subst.lean`, `REP14Insert.lean` · Tests `Cleap/Tests/REP14Cases.lean` · Trace `doc/trace/REP14.md`

## 1. Answer

**Yes, in the language of step C6.** `let code x := e; t` and `t` with `e` itself at each use of `x` have the same outcome at every list of alternatives (`inst_agree`). The outcome is the value, the events in order with their places, the alternatives left, or the place where the run waits. `t` can use `x` any number of times, below any binders, in a branch that isn't taken, and inside other named code.

**So step REP5's theorem now covers a hole at any depth** (`places_iff`). Two closed programs agree under REP5's tests iff one can replace the other at every place of every closed program. For a pair of bits these are the four tests (`places_bits`).

**The boundary is the piece, not the place.** The piece must be closed. Two pieces that read a name of the context can agree when each is closed by that name's binding, and differ in a larger program below it (`open_pieces`).

**Only the numbers of the choices change.** In the translation, an inserted copy gets other identities than named code, and so do choices beside it. Places, events and values don't change (`numbers_shift`, `inst_target`).

**Axioms.** `propext` and `Quot.sound`, pinned for the headline theorems.

## 2. Definitions

| Notion | Definition | Runs | Text |
| --- | --- | --- | --- |
| **One syntactic hole** | `Place`: a closed program with one hole, at any depth. `C.plug e` puts `e` there | none, one or many: it can be in a skipped branch or in named code | one copy |
| **References to named code** | uses `call x` in `t`, for `let code x := e; t` | one for each use that is demanded | one copy, named |
| **Insertion** | `inst t e`: `e` at each use of `x` | the same | one copy for each use |
| **Uses of a shared value** | uses `var x` in `t`, for `let x := e; t` | at most one in all | one copy |

**Weakening and substitution** (`Cleap/Bridge/REP14Subst.lean`). `rename` changes the names of a program, and `subst` puts a name or a program for each name. The types say that only a name of code can become a program: a shared name stands for a cell. Below a binder, a program that is put in is renamed past it (`Sub.lift`), so no name is captured. `moved` shows the text of an example, and `captured` shows that the text with the name captured is a different program.

**Labels and supply.** A label is part of the text, so each copy writes the labels of the original. An insertion with a new label doesn't agree (`relabelled`). The evaluator has no supply: it numbers cells by the length of the heap. The translation numbers choices, and section 5 compares the numbers.

## 3. The proof

**The evaluator equation** (`eval_inst`), for every environment, every state and every open or closed `e`:

```text
eval (f + 1) (let code x := e; t) ρ s   and   eval g (inst t e) ρ s'      for f ≤ g and s, s' alike
```

If the first has a result, the second has the same: the same constructor or the same waiting place, the same alternatives left, the same events, and a heap with the same cells.

1. **A call makes no cell.** So both runs make the same cells, in the same order and at the same numbers. No renaming of the heap is needed. Only the texts in the cells that haven't run yet differ.
2. **`Like` relates two texts with their environments.** The right one comes from the left one by a substitution. Shared names have the same cells. Code that stays named is alike, and code that was replaced is alike to what replaced it. That is an inductive relation, so code whose environment has more code is covered.
3. **The evaluators go step by step** (`eval_like`), by induction on the fuel. At a call the left side spends one step more, so the right side never needs more fuel. No run is stuck with the fuel that a program gives itself (step C6), and more fuel changes nothing, since a program is alike to itself (`Like.refl`).

The proof uses the evaluator only. It doesn't assume anything about site numbers, so it doesn't touch REP12's question.

**Below a binding with names.** `inst_agree_below` states the agreement for `let y := d; let code x := e; t`, where `e` reads `y`. For open pieces at other places, `eval_inst` gives each step, but there is no closed theorem for every place.

## 4. The cases

`Cleap/Tests/REP14Cases.lean`. Each agreement is an instance of the theorem, and the outcomes are computed apart from it.

| Case | What is shown | Declaration |
| --- | --- | --- |
| One use below an unrelated binding with a choice of its own | a run to the end, one with an unused suffix, one that waits at the inserted choice | `beside`, `beside_runs` |
| Two uses, two coins at one place | each use tosses its own coin; the events have one place twice | `two_runs` |
| The surrounding choice at the piece's own place | still agree | `one_place` |
| A shared coin read twice inside the piece | tossed once in each copy | `shared_inside` |
| A skipped invocation | no event, and its alternative is left | `skipped` |
| Shadowing | the piece moves past the inner binder | `moved`, `shadow_agree`, `captured` |
| Sharing for code | `let x := coin; (x, x)` and `(coin, coin)` differ at `true, false` | `share_fails` |
| **One hole in the text, two runs** | `let code f := □; (f, f)`: sharing the value in front fails here too | `share_fails_one_hole` |
| One hole in a shared binding | one run, two uses | `in_shared` |

So a single syntactic hole doesn't make sharing safe. What matters is how often the hole runs.

## 5. The numbers of the choices

`(□, coin 9)` with the piece `coin 1 then coin 2`, at the alternatives `true, false, true` (`numbers_shift`):

| Choice | Place | Named code | Inserted |
| --- | --- | --- | --- |
| first of the piece | 1 | `[0, 0]` | `[0]` |
| second of the piece | 2 | `[2, 0]` | `[2]` |
| beside the piece | 9 | `[1]` | `[3]` |

Named code numbers its choices from 0 below the number of the use. A copy is numbered with its surroundings. So the choice **beside** the piece moves too, although nothing about it was changed.

**What survives**, without any renaming between the two (`inst_target`): the readings of the two translated programs have the same value, the same alternatives left, and decisions at the same places in the same order, or wait at the same place. This compares each identity through the places of its own program. A decision map of one program must not be used for the other.

## 6. The context theorem

`places_iff`: `Tested e e' ↔ ∀ C, Agree (C.plug e) (C.plug e')`.

**The grammar.** `e` and `e'` are closed programs of C6 of one type, bits or nested pairs. `C` is a closed program of any type with one hole, which can be:

* in either alternative of a choice, a condition, either branch of an `if`, a field, under a projection;
* in the value of a shared binding, or in named code;
* below the binder of a shared value or of a name of code, to any depth.

Several holes with one program are `inst_clients`. For different programs, replace one at a time.

**From right to left** the tests themselves are places: the hole in a shared binding in front of the test.

**Outside**: a piece with free names. `open_pieces` gives two: `x` and `coin 1` agree in `let x := coin 1; □`, but not in `let x := coin 1; (x, □)`. A theorem for open pieces needs tests that also read the context.

## 7. What isn't proved

* A context theorem for open pieces, and `inst_agree` for open code at every depth.
* When a shared value may replace named code. REP5's `agree_shared` covers clients that use the value once.
* Any correspondence of identities between the two forms. That is REP12's question.
* The constructor test of step REP9, recursion, unknowns, failure, generated programs, search order and node budget.

**Differences from the brief.** The evaluator equation holds for open code too, and the theorem for any number of uses came with the first use, since the relation doesn't count them.

## 8. Acceptance

| Item | Declaration or test | Trusted besides the kernel |
| --- | --- | --- |
| 1. Weakening, substitution, supply, labels, the three notions | `rename`, `subst`, `weak`, `inst`, `Place`; section 2 | the reading of `inst` as the insertion that is meant |
| 2. One use, second use, ignored branch | `eval_inst`, `inst_agree`, `inst_agree_below` | the evaluator of C6 and `outcome` as what is observed |
| 3. The cases, sharing, identities | section 4; `numbers_shift`, `inst_target` | the places written in the examples |
| 4. A hole below a binder | `places_iff`, `places_bits`; `open_pieces` | nothing more |

No random or exhaustive search was run, since the claim is proved for all programs. The computed cases check that the definitions mean what is intended.

## 9. Commands and outcomes

Lean 4.36.0, four cores, 24 December, on `b3d2053` plus this step.

| Command | Outcome |
| --- | --- |
| `LEAN_ABORT_ON_PANIC=1 lake build --wfail` | passed, 1930 jobs, no warning |
| `lake build --no-build --wfail` | passed |
| `lake test` | passed: 38,439 declarations, no violations |
| `lake exe coverage` | passed: 37,527 pairs in 799 modules, 613 pin files agree. This step adds none |
| `lake exe inventory` | passed: 860 modules, no excepted edge |
| `scripts/check-owner-imports.sh`, `check-source-deps.sh`, `check-forbidden.sh`, `check-guard-order.sh`, `check-classical.sh`, `check-compat.sh`, `check-trace.sh` | passed |
| `python3 scripts/gen-e3-company.py --check` | passed |
| `scripts/test-checks.sh a`, `b`, `c` | passed (11, 10 and 7 files) |

Left to CI: the self-tests of the integration scripts and `mypy`. This step doesn't change those scripts.
