# Report: step REP200 (a reader for texts with two fuels)

31 December 2026 · Claude for Timothy Barbour · Brief REP200 of the work packages after #1570 (`TASK-LEAN-AFTER-1570.md`, #1635) · Base `d9903a84b871aaf2d4d1d959928b16f54725d6b1` (`main` with #1632), which has [REP167](REPORT-REP167.md), [REP178](REPORT-REP178.md) and [REP190](REPORT-REP190.md) · Lean 4.36.0 · New module `Cleap/Bridge/REP200Read.lean` · Tests `Cleap/Tests/REP200Client.lean`, with the queries in `REP200Queries.lean` · Trace [REP200](../trace/REP200.md)

## 1. Answer

**`callingDeep` now needs nothing written by hand.** `fuels% callingDeep` is step REP190's text, by `rfl` (`deep_read`). `fuels_agreement% callingDeep` is the proof that the generated program follows it, at every fuel and place, for all trees as inputs (`deep_follows`).

```lean
theorem deep_follows : Follows (m := 1) (fun n s x e => callingDeep.L n s x (e 0)) (fuels% callingDeep) :=
  fuels_agreement% callingDeep
```

The meaning for known and unknown numbers then comes from step REP190's theorems. `unknown` is such a use, for a definition that this step adds.

**Axioms.** `propext` and `Quot.sound` at most, pinned.

## 2. Which match has which fuel

| Match | Its branches have | Text |
| --- | --- | --- |
| In the recursive definition itself | the fuel of the definition, since they are handed to the match | `enter (test e (leave t) (leave f))` |
| On a parameter of a called definition | the rest of the fuel, one unit less for an unknown that was opened | step REP178's text, by its own reader |

The reader takes a called definition the second way if the generator gave it a body `f.G` of its own, or if it takes a pair. Otherwise it reads as step REP167 does. So the definitions of steps REP157 and REP167 have their older texts (`older`, six by `rfl`). `calling`, which `recursion_agreement%` refuses, has a proof now.

## 3. Pairs

Step REP190's text has bits only. `Text.placed` lets a called definition take pairs, if the call writes them out: `branch (b, pairDeep k b)`, also in one another. Opening such a pair takes no fuel, since nothing is unknown. So `pairDeep` has the same text as `callingDeep` (`pair_same`). `Text.placed_run` proves this for every text of step REP178.

**An unknown pair is refused.** `branch` needs three units for one, and two for a pair of two unknown bits (`unknown_pair`). Step REP190's text has no construct that could spend the third.

## 4. Controls

| Control | Result |
| --- | --- |
| Unknown bits, one fuel short (`one_short`) | Cut at every fuel below that of the text, right from there on: 2 for a number that is there, 3 and 4 for the unknown numbers 1 and 2. |
| A `let` in front of the called match (`pairLead`) | Another text, with a proof. It is refused as the text of `pairDeep`. |
| The components exchanged (`pairSwapped`) | Refused where the texts part, and wrong (`swapped_fails`). |
| Pairs in a pair, with a draw and a known bit (`pairThree`) | Text and proof. |
| Another called definition, another number of arguments | Refused. |
| Unknown pairs, a call or a number in the called definition, `=:=`, another recursion, no draw | Refused, with the construct in the message. |

**Nothing stays after a refusal** (`nothing_stays`). At first two matches stayed that Lean had declared for the proof, if a program caught the error. The reader now restores the state itself.

## 5. What is open

**First unmet obligation:** a construct for an unknown pair in the recursive text, with the unit of fuel that opening it takes. Then `pairUnknown` could be read.

A called definition of step REP178 can't call another one in a branch or draw (`callsOther`). A match on the number behind a `let` is refused by the generator itself, before any reader.

I propose no change to the library, and there is no decision for Tim.

## 6. Checks and reproduction

On the base above, all with success: `lake build --wfail` (4,232 jobs), `lake build --no-build --wfail`, `lake test` (rule R9 checked 119,730 declarations), `lake exe coverage`, `lake exe inventory`, the scripts `check-{owner-imports,source-deps,forbidden,guard-order,classical,compat,trace}.sh`, `gen-e3-company.py --check`, `import-bounds.py` and `value_readers.py`. The self-tests are left to CI.

```sh
lake build Cleap.Tests.REP200Client      # under a minute after its imports
```

The modules are registered as examples, by their own entry files. No library module, command, setting or CI file changed.
