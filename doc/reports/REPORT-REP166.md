# Report: step REP166 (read generated pairs)

29 December 2026 · Claude for Timothy Barbour · Brief REP166 of the work packages after #1379 (`TASK-LEAN-AFTER-1379.md`, #1440) · Base `792233c37b65f754441c27bf58c994f6867b4e09` (`main` with #1437), which has [REP156](REPORT-REP156.md) (#1383) · Lean 4.36.0 · New module `Cleap/Bridge/REP166Read.lean` · Tests `Cleap/Tests/REP166Queries.lean` and `Cleap/Tests/REP166Client.lean` · Trace [REP166](../trace/REP166.md)

## 1. Answer

**The typed text of a query with unknown pairs, and the proof that its generated program follows it, now come from the definition alone.** Step REP156 wrote both by hand.

* **`pairs% q`** reads the text. For all seven programs of step REP156 it is the text that was written by hand (`same_texts`, by `rfl`).
* **`pair_agreement% q`** gives the proof of `Follows q.L (pairs% q)`, for these seven and for six more programs. So all theorems of step REP156 apply: the failing paths, the two fuels, the intervals.
* **Counts agree** with plain functions of the unknowns, listed input by input, for twelve programs. The thirteenth, `wide`, has 2^19 inputs and step REP156's count.
* **What it can't read it names.** Eleven messages are pinned.

**A finding about step REP156.** Its report says that the generator's fuel 1 is enough for any query of its language. That holds for the terms `Query.run`, but not for every program one can write. If a match on a bit stands right below the match on its pair, the generator makes one match of the two, and that needs fuel 2 (`joined`, section 4). No theorem of step REP156 is wrong, since `Follows` is false for such a program (`joined_refused`). The new command refuses it with this reason.

**Axioms.** `propext` and `Quot.sound` at most, pinned. The reader isn't trusted: the kernel checks its proof.

## 2. How it reads

The reader goes through the definition as it was written (the skeleton that the lifter keeps). **`source%` can't be used**: it reads `match p with | (a, b) => …` as projections, so the match is gone, and the generator spends fuel at it.

A name stands for a place, a known bit, or a pair of those. The rules follow the generator:

| In the definition | In the text |
| --- | --- |
| `p.1`, `let a := p.1` | the projection of `p` |
| `match p with \| (a, b) => …` | a match on the pair. Inside it `p.1` is `a` |
| `match x with \| true => …` for a name `x` | a match on the bit. Inside it `x` is `true` |
| `match p.1 with \| true => …` | a match on the projection. `p.1` stays a projection |
| `a =:= b` | in this direction. A known bit goes to the right |

**Labels that leave nothing in the text.** An equality of two known bits has a label and no constraint. So have equalities behind a contradiction, and those in a branch that isn't taken. The next constraint then has a later label than the text would give it. `skip x m q` passes over `m` labels with `x =:= x`, which has no constraint and no effect (`skip_run`, `skip_eval`). In `seen` 3 labels are passed over, and later 1.

**The proof** follows the reading, with one rule for each construct, so nothing is searched. Eight rules are new, for the reversed equality, for known bits, and for pair matches with bits that aren't used, which the generator leaves out of its branches.

## 3. The tests

Each count is the same from the paths of the text and from a plain function.

| Query | What it tests | Inputs | `true`, `false`, failing |
| --- | --- | --- | --- |
| `reversed` | `true =:= p.1`, `p.2 =:= p.1` | 8 | 1, 0, 7 |
| `incompatible` | `p.1` is `true` and `false` | 8 | 0, 2, 6 |
| `seen` | a bit read by a match, then in equalities and a second match | 8 | 1, 0, 7 |
| `named` | a name for `p.1`, one pair opened twice | 16 | 2, 2, 12 |
| `built` | a place equal to itself, a pair `(x, c)` built and opened, `failed` | 8 | 1, 1, 6 |
| `unread` | the first, the second and no bit of a pair is used | 128 | 16, 16, 96 |

* **Fuels** (`fuel_rows`). The text of `built` has depth 6. The generator's fuel 1 agrees with the text on 4 of 8 inputs at the text's fuel 5, and on all 8 from 6 on. At the generator's fuel 0 and the text's 6 they agree nowhere.
* **Budgets** (`budget_rows`). `named` at fuel 1: with 5 nodes both intervals are 0 to 4, with 6 they are 0 to 2 and 2 to 4, with 7 they are exact. At fuel 0 the run says that a match was cut.

**Controls.** The program of `conflict` against the text of `exchanged`, and that of `clash` against that of `live`, are refused, and the message shows both sides at the first difference.

## 4. What is refused

| Definition | Message |
| --- | --- |
| the answer is `p.2` | the answer is an unknown bit |
| `true <\|> false` | a choice |
| an unknown below an equality | an unknown that isn't drawn at the start |
| `flip x` | a use of `flip` |
| an unknown of type `Bool × Bool × Bool` | neither a bit nor a pair of bits |
| a definition with parameters, or none at all | says so |
| `true =:= true` where every unknown is a pair | there is no unknown bit for `skip` |
| a match on a bit right below the match on its pair | one match that needs fuel 2 |

The last one is a control with a proof. At fuel 1 the program of `joined` is cut where its text has an answer, and at fuel 2 it isn't (`joined_fuels`).

## 5. What is not claimed

* The fragment is that of step REP156: bits and pairs of bits, all unknowns at the start, no calls.
* That the reader reads every query of the fragment isn't proved. Where it fails, it fails with a message.
* **First unmet obligation:** a term `Query.run` for joined matches, whose fuel is spent once for each level. Then the premise "fuel at least 1" becomes "fuel at least the number of joined levels".

I propose no change to the library.

## 6. Checks and reproduction

On the base above, all with success: `lake build --wfail` (3,796 jobs), `lake build --no-build --wfail`, `lake test` (rule R9 checked 110,909 declarations), `lake exe coverage`, `lake exe inventory`, the scripts `check-{owner-imports,source-deps,forbidden,guard-order,classical,compat,trace}.sh`, `gen-e3-company.py --check`, `import-bounds.py` and `value_readers.py`. The self-tests are left to CI.

```text
lake build Cleap.Tests.REP166Client
```

The test file is checked in about 8 seconds on this machine. The three modules are registered as examples, by their own entry files. The generated queries have pins of their own under `Audit/pins`. No library module, command, setting or CI file changed.
