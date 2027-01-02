# Report: step REP211 (a recursive text that opens unknown pairs)

1 January 2027 · Claude for Timothy Barbour · Brief REP211 of the work packages after #1635 (`TASK-LEAN-AFTER-1635.md`, #1702) · Base `b89a8f2a82032568907d006db9ce221a1d32dafa` (`main` with #1700), which has [REP178](REPORT-REP178.md), [REP190](REPORT-REP190.md) and [REP200](REPORT-REP200.md) · Lean 4.36.0 · New modules `Cleap/Bridge/REP211Pairs.lean` and `REP211Read.lean` · Test `Cleap/Tests/REP211Client.lean`, with its queries in `REP211Queries.lean` · Trace [REP211](../trace/REP211.md)

## 1. Answer

**`pairUnknown` has a text now, and its program is that text** at every fuel and place, for all trees as inputs (`unknown_follows`). Step REP200 refused it.

```lean
@[logic] def pairUnknown (n : N) (b : Bool) : Bool :=
  match n with
  | .zero => b
  | .succ k => let p : Bool × Bool := free; (branch p &> pairUnknown k b)
```

`pairs% pairUnknown` reads the text and `pairs_agreement% pairUnknown` proves the agreement. What the definition means is a theorem too (`unknown_mean`): each step asks for a pair of two `true`, and then the bit is the answer.

With enough fuel the program says just that, for a number that is there (`all_known`) and for an unknown number and bit (`all_unknown`). With less it says that or is cut.

**Axioms.** `propext` and `Quot.sound` at most, pinned. The generator is unchanged.

## 2. What is new in the text

Step REP190's text has bits as variables. This one has variables of any type made of bits and pairs, and two rules more.

* **`draw`** gives an unknown a name. It takes one label for the whole pair and no fuel.
* **`split`** opens a pair. If it is unknown, this takes one unit, and the components are the places `arg 0` and `arg 1` of it.

A called definition is put in at the place of its call by `placed`. A pair that is written out in the call is opened there at once, as in step REP200. An unknown one stays a variable, and **each call that matches on it opens it again**, with the same draw.

A text runs to the generator's own terms here. So the agreement is an equation between programs.

## 3. What opening costs

| Definition | Cost of a step | Fuel for the unknown numbers 0, 1, 2 |
| --- | ---: | --- |
| `pairDeep`, pair written out with an unknown bit | 2 | 1, 3, 4 |
| `pairUnknown`, unknown pair, both components matched | 3 | 1, 4, 5 |
| `onlyFirst`, one component, no match on it | 1 | 1, 2, 3 |
| `bothOf`, two calls, one for each component | 1 | 1, 2, 3 |
| `nestedPair`, an unknown pair in an unknown pair | 3 | 1, 4, 5 |
| `halfKnown`, the same with the outer pair written out | 2 | 1, 3, 4 |

**An unknown pair costs one unit more than one that is written out.** Each recursive call on an unknown number costs one unit for its constructor. Its matches have what is left, so the costs of the steps don't add up: `found (d + 1)` is one more than the larger of the step's cost and `found d`. Two calls on the same pair don't add up either, since each has all the fuel of its caller.

**One unit less cuts** in each case (`one_short`): checked for the numbers 0 to 2, there and unknown, with the draws `true`. For the other fuels:

* `apart_short` has the fuel for the number apart from that of the matches. The number 1 needs two opened constructors and three units, and is cut with one less of either.
* `caller_short` is for a joined match and its caller, on an unknown pair. With a `let` in the branch (`twiceLet`), the match needs 2 units and its caller 1.

## 4. Controls

* **A component that isn't used isn't asked for** (`unused`). `onlyFirst` gives `true` also where the second component is no bit at all, and fails where the first one isn't. For `onlyLast` it is the other way round.
* **A component used twice is one draw.** `clashing` asks that the first component is `true` and `false`. It means a failure for every assignment (`one_draw`), and the program never has an answer for a number above 0 (`clash_fails`). With two pairs there is one (`two_draws`).
* **Labels and components in the wrong order** are refused, and the program isn't that text (`order_matters`).
* What step REP200 reads is read here too, with the same costs in the four definitions compared (`same_costs`).
* A refusal leaves no declaration behind (`nothing_stays`).

## 5. What is open

**First unmet obligation:** a match on the pair in the recursive definition itself, as in `let p := free; (match p with | (c, _) => c) &> …`. The reader names and refuses it (`opensItself`). The text has the rule, but the reader has no proof rule for that match. A name for a pair that is written out is refused too (`namedPair`).

Step REP201's counts are for texts on bits. To count paths with unknown pairs, its path lemmas are needed for `draw` and `split`.

I propose no change to the library, and there is no decision for Tim. `REP211Read.lean` is a copy of step REP200's reader with the new cases, since this step leaves that module alone. If pairs are wanted for good, the two can be joined.

## 6. Checks and reproduction

On the base above, all with success: `lake build --wfail` (4,370 jobs), `lake build --no-build --wfail`, `lake test` (rule R9 checked 122,218 declarations), `lake exe coverage`, `lake exe inventory`, the scripts `check-{owner-imports,source-deps,forbidden,guard-order,classical,compat,trace}.sh`, `gen-e3-company.py --check`, `import-bounds.py` and `value_readers.py`. The self-tests are left to CI. No proof of the test takes one second in the kernel.

```sh
lake build Cleap.Tests.REP211Client      # about 15 s after its imports
```

The modules are registered as examples, by their own entry files. No library module, command, setting or CI file changed.
