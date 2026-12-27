# Report: step REP98 (two environments that share coins differently and look the same)

27 December 2026 · Claude for Timothy Barbour · Brief REP98 in `doc/TASK-LEAN-AFTER-976.md` (PR 1017) · Base `d4b040b4e08da41f331411834f5893cb8300a5ec`, which contains REP75 (#942) · Lean 4.36.0 · New module `Cleap/Bridge/REP98Pair.lean` · Tests `Cleap/Tests/REP98Shared.lean` · Trace [REP98](../trace/REP98.md)

## 1. Answer

**There are two such environments, and for the selected pieces they cost one order more together than each one alone.**

| Result | Status | In Lean |
| --- | --- | --- |
| A client that asks for the field `0` first sees the same in both, whatever the piece is. So does the one that asks for all four fields | proved for all pieces | `same_zero` |
| If the environment is known, **eight orders** are exactly enough | proved for the selected pieces | `eight_exact` |
| If it is one of the two, **nine orders** are exactly enough | proved for the selected pieces | `nine_exact` |
| Two known environments never need more than one order extra, if one order tells them apart | proved in general | `Tester.either_run`, `either_path` |

**No bound for all inputs changes.** The general bounds stay at 17 and 57. This is no eighteenth order, and it doesn't show that there is none.

**Axioms.** `propext` and `Quot.sound` at most, pinned.

## 2. The two environments

Both have the same field `0`: it looks at the coin `0`, and at the coin `1` if that one shows `true`. The fields `2` and `3` wait for coins of their own. The field `1` shows nothing in either environment.

* **First environment:** the field `1` looks at the coin `1`, and at the coin `0` only if the coin `1` shows `true`.
* **Second environment:** the field `1` always looks at both coins.

Once the coin `0` is known, the field `1` does the same in both (`read_same`). The field `0` always looks at that coin. So nobody who asks for the field `0` first can see which environment it is.

## 3. The pieces

There is one left piece, `left`. It chooses by coins between nine components, and a right piece changes any number of them. Two components go with each choice of the fields `2`, `3` before the result. The ninth one is `probe`. `comps_only` checks by evaluation, in both environments, in which of the 168 orders each change shows.

The left piece asks for the field `1` only after the field `0`. This matters. A piece that asks for the field `1` first shows the environment to every client (`asks_one`).

## 4. Every possible first field

An order can tell the environments apart only if the field `1` comes before the result without the field `0`, or if it comes after the result and the field `0` doesn't (`quiet`). These are 46 of the 168 orders. That each of the 46 really does was evaluated with `#eval`. The kernel checks one of them (`one_tells`), which is all that the proofs need.

| First field asked | Can the order tell the two apart? |
| --- | --- |
| none, the result alone | no |
| `0` | never |
| `1`, `2` or `3` | some orders can and some can't |

`first_fields` proves this table.

## 5. The decision tree, and why it is best possible

`tree` asks for the field `1` and then the result. The left tree shows which environment it is.

* **First environment:** this order was one of its eight, so seven are left. Total: 8.
* **Second environment:** this order was of no use, and all eight are left. Total: 9.

**No tester does better** (`nine_least`). Each order that can tell the two apart shows none of eight changes in the second environment (`wasted`), and these eight need an order each. A tester that asks no such order in the first environment needs a ninth order there, for `probe`.

## 6. What this says about an eighteenth order

If each of two known environments needs at most 16 orders, and one order tells them apart, then 17 are enough for the two. This holds however they share coins. So with a pair of this kind an eighteenth order needs a single environment that needs more than 16. The other ways are three or more environments, and environments that no order tells apart for the chosen left piece. This step settles none of these.

**A warning for further searches.** My first searches collected the needs of several left pieces, each of which looked the same in all environments on its own. That gave numbers far above 17, and they were wrong. The tester sees one left piece. A piece that chooses between several such pieces by a coin need not look the same any more. So a search has to fix the left piece first.

## 7. Controls

| Control | Result |
| --- | --- |
| The eight orders for one environment, used in the other (`swapped`) | miss a change, both ways |
| A piece that asks for the field `1` first (`asks_one`) | shows the environment to a client that asks for nothing |
| The field `1` and then `0` before the result (`one_zero`) | the two trees are the same, although the coins come in a different order |

## 8. Limits

* **The selected pieces only.** Eight and nine are the numbers for one left piece and the 512 right pieces made from it. For other pieces the eight orders may not be enough.
* **Four fields that are bits,** a result that is a bit, and the environments and pieces of [REP38](REPORT-REP38.md)'s model. A piece doesn't act on the value of a field.
* The 168 orders over the four labels, each asked as a whole.

## 9. Checks and reproduction

On the base above, all with success: `lake build --wfail`, `lake build --no-build --wfail`, `lake test`, `lake exe coverage`, `lake exe inventory`, the scripts `check-{owner-imports,source-deps,forbidden,guard-order,classical,compat,trace}.sh`, `gen-e3-company.py --check` and `value_readers.py`. The self-tests are left to CI.

```text
lake build Cleap.Tests.REP98Shared      # about a minute
```

**Shared files changed:** none. The two modules are registered as examples, by a file each in `Audit/examples/`. No production, CI, command or policy change.
