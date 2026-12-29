# Report: step REP154 (weights that aren't whole)

29 December 2026 · Claude for Timothy Barbour · Brief REP154 of the work packages after #1314 (`TASK-LEAN-AFTER-1314.md`, #1379) · Base `5a3df3da925f27308e7ec899c02aec2e32423e3e` (`main` with #1375) · Lean 4.36.0 · Modules `Cleap/Bridge/REP154Carry.lean`, `Cleap/Bridge/REP154Parts.lean` · Tests `Cleap/Tests/REP154Six.lean` · Programs `scripts/rep154/` · Trace [REP154](../trace/REP154.md)

## 1. Answer

**Yes. All 85 candidates of step REP143 are settled.** For pieces of any length, nine tests are enough there. The theorem is `enough_parts`, and the kernel has checked its condition for each of the 85.

| Environments with six runs, all with one value | Step REP143 | Now |
| --- | --- | --- |
| proved for pieces of any length | 6,771 | **6,856** |
| open | 243 | **158** |
| all | 7,014 | 7,014 |

**Axioms:** `propext` and `Quot.sound` at most. No rational numbers are used, because the lemmas for core `Rat` use the axiom of choice.

The 158 are open. That is no evidence for a pair that needs the tenth test. REPORT-REP143 has a bounded search for them, up to 5 tosses on a way, which found none. Outside the proved kinds the ten tests of step REP70 stay.

## 2. How fractions work without rational numbers

A weight is a pair `x/m`, `y/m` of whole numbers (`Frac`). Trees have ways of different lengths, so their weights have different powers of `m` below the line.

**A common power.** `fsum q f N t` is the weighted sum over the tree `t`, times `m ^ N`. It is right if `N` is at least the depth of `t`. A leaf at depth `k` counts with `m ^ (N - k)`, and so ends at different depths can be compared. The pieces have one power `N`, which is large enough for both of them. The trees of the environment have another one, `n`, which the condition checks. In each product the powers add up.

**The equations need no second proof.** Steps REP122 and REP132 prove them for all whole weights. The theorem `carry` takes them over to fractions:

1. For any number `T`, let `p = m * T + 1`. The whole weight `X = x * (1 + T * (m - 1))` has `m * X = x` up to multiples of `p`.
2. So `m ^ N` times the sum with whole weights is the sum with fractions, up to multiples of `p` (`near_sum`).
3. Thus the equation holds for fractions up to multiples of `p`. Two numbers that agree like this for arbitrarily large `p` are equal (`near_eq`).

This works for equations and not for inequalities. The inequalities that are needed have proofs of their own (`early_le`, `early_pos`), or the condition checks them.

## 3. The condition

`Parted` is a condition on the environment alone, for any number of runs with one value. Its cases are those of step REP132:

| Case | Condition | What changed |
| --- | --- | --- |
| the piece that goes on ends elsewhere, and knows `x₂` there | `Bar` | the weight `1` of an end is now `O = m ^ n` |
| the piece that ends goes on elsewhere, where the other one ends | `Back` | new: the first equation alone refutes it, with a lower and an upper bound |
| only one piece ends at the start | `Lone₃` | `O` in place of `1`. The polynomials of step REP132 aren't needed: a small fraction does the same |
| both pieces end at the start | `Twin₃`, or `SameTree` | `O` in place of `1` |

`Straight` says that `x₁` may as well be read after `x₂`. It compares two trees, because `carry` needs the equations for all whole weights at once.

`Mostly` joins this condition with step REP132's `Most`. The new condition alone doesn't replace the old one. With 361 pairs of fractions it settles 3,263 of the 3,277 environments that need whole weights.

Two trees can also be excluded for a reason other than their weights. `Excluded` says what such a reason has to prove, and `SameTree` is the one of step REP132 (`same_ends`). Brief REP155 can add its own without a second proof of the rest.

## 4. Coverage

`scripts/rep154/parts.py` looks for the weights. It shares no code with Lean. It tries 625 pairs of fractions.

* 64 of the 85 need one pair of weights, 16 need two and 5 need three.
* `parts`, the example of step REP143, is settled by `3` and `1/3`.
* `scripts/rep154/Kernel.lean` gives the kernel a proof of `Mostly` for each of the 85 lines. All were accepted, with `propext` and `Quot.sound` only, in under two minutes. The list of weights isn't trusted and isn't stored. In a trial the kernel refused a line for `trees`, and the program refused a line that came twice.
* A finer set of 9,801 pairs settles none of the other 158. This is a failed search and no proof.

## 5. Examples and controls

* `parts_same`, `parts_thrice`: a piece with tosses before, between and after its reads, and an importing client that runs it three times. `three_same`: an environment with three pairs of weights.
* `parts_apart`: a pair that `y12` and `yy` tell apart in `parts`. So the nine tests do see a difference there.
* `rounded`: the same numerators as whole weights are refused. `wrong_certificate`: weights for one environment are refused for another, and two of the three pairs aren't enough. `no_zero`: no side and no denominator may be zero.
* `still_open`: `trees` and `last` are not settled with these weights.

## 6. First unmet obligation

What is left of the 158, by the case that no pair of fractions refutes:

| Case | Environments |
| --- | --- |
| **only one piece ends at the start** | **70** |
| both end there, and two different trees with the same ways go on | 65 |
| both end there, and the same tree goes on for both | 9 |
| several of these | 11 |
| the piece that goes on ends elsewhere, or the other way round | 3 |

**This corrects REPORT-REP143**, which gave the two different trees as the reason for what is left. They are the only reason in 65 environments. In 70 others only one piece ends at the start, and no comparison of two trees helps there.

`same_parts` and `twin_alike` say why fractions don't tell the two trees of `trees` apart: they weigh the same with all fractions, and then the equations have a solution wherever the trees weigh less than the runs of `x₂`, and not less than one end.

The next step is a comparison of places instead of counts, for two different trees (brief REP155).

I recommend no change to a procedure, command or default.

## 7. Limits

* Two fields of one bit, and a piece that gives a bit. All runs of `x₂` show one value.
* The limits of the 7,014 environments are those of step REP143. The theorem itself has no bound on runs or lengths.
* One weight for each side of a choice, wherever it is.
* **Trust.** As in steps REP18 to REP143: the theorems are about C6's source language and its translation, not about CLeaP's generator (REPORT-C6).

## 8. Checks and reproduction

On the base above, all with success: `lake build --wfail`, `lake build --no-build --wfail`, `lake test`, `lake exe coverage`, `lake exe inventory`, the scripts `check-{owner-imports,source-deps,forbidden,guard-order,classical,compat,trace}.sh`, `gen-e3-company.py --check`, `import-bounds.py` and `value_readers.py`. The self-tests are left to CI.

```text
lake build Cleap.Tests.REP154Six
python3 scripts/rep154/parts.py --open --certificates /tmp/parts.txt      five minutes on four cores
REP154_PARTS=/tmp/parts.txt lake env lean scripts/rep154/Kernel.lean      two minutes
```

**Shared files changed:** none. The modules are registered as examples by files of their own. No declaration is generated, so there are no pins. No production, CI, command or policy change.
