# Report: step CA25L (two general denominations)

26 December 2026 · Claude for Timothy Barbour · Brief: CA25L in `doc/TASK-AGDA-CA25.md` (PR 927) · Builds on [CA13D](REPORT-CA13D.md) and [CA24G](REPORT-CA24G.md) · Trace [`doc/trace/CA25L.md`](../trace/CA25L.md) · Base `a5558f9c4fc1f028983c2952829f9404ea8a0f84` · Sources [`agda/clients/CA25L/`](../../agda/clients/CA25L), [`agda/test/refused/CA25L/`](../../agda/test/refused/CA25L), [`agda/ca25l/`](../../agda/ca25l)

## 1. Answer

**The review's price direction holds for all positive coefficients.** The query is `a·x + d·y = t`, with `x` up to `b` and `y` up to `c`, and `x` is drawn first with CA13D's `draw`. Take its solutions in the order of the search, the most `x` first.

| Coefficients | Price along the line | A cut search has found | Theorem |
| --- | --- | --- | --- |
| `a < d`: the smaller first | never falls | the **front** of the line | `Direction.rises`, `Right.small-first-line` |
| `a > d`: the larger first | never rises | the **end** of the line | `Direction.falls`, `Right.large-first-line` |
| `a = d` | it can do both | possibly both ends and nothing between | `Special.equal-request`, `Controls.equal-hole` |

This holds for every target, both bounds and every fuel, with order, multiplicity and status. The status is `exhausted` exactly if `b + c` is at most the fuel, whatever the coefficients are.

**All bounded solutions are listed directly,** at most `d` tests for the step, at most `d` for the first solution, and then one step for each solution (`Enumerate.line₂`). The proof covers coefficients with a common divisor, and computes no divisor.

**"Never falls" can't be made strict.** 9 with coins of 2 and 3 and bounds of 3 is paid by (3, 1) and by (0, 3), and both cost 4.

## 2. Why

**The price** is `b - x` for the first draw, `c - y` for the second, and 1 for each number that isn't 0. Take two solutions, the second with `k` less `x` and `j` more `y`. Then `k·a = j·d`.

- If `a < d` and `k > 0`, then `j < k`. So the first two parts grow by `k - j`, at least 1.
- The signs can take back 1 at most: `y` doesn't become 0 as it grows, and `x` may.
- So the price doesn't fall. The case `a > d` is the same with the two draws exchanged.

**No gcd is needed,** since the argument is for any two solutions, and not for neighbours (`Direction.apart`).

**A tie** needs `k - j = 1`, `x` reaching 0, and `y` above 0 already. The first two follow from the argument above. That such neighbours differ by coefficients whose distance is their gcd is the review's formula, and is not proved here.

## 3. The enumeration

The step in `x` is the least `k > 0` for which `d` divides `k·a`. `k = d` always does, so at most `d - 1` tests find it (`least-from`). For 4 and 6 it is 3.

The first solution is looked for among that many numbers, from `min(b, t / a)` down (`look`). If none of them can be completed, no smaller number can: it could be moved up by whole steps into that range (`Right.up`).

From there each step takes `k` from `x` and gives `k·a / d` to `y`, until `x` is too small or `y` passes `c`. **No solution lies between two steps,** because the difference of two solutions is a `k` that `d` divides, and the step is the least one (`Right.go-from`).

| Statement | Where |
| --- | --- |
| Sound, complete, in order and so without repetition | `Right.line₂-lists` |
| Any other list with these properties is the same list | `Draws.one-list` |
| The search's answers are the affordable part of it, for all coefficients | `Draws.by-price`, `Right.any-worths` |

## 4. Special cases

- **`a = 1`.** The request is CA13D's `request` (`Special.unit-request`), and the line is CA24G's (`unit-line`). CA24G's front theorem follows for `d ≥ 2` (`unit-front`).
- **`a = d`.** If `t = r·a`, the request is CA13D's for `x + y = r` (`equal-request`), at every fuel. That is the query CA24H treats. CA24H isn't on the base, so no code of it is used. If `a` doesn't divide `t`, there is no solution (`equal-none`).

## 5. Cases

All by `refl` in `Controls`.

| `a`, `d`; `t`, `b`, `c` | Line | Shows |
| --- | --- | --- |
| 2, 3; 12, 6, 4 | (6, 0), (3, 2), (0, 4) at 5, 7, 7 | front at fuel 6 |
| 3, 2; 12, 4, 6 | (4, 0), (2, 3), (0, 6) at 7, 7, 5 | end at fuel 6 |
| 4, 6; 24, 9, 9 | (6, 0), (3, 2), (0, 4) | a common divisor |
| 4, 6; 25, 9, 9 | none | the divisor doesn't divide the target |
| 2, 6 and 6, 2; 14, 9, 9 | three each | one coefficient divides the other |
| 2, 3; 0, 5, 5 | (0, 0) | nothing owed |
| 2, 3; 1, 5, 5 | none | no solution at all |
| 2, 3; 12, 2, 3 | none | both bounds exclude all of them |
| 7, 11; 1000003, 1000000, 100 | 15, from (142856, 1) | large numbers, evaluated by the type checker |

| Faulty rule | Refuted by | Passes for |
| --- | --- | --- |
| The price rises strictly | `not-strict`; refused `StrictRise` | 15 with 2 and 3: 5, 6 |
| With equal coefficients it doesn't fall, or doesn't rise | `not-rising`, `not-falling`: 4 with 2 and 2 at 3, 4, 3 | |
| The front, if the larger comes first | `front-wrong` | `front-same`, the smaller first |
| The step is `d` | refused `EveryMultiple`: 4 and 6 | coefficients without a common divisor |

## 6. Limits

- The coefficients are above 0 by construction (`e + 1` and `m + 1`). With a 0 the line isn't finite in the same way, and nothing is said of it.
- `request₂` is built from the landed `draw` and `matching`, as CA13D's own `request` is. No generated query with two coefficients above 1 has landed, so there is none to connect it to. For `a = 1` CA24G connects it to the generated `change`.
- Nothing was compiled or timed. The brief asks for none.

## 7. Recommendation

**Draw the smaller coin first if a client cuts the search and reads the front, or the larger if it wants the end.** With equal coins use the price filter. No decision of Tim's is needed for this step to land.

## 8. Reproducing this

- `agda/caf2/run.sh roots $(grep '^clients' agda/ca25l/roots.txt)`: all six core modules pass.
- `agda/scripts/check.sh` with `CLEAP_AGDA_BASE` set to the base commit. Its eight parts run in CI. Here only the audit, the six modules and the two refused files were run.
- Agda 2.8.0.2 from `agda/toolchain.nix`, unchanged. No holes, postulates or unresolved assumptions.
