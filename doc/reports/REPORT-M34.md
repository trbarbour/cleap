# Report: step M34 (certificates that split one unknown)

25 December 2026 · brief: `doc/TASK-LEAN-AFTER-588.md`, M34 (PR 625) · base: main e246aad5, Lean 4.36.0 · certificate: `Cleap/Bridge/M34Split.lean` · finder: `M34Find.lean` · tests: `M34Tests.lean` · measurement: `scripts/m34` · trace: `doc/trace/M34.md`

**Yes: one split certifies a request that step M30 leaves open.** For the stalled example of step M30 the split is `b ≤ 0` or `b ≥ 1`, and each side is excluded by a derivation that step M23's check accepts. The exclusion holds for the original term.

- **Splitting mostly finds solutions.** On 50,093 generated requests step M30 stops at 3,106. With up to 20 splits the finder gives a solution for 3,078 of them, an exclusion for 10, and stays open at 18.
- **One request without a solution is still open to the finder.** Z3 says that the other 17 have one.
- **No exclusion here is known to need a split.** The stalled example also has a derivation without one, in five lines, and so has the request that stays open. The split makes evidence easier to find.
- **It isn't step M25's box.** One example has an unknown without an upper bound. Lean proves that no box certificate exists for it, and one split settles it.
- **A finder that only splits can run for ever** on such unknowns, so it needs its budget.

No rule, table or default is changed.

## 1. The certificate

`Tree` is a derivation of step M23, or a split: the position of an unknown, a number `k`, and a tree for each side.

| Design choice | Instead of | Why |
| --- | --- | --- |
| The check builds the rows `y ≤ k` and `y ≥ k + 1` itself, from the parent and one `k` | rows written in the certificate | a gap between the sides can't be written down |
| There is no form for an open side | a third kind of leaf | an incomplete tree can't be passed as evidence |
| The new row goes after all others | in front | the guards keep their places at every depth |
| The leaves go to step M23's check as it is | a changed copy | nothing about sums and rounding is proved twice |

What is proved, for every system, tree and request:

| Theorem | Says |
| --- | --- |
| `sides_iff` | the solutions of the parent are those of the two sides together. The proof compares two numbers and needs no choice |
| `sides_apart` | no solution is on both sides |
| `check_split` | a split is accepted exactly if its position is an unknown and both sides are accepted |
| `check_sound` | an accepted tree leaves no solution |
| `guards_excl`, `value_excl` | so the term has no result, or not the requested one |

## 2. The finder

It asks step M30's finder first. If that stops, it takes the corner that the simplex method reaches with the rows alone, and splits the first unknown whose number there isn't whole, just below that number. Then the corner is on neither side. Each side is treated in the same way.

| Reply | Needs |
| --- | --- |
| `excluded`, with an accepted tree | both sides excluded (`join_excludes`) |
| `point`, with numbers that satisfy the rows | one side with a point, whatever became of the other |
| `stopped`, with the reason | anything else. **It says nothing about the request** |

The splits and the simplex steps have one budget each for the whole tree: 20 and 2,000.

## 3. The stalled example, and the limits

`3a + 4b ≥ 8`, `3a + 2b ≤ 7` and `3b + 2 ≤ 5a`:

| Evidence | Splits | Lines | Rows used |
| --- | ---: | ---: | ---: |
| `b ≤ 0`, or `b ≥ 1` and then `a ≤ 1` (found, `one_split`) | 1 | 4 | 11 |
| `a + b ≥ 3` and `a + b ≤ 2` (by hand, `stalled_straight`) | 0 | 5 | 9 |

**The second row matters for the next step.** Step M30 rounds each fact alone, and a sum of facts only where it bounds one unknown. Here two sums of guards bound `a + b`, and it never tries those. In theory every system of rational rows without whole solutions has a derivation by sums and rounding (a theorem of Chvátal and Schrijver, which isn't checked here). So a split can't be needed for the existence of evidence, only for its size or for finding it.

**Where splitting fails.** With `p - q` in the place of `b` (`drifting`), `p` and `q` can grow together for ever.

- One split, `a ≤ 1` or `a ≥ 2`, settles it (`drifting_excl`), with infinitely many numbers left on each side.
- No certificate by a finite box exists (`drifting_no_box`, from step M25's `unbounded_blocks`).
- The finder splits `p` again and again and uses up its budget (`drifts`).

I tried one remedy, to split an unknown with an upper bound first. On these requests it settled one more and cost about 3% more simplex steps, so I left it out. It doesn't help where only unbounded unknowns have fractions, as here.

**The one request that stays open**, `E:8912` with its last guard one looser, is of this kind too. `last_excl` excludes it by hand, in nine lines without a split.

**Faults that are refused**, each with its place and reason (`M34Tests`):

| Fault | Reply |
| --- | --- |
| The number between the sides is missing: `a ≤ 1` and `a ≥ 3`, for `a = 2`. Both derivations are right for those rows | the side `a ≥ 2` is refused. No tree at all is accepted, since 2 is a solution |
| The derivations of the two sides exchanged | the first line on the first side says another row |
| Another number, or another unknown | the same |
| A position that no unknown has | `noUnknown` |
| A tree for another request: a looser guard, guards in another order, another requested value | the line that doesn't follow |
| One side left open | no exclusion, for every system and reason (`open_side`) |
| One simplex step too few | stopped, with that reason (`budgets`) |

## 4. Measurements

The first five sets are those of step M30. The other four were drawn for this step, after the finder was written.

| Set | Requests | Open without a split | Then a solution | Then excluded | Still open |
| --- | ---: | ---: | ---: | ---: | ---: |
| Known | 1,773 | 56 | 56 | 0 | 0 |
| Permuted | 1,686 | 85 | 85 | 0 | 0 |
| Neighbours | 6,634 | 310 | 309 | 0 | 1 |
| Fresh | 10,000 | 380 | 380 | 0 | 0 |
| Wide | 2,000 | 309 | 305 | 2 | 2 |
| New: drawn as set E is | 10,000 | 332 | 332 | 0 | 0 |
| Small: 2 or 3 unknowns | 10,000 | 570 | 569 | 1 | 0 |
| Coupled: with an equation | 5,000 | 473 | 453 | 7 | 13 |
| Wider: coefficients up to 9 | 3,000 | 591 | 589 | 0 | 2 |
| All | 50,093 | 3,106 | 3,078 | 10 | 18 |

- **One split at the finder's own place** settles 1,618 of the 3,106, one of them by an exclusion. The median is 1 or 2 splits in each set.
- **One split at the best place** excludes 8 of the 10. I tried every unknown with every number up to 30. The other two needed 4 and 6 splits, and the request that stays open has no such place either.
- **The ten trees** have 1 to 6 splits and 6 to 43 lines. In 9 of them all unknowns are bounded, with 6 to 288 points in the box, so step M25's method could be used as well. The tenth, `J:3658`, has an unknown without a bound.
- **Solutions of set E:** all 110 requests with a result now get a point. Step M30 had 83.
- **Cost:** a request that step M30 leaves open takes a median of 0.13 to 1.3 ms in the nine sets, and at most 32 ms. These are single compiled runs beside other work, so only their order of size means something.

The systems are generated. They say nothing about how often users' queries need a split.

## 5. Checks of the evidence

| What | By |
| --- | --- |
| Each tree and each point, on the rows of the original term | the type of the reply, in every run |
| All of them again, with the rows read from the file | `summary.py`, without Lean |
| Without a split, the replies for the known requests are those of step M30 | `summary.py`, with `scripts/m30/found.tsv` |
| The ten trees of `gained.tsv`, as theorems about the terms | Lean's kernel (`Replay.lean`; median 0.08 s, most 0.2 s). 20 changed trees are refused |
| The finder itself, on the stalled example, `A:4745` and `I:8375` | Lean's kernel (`M34Tests`) |

## 6. What this suggests

- **P1. Use splits to find solutions.** That is where they pay: 3,078 of 3,106 stops. A comparison like that of step M33 could add this finder as a fallback after step M30's.
- **P2. For exclusions, first let the finder round sums that bound a combination of unknowns**, as `a + b` above. This would keep evidence in step M23's format, without a new kind of certificate. I have two examples by hand and no program.
- **P3. Add `Tree` to a command only if P2 leaves exclusions open that matter.** It gained 10 beside the 31,076 exclusions that need no split.

## 7. Checks, trusted inputs, and what is open

**Commands:** `scripts/m34/run.sh DIR --z3` (seconds, after `lake build`); `lake lean Replay.lean` in `scripts/m34`.

**Run locally**, all with exit code 0, on Lean 4.36.0: `lake build --wfail` (2,208 jobs, on main 9d7dc1e with this step); `lake test`; `lake exe coverage`; `lake exe inventory`; `scripts/check-owner-imports.sh`, `check-source-deps.sh`, `check-forbidden.sh`, `check-guard-order.sh`, `check-classical.sh`, `check-compat.sh`, `check-trace.sh`; `import-bounds.py`; `gen-e3-company.py --check`; `mypy --strict` on the scripts. **Left to CI:** `scripts/test-checks.sh a`, `b` and `c`.

**Compiler settings:** the package's own, with `backward.match.sparseCases = false`, also in `scripts/m34/lakefile.toml`.

**Axioms:** `propext` and `Quot.sound` at most, pinned in `M34Tests` and required for each theorem of `Replay.lean`. No hole, choice, native proof or audit exception.

**Trusted:** Lean's kernel. For the compiled runs, also the compiler, and `summary.py` checks their evidence by other code. **Observations from outside:** what Z3 5.5.0 says about the 18 open requests and the sizes of the boxes.

**Open:** a bound on the splits that a system needs; a rule for where to split that ends on unbounded unknowns; whether the ten trees have shorter derivations without a split.
