# Report: step CA23S (how many distinct tuples there can be)

26 December 2026 · Claude for Timothy Barbour · Brief `doc/TASK-AGDA-CA23.md` (PR 813), CA23S · Trace [`doc/trace/CA23S.md`](../trace/CA23S.md) · Base `d8c2ab9`, the first main with CA21J · Sources [`agda/clients/CA23S/`](../../agda/clients/CA23S), [`agda/test/refused/CA23S/`](../../agda/test/refused/CA23S)

## 1. Answer

**The number of distinct tuples only grows with fuel, and it is bounded by a list that can be computed before the search: the attainable universe. When the two lengths are equal, the readout is complete, also if the run was cut** (`saturated`, `saturated-stays`). The status isn't asked.

**The universe is not all 2^j bit strings.** It has the tuples of those bit rows that satisfy the caller's conditions, and no others (`universe-exact`). A name selected twice, a preset bit, or two names that the caller wants equal each make it smaller. With one name selected twice there are 2 tuples and 4 strings. A client that waits for 4 never finds out that it is done (`never-four`).

**The universe needs no new solver.** It is CA21J's own readout, asked about one free alternative under the caller's conditions.

**A tuple is named by its value, not by its place.** The list is ordered by the bits, so a new tuple can come before an old one. An `Entry` keeps its value and its witness when it is refined, and only its number may grow (`kept`, `number-grows`).

All of it is in the verified core. Nothing was compiled or timed.

## 2. The parts

| Module | Content |
| --- | --- |
| `Lists` | One list inside another in the same order (`⊑`), lengths and places. A list without repetition is no longer than one that has all its members |
| `Universe` | The part that runs: `universe`. No proof |
| `Order` | CA21J's program depends only on its question. If the tuples of one list are all in another, it is that list with some left out |
| `Exact` | The theorems about the runtime, and `Entry` |
| `Bounds` | When 2^j is reached, and when it is too large |
| `Controls` | Closed runs with hand-written results |

Landed definitions used: CA21J's `tuples`, `exact`, `stays`, `witness` and `no-repeat`, CA20E's readout, CA19C's `path-by-path`.

## 3. What is proved

For every selection of j bits, every search whose answers bring CA19D's alternatives, distinct keys and all conditions of the caller. `f` and `g` are any amounts of fuel.

**Length.**

| Statement | Name |
| --- | --- |
| The list at f is the list at f + g with some tuples left out, in the same order | `grown` |
| So its length doesn't fall | `length-grows` |
| If the length is the same, the list is the same | `same-length` |
| A list of seen tuples without repetition, in any order, is no longer than the readout, now and later | `most`, `most-later` |

The review asked for the length argument from persistence and distinctness. That is `no-longer`, used in `most`. For the readout itself `grown` says more: the order is kept as well, and distinctness isn't needed for it.

**Saturation.**

| Statement | Name |
| --- | --- |
| **A tuple is in the universe if and only if some bit row that satisfies the caller's conditions shows it** | `universe-exact` |
| The readout is the universe with some tuples left out | `within`, `at-most` |
| **If the lengths are equal, the readout is the universe** | `saturated` |
| **And then more fuel doesn't change it** | `saturated-stays` |

**The size of the universe.**

| Statement | Name |
| --- | --- |
| It is at most 2^j | `at-most-strings` |
| It is less if one string can't occur, and equal if all can | `loose`, `tight` |
| One name at two coordinates: less than 2^j | `repeated` |
| A coordinate fixed by the caller's conditions: less than 2^j | `preset` |
| Different names and no conditions: 2^j | `different` |
| A last coordinate that the others determine, by any rule: the size is what it is without it | `determined` |

`determined` covers repetitions, equalities and preset bits. With `different` it gives 2^r for r different names, and any number of repetitions put after them.

**Identity.**

| Statement | Name |
| --- | --- |
| A refined entry has the old value and the old witness, by definition | `refine`, `kept` |
| Its number doesn't get smaller, and two entries keep their order | `number-grows`, `numbers-ordered` |

## 4. Controls

CA21J's searches. `which` is the path's bit, and `cut-left` stops its left alternative at fuel 1.

| Case | Result | Name |
| --- | --- | --- |
| x selected; two different names | Universe of 2; of 4 | `plain` |
| x selected twice | 2, not 4 | `twice`, `twice-loose` |
| x given by the caller, alone and beside `which` | 1 and 2 | `given-x` |
| Contradicting conditions | 0. The empty list is complete at fuel 0 | `given-x`, `nothing-can` |
| Two seen bits that must be equal, or different | 2 each | `linked` |
| No bit selected | 1, and 0 under contradicting conditions | `no-bit` |
| **Complete at a cut**: x, x twice, x given | The same list for all later fuel | `at-cut`, `full-at-cut`, `twice-at-cut`, `given-at-cut` |
| An earlier insertion | At fuel 1 `true` has number 0, at fuel 2 number 1 | `inserted`, `renumbered` |
| A tuple that an earlier path also shows later | The refined witness is the old one, with no private bit. A new readout finds one with two | `witness-kept` |

| Wrong way | It gives | Right | Shown by |
| --- | ---: | ---: | --- |
| **2^j as the size to wait for** | 4 | 2 | `never-four`, `AllStringsNeeded` refused |
| The preset bit forgotten in the universe | 2 | 1 | `PresetForgotten` refused |
| A list that isn't full yet taken as final | 1 | 2 | `NotYetFull` refused |
| The place taken as the tuple's name | 0 | 1 | `not-by-place`, `PlaceKept` refused |
| The first witness of the later readout taken as the old one | 2 private bits | 0 | `WitnessFoundAgain` refused |

Five refused files, each with an accepted twin. The smallest separating example for the bound is one name selected twice.

I also put five faults into copies: the universe without the caller's conditions, with a private bit, and with no alternative, `saturated` with 2^j, and `refine` with the old place. Agda refuses `Exact` for each.

## 5. Limits

- **The universe knows the names and the caller's conditions, not the program.** If the program shows a common bit x as the caller's x, both names can be selected. Then 2 tuples are all there are, and the universe has 4 (`same-in-program`). The bound is right there but isn't reached, and only `exhausted` settles the list. A program whose tuples are only a part of the universe is the same case.
- The universe is as costly as CA21J's readout of its size: up to 2^j tuples, with one question to the solver for each live prefix and its continuations. It is computed once for all fuel.
- Lengths are compared as unary numbers here. A compiled client could stop comparing at the first difference.
- `determined` speaks of the last coordinate. A repetition in the middle needs the selection to be reordered first. `universe` computes the right list in any order.
- Distinct keys, and tuples of bits only, as in CA21J.

**Recommendation:** a client of CA21J's readout can compute `universe` once and stop as soon as the lengths agree. Nothing is proposed for the shared code.

## 6. Checks

| Command | Result |
| --- | --- |
| `CLEAP_AGDA_BASE=d8c2ab9fd35b135aa2d2966831b44b7963374168 agda/scripts/check.sh` | Passed, all eight parts, in 90 minutes beside two other whole checks. The five refused files fail with the error and text they name |
| `agda/caf2/run.sh roots $(cat agda/ca23s/roots.txt)` | Passed. The six modules reach only the core's builtins |
| `scripts/check-trace.sh` | Passed |

Toolchain: the one that `agda/toolchain.nix` pins. All modules have `--safe --cubical-compatible` and fatal warnings, with no postulate or hole. Trusted: that Agda and its flags. Left to CI: the same check on GitHub's machine.

**Proved:** section 3 for all cases. **Tested:** the closed cases of section 4, by reduction inside Agda. **Measured:** nothing. The remarks on cost in section 5 are read off the program, not proved.
