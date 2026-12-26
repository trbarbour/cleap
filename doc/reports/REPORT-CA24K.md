# Report: step CA24K (the number of possible tuples, without listing rows)

26 December 2026 · Claude for Timothy Barbour · Brief `doc/TASK-AGDA-CA24.md` (PR 866), CA24K · Trace [`doc/trace/CA24K.md`](../trace/CA24K.md) · Base `01be3ec` · Sources [`agda/clients/CA24K/`](../../agda/clients/CA24K), [`agda/test/refused/CA24K/`](../../agda/test/refused/CA24K)

## 1. Answer

**Yes. The largest possible number of distinct tuples can be computed from the caller's conditions and the selected names, with no row and no tuple listed.** It is 0 if the conditions contradict each other, and else 2^c, where c is the number of free classes that the selection can see (`free-number`).

**A class is one free name of CA13H's solved store, together with all names that the conditions tie to it.** It counts if a selected coordinate depends on it. Ties through names that aren't selected are in the store already. A free name that no coordinate depends on doesn't count.

**The number is right for CA21J's readout of one free alternative, and it bounds every search** (`at-most`). A search that shows that many tuples has all of them, also if fuel cut it (`complete`, `nothing-new`).

For 64 names, all selected, the program gives 64 classes, and 1 if a chain of equalities ties them (`wide`).

All of it is in the verified core. Nothing was compiled or timed.

## 2. How it works

CA13H's solver turns the conditions into a store. Each name there is free, or defined by a bit, an older name or its negation. The program goes through the names once, the newest first, and keeps the selected coordinates as such forms:

| The newest name is | What happens | Number of classes |
| --- | --- | --- |
| Defined | Its definition replaces it in each coordinate | Unchanged |
| Free, and some coordinate depends on it | It is dropped | One more |
| Free, and none does | Nothing | Unchanged |

So it looks at each coordinate once for each name, after the solver has run. This is read off the program and isn't proved.

| Module | Content |
| --- | --- |
| `Classes` | The part that runs: `classes`, `free-classes`, `most-tuples`. No proof |
| `Image` | The tuples of all rows of a store, once each, are 2 to the number of classes. The list is for the proof only |
| `Exact` | The free alternative, and every search |
| `Controls` | Closed cases, all small cases, and wrong ways |

Landed definitions used: CA13H's `solve` and `solve-exact`, CA21J's `tuples`, `exact` and `stays`, CA20E's readout.

## 3. What is proved

For any number of names and coordinates, every selection and every list of conditions (`x is b`, `x ≐ y`, `x ≢ y`):

| Statement | Name |
| --- | --- |
| **CA21J's readout of the free alternative has 0 tuples if the conditions contradict each other, and else 2^c** | `free-number` |
| Its tuples are those of the bit rows that satisfy the conditions | `free-exact` |
| If the program answers `nothing`, no row satisfies the conditions | `none-left` |
| The tuples of a store's rows, once each, are 2^c in number | `image-exact`, `image-once`, `image-size` |

For every search whose answers bring CA19D's alternatives, distinct keys, every fuel and all conditions of the caller:

| Statement | Name |
| --- | --- |
| **No more tuples than that are shown** | `at-most` |
| **If so many are shown, every tuple that the conditions allow is there** | `complete` |
| And more fuel brings no other | `nothing-new` |

**Why it doubles.** With a free name set to the other bit, exactly the coordinates that depend on it turn (`turned`). If there is one, the two halves share no tuple, because that coordinate has one bit in the first half and the other one in the second (`marked`).

## 4. Controls

Three names a, b, c.

| Selected | Conditions | Classes | Name |
| --- | --- | ---: | --- |
| a, c | None | 2 | `plain` |
| a, a | None | 1 | `plain` |
| a, c | a = b, b = c | **1** | `through-b` |
| a, c | a ≠ b, b ≠ c | 1 | `through-b` |
| a, c | a = b, b = c, b given | 0 | `through-b` |
| a, c | a given; b given | 1; 2 | `preset` |
| None | a = b | 0, so one empty tuple | `no-coordinate` |
| a, c | a ≠ b, b ≠ c, a ≠ c | None, so no tuple | `contradictory` |

**All small cases.** For all 601 lists of at most two conditions over three names, and all 13 selections of at most two coordinates, the number is that of a list of all eight rows, which knows no store and no classes (`all-small`).

**A real search** (CA21J's programs). At a cut with x selected, the bound 2 is reached, so the list is complete (`reached`). A program that shows its common bit as the caller's x has 2 tuples, and the bound is 4 (`fewer`).

| Wrong way | It gives | Right | Shown by |
| --- | ---: | ---: | --- |
| **One factor for each coordinate** | 4 | 2 | `not-coordinates`, `CoordinatesCounted` refused |
| One factor for each free name | 8 | 4 | `not-free-names`, `HiddenNameCounted` refused |
| One empty tuple under contradicting conditions | 1 | 0 | `EmptyAsOne` refused |
| The bound taken as the number | 4 | 2 | `BoundAsNumber` refused |

Four refused files, each with an accepted twin. The smallest separating example is one name selected twice.

I also put five faults into copies of `Classes`: every free name counted, only the last coordinate looked at, a defined name replaced by a constant (in two places), and contradicting conditions read as no class. Agda refuses the proofs for each.

## 5. Limits

- **The bound knows the names and the caller's conditions, not the program.** If the program ties two selected names, the bound isn't reached, and only the status `exhausted` settles the list.
- `complete` needs the length of the readout, so the readout itself still lists its tuples.
- 2^c is written as a number at the end. For many classes a caller should compare c, not the number.
- Bits only, and CA13H's language without disjunction.
- Step CA23S computes the same universe as a list. Its PR 859 hasn't landed, and nothing from it is used here. The lemmas on the free alternative and on lengths are therefore stated again.

**Recommendation:** use the class count where a caller wants to know beforehand how many tuples there can be, and compare the readout's length with it. Nothing is proposed for the shared code.

## 6. Checks

| Command | Result |
| --- | --- |
| `CLEAP_AGDA_BASE=01be3ec847ba15075c2f918e327ed5881e20bc81 agda/scripts/check.sh` | Passed, all eight parts, in 115 minutes beside other whole checks. The four refused files fail with the error and text they name |
| `agda/caf2/run.sh roots $(cat agda/ca24k/roots.txt)` | Passed. The four modules reach only the core's builtins |
| `scripts/check-trace.sh` | Passed |

Toolchain: the one that `agda/toolchain.nix` pins. All modules have `--safe --cubical-compatible` and fatal warnings, with no postulate or hole. Trusted: that Agda and its flags. Left to CI: the same check on GitHub's machine.

**Proved:** section 3 for all cases. **Tested:** the closed cases of section 4, by reduction inside Agda. **Measured:** nothing.
