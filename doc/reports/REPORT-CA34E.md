# Report: step CA34E (blocks are closed, and where the interval for four of them ends)

29 December 2026 · Claude for Timothy Barbour · Brief: CA34E in `doc/TASK-AGDA-CA34.md` (PR 1439) · Builds on [CA33E](REPORT-CA33E.md) and [CA27F](REPORT-CA27F.md) · Trace [`doc/trace/CA34E.md`](../trace/CA34E.md) · Base `792233c37b65f754441c27bf58c994f6867b4e09` · Sources [`agda/clients/CA34E/`](../../agda/clients/CA34E), [`agda/test/refused/CA34E/`](../../agda/test/refused/CA34E), [`agda/ca34e/`](../../agda/ca34e)

## 1. Answer

**The tuples of a block are closed: with any three tuples it also shows their exclusive or.** This is proved for CA27F's blocks with hidden names and all three kinds of conditions.

**So for four blocks the upper limit of CA33E's interval is the smallest of the four triples, always** (`block-limit`). The numbers of the single blocks never lower it. This is more than the brief asked for, and three things follow:

- **The interval forces 0 for all four only if a triple is empty** (`block-zero`). CA33E argued this by hand.
- **The new test, that each block has room for its triples, can't lower the upper limit.** With nothing in all four and no empty triple it always passes (`block-alone`).
- **No filter was built.** There is nothing for it to remove at this end. The lower end, and the test on sizes in CA34F, are left to CA34R.

For sets that aren't closed the statement is false. CA33E's four sets with one tuple in each three of them have the upper limit 0, and each triple has 1 (`open-sets`).

## 2. Why

Take four closed sets A, B, C, E, and x in A, B and C, y in A, B and E, z in A, C and E. Let w = x ⊕ y ⊕ z. Then w is in A.

- If w were in B, then z = x ⊕ y ⊕ w would be too. In the same way w in C would bring y into C, and w in E would bring x into E.
- **So if x isn't in E, y not in C and z not in B, then w is in A only.** With y and z fixed, different x give different w.
- The elements of A alone are then at least as many as those of A, B and C that aren't in E. Written with the ten numbers, the limit that A gives is at least the triple of A, B and C.
- **If there is no such y, the triple of A, B and E is all four together.** Then it is the smallest triple, and no limit is below the number of all four. The same holds for z.

No size has to be a power of 2, and no share of a half or three quarters is used.

## 3. What is proved

| Statement | Name |
| --- | --- |
| **Any three rows that satisfy a condition make a fourth one that does,** for `is`, `≐` and `≢` | `sat-closed`, `all-closed` |
| **A block's tuples are closed,** with a value for each hidden name | `block-closed` |
| What two closed sets share is closed | `both-closed` |
| The fourth element is in the first set only, and different ones for different x | `into-alone`, `injective` |
| With nothing in all four, and an element in two triples of a set, it has room for the third one | `singleton`, `block-alone` |
| **The smallest triple satisfies CA33E's fourteen inequalities** | `smallest-fits` |
| **The upper limit is the smallest triple** | `upper-limit`, `block-limit` |
| It isn't 0 if each triple has an element | `zero-open`, `block-zero` |
| Numbers that force 0 without an empty triple are of no four blocks | `no-such-blocks` |

`CA34E.Four` holds for any elements that can be compared, any four finite sets, and any operation with three arguments from which each argument can be found again. The exclusive or of rows is one.

**An image and a union are different.** The proof for an image needs one row for each of three tuples *of the same block*. For a union the three rows can belong to different systems of conditions, and nothing joins them. `union-not-closed` has two blocks of two tuples each whose union has three.

## 4. Closed cases

| Case | Result | Name |
| --- | --- | --- |
| a ≢ h and h ≢ b, with h hidden | From 00, 00 and 11 comes 11, with 0 for h | `with-hidden` |
| a = 0 or b = 0 | 00, 01 and 10 are shown, and 11 isn't | `union-not-closed` |
| CA33E's `forced-none` as four sets of rows | Upper limit 0, smallest triple 1, not closed | `open-sets`, `not-closed` |
| The same numbers for blocks | No four blocks have them | `not-of-blocks` |
| CA31D's families with 7 and 8 tuples | The same ten numbers and the interval 0 to 1. All four share 1 and 0 | `parity` |
| The room in the family with 8 tuples | 7 of 7, so the bound can't be better | `just-holds` |
| Three equal blocks and one apart from them | Without elements in two triples there is no room: 6 against 4 | `needs-both` |

**Refused:** the smallest triple as the limit of the four sets (`ForcedZero`), a fourth row from two rows with x ≢ y (`TwoRows`), and room without the two triples (`NoSecondTriple`). Each has a passing neighbour. Thirteen faults planted in `Closed.agda`, `Four.agda` and `Right.agda` were each refused by a proof.

## 5. Compared with enumeration

[`run.py`](../../agda/ca34e/run.py) has its own model in Python, with tuples as bit masks. Its output is in [`recorded.txt`](../../agda/ca34e/recorded.txt).

| | Cases | Result |
| --- | --- | --- |
| Random blocks of 1 to 7 names, 921 of them with a reversal | 2,100 | All closed |
| Unions of two of them | 1,000 | 745 closed |
| **All families of four closed sets of three bits,** none empty | 316,251 | The upper limit is always the smallest triple |
| Random ones of 4, 5 and 6 bits | 15,000 | The same |
| Any sets, none or one of each of the 15 kinds of tuples | 32,768 | It is lower for 1,920 |

Of the families of closed sets, 438 have nothing in all four and no empty triple. The room was enough in all.

## 6. Limits

- **Nothing runs here.** The step is proofs and a comparison, so there are no times.
- **Nothing is said about the lower limit,** or about which numbers in the interval four blocks can have. They aren't all possible: a block shows 0 or a power of 2 tuples.
- **It is about one block's image.** For a region that is a union of blocks nothing follows.

## 7. Checks

| Command | Result |
| --- | --- |
| The pinned Agda on the four modules and the three refused files | Accepted, and refused with the messages they state |
| `python3 agda/ca34e/run.py check` | As in section 5, in 6 s. By hand, not in CI |
| `mypy --strict agda/ca34e/run.py` | Passed |
| `agda/caf2/run.sh roots $(grep '^clients' agda/ca34e/roots.txt)` | Compatible core |
| `python3 agda/caf3/gate.py inventory --base 792233c3…` and `scripts/check-trace.sh` | Passed |
| `agda/scripts/check.sh` with all parts | Not run locally. CI runs its parts on the PR |

**Trusted for section 5 only:** the Python account. No module declares a primitive or binds a builtin. The proofs have no assumptions beyond their stated premises.

## 8. Recommendation

1. **For four blocks, take the smallest triple as the upper limit.** The single numbers are still needed for the union.
2. **Build no test on the room of a single block.** It can't lower the upper limit. By a hand argument of the project it can't remove a 0 that the interval allows either, which CA34R is to prove.
3. **Prove in CA34R that no test on sizes narrows the interval,** and time nothing there.
4. **Change nothing shared.**

No decision of Tim's is needed for this step to land.
