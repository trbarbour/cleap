# Report: step REP196 (the 117 difficult survivors)

31 December 2026 · Claude for Timothy Barbour · Brief REP196 in `doc/TASK-LEAN-AFTER-1570.md` (PR 1635), note `doc/NOTE-LEAN-1570-FACES.md` · Base `d9903a84b871aaf2d4d1d959928b16f54725d6b1` (`main` with #1632) · Lean 4.36.0 · Tests `Cleap/Tests/REP196Data.lean`, `Cleap/Tests/REP196Star.lean` · Trace [REP196](../trace/REP196.md)

## 1. Answer

**Both classes of the five patterns are excluded** (`five`, `not_starry`). They fall to one statement about six fields (`no_star`):

> No table for six fields lacks just three lists with the fields `g, h, a`, and `g, h, b`, and `g, h, c`, in any orders.

I call three such lists a star. Every one of the five patterns has a field whose face lacks just a star. In step REP186A's list, **125 of the 16,514 patterns** have such a field, so 16,389 are left (`patterns`, `remains`, `countLeft`). The other 120 have three or more fields in three lists. The note's tests already discard them, but without a proof in Lean.

**By program only, 102 of the 117 patterns are impossible** (section 4). The remaining 15 weren't tried. Lean has checked none of this but the five patterns.

The bounds stay at 6,400 to 6,427.

**Axioms.** `propext` and `Quot.sound` at most, pinned.

## 2. The five patterns

| Class | Fields of the four lists | Patterns | A face with a star |
| --- | --- | ---: | --- |
| 1 | `156`, `256`, `356`, `456` | 1 | without 1: `256`, `356`, `456` |
| 6 | `0156`, `256`, `356`, `456` | 4 | without 0 or 1: `256`, `356`, `456` |

The brief suggests the two tight faces and the order of the pairs. They aren't needed here: the star is impossible in any table for six fields. So the result doesn't depend on the known tables.

## 3. The proof

1. The common fields get the names 0 and 1, the others 2, 3 and 4. Each list has six orders, so there are 216 choices.
2. Exchanging 0 and 1, renaming 2, 3 and 4, and reading backwards turn each choice into one of 16 kinds (`all_covered`).
3. For each kind there is a certificate for step REP150's search, which keeps what it has refuted (`none_kind`). They have 15,566 steps together, and 12 of the 16 have fewer than 200. The kernel needs about 90 seconds for all, and no theorem more than about 25.
4. `no_face` applies this to a field that just three of the four lists lack. `starry` reads it off a pattern.

`REP150.fair` allows any renaming that exchanges the absent lists. The program `search.rs` of that step writes renamings of three fields in a circle in a form that can't be read back. `write.py` puts in the right ones. Nothing is changed in step REP150.

## 4. What a program finds about the other 112

`scripts/rep196/look.py` tries the idea of the brief for the 13 classes in which two fields are in all four lists. The faces without these two are tight. There are 172 ways to put two tight faces together (step REP74), and 54 up to exchange and reading backwards. For each way, and each choice of which fields the other five are, a solver looks for the face without one of the five. In such a face, only the tails with both common fields are open.

| Fields of the four lists | Choices | Left | Searches |
| --- | ---: | ---: | ---: |
| `156`, `256`, `356`, `456` | 270 | 0 | 270 |
| `1256`, `1256`, `3456`, `3456` | 810 | 0 | 821 |
| `01256`, `356`, `456`, `456` | 1,080 | 0 | 4,320 |
| `01256`, `3456`, `356`, `456` | 540 | 0 | 1,620 |
| `0156`, `2356`, `456`, `456` | 810 | 0 | 3,240 |
| `0156`, `256`, `356`, `456` | 540 | 0 | 2,700 |
| `01256`, `256`, `3456`, `3456` | 1,620 | 0 | 3,240 |
| `0156`, `2356`, `2456`, `3456` | 540 | 0 | 1,080 |
| `01256`, `1256`, `3456`, `3456` | 1,620 | 0 | 1,700 |
| `01256`, `01256`, `3456`, `3456` | 540 | 0 | 2,653 |
| `01256`, `01356`, `23456`, `456` | 1,620 | 0 | 5,940 |
| `01256`, `0156`, `23456`, `3456` | 810 | 0 | 4,006 |
| `01356`, `02456`, `1256`, `3456` | 1,620 | 0 | 3,240 |

**No choice is left in any of the 13 classes.** So 102 of the 117 patterns are impossible, if the program and the solver are right. It took 34,830 searches and eight minutes. The searches are counted once, where they first occur.

Each search takes a small fraction of a second. **This isn't a proof**, and the solver isn't checked. As controls the program finds a table for step REP150's pair `012` and `345`, and one for a star with five fields.

The classes `0126, 0126, 3456, 3456`, with three patterns, and `01256, 0126, 3456, 3456`, with twelve, have only one field in all lists. They would need another start.

## 5. Controls

| Control | Lean |
| --- | --- |
| With five fields there is a star | `five_fields`, a table with 68 tails |
| Without a certificate for the first or the last kind, some orders are left | `needs_kind` |
| Two lists with the same fields, one common field, a list of four fields, or only two lists aren't a star | `other_stars` |
| Exactly the five patterns without a double-surplus face are starry among the 117 | `five` |

## 6. What is not met

**First unmet obligation**: the other 112 patterns in Lean. The other 11 classes of section 4, with 97 of them, look within reach. Each would need its choices of tight faces, as in step REP184's `Board`, and short certificates.

The 117 patterns themselves are input from the note's replay. That the other patterns with at most two such fields are impossible is the matter of steps REP191 to REP195.

## 7. Proposal

The same program can be run on all 471 classes with two or more fields in all four lists (`--common`, some hours). They have 7,164 of the 16,514 patterns. The first four classes that I tried had no choice left. If this holds for all, seven fields are down to patterns with at most one field in all lists. This is something to weigh, not a decision.

## 8. Checks and reproduction

All with success: `lake build --wfail`, `lake build --no-build --wfail`, `lake test`, `lake exe coverage`, `lake exe inventory`, the scripts `check-{owner-imports,source-deps,forbidden,guard-order,classical,compat,trace}.sh`, `gen-e3-company.py --check`, `import-bounds.py` and `value_readers.py`. The self-tests are left to CI.

```text
lake build Cleap.Tests.REP196Star             two minutes after steps REP150 and REP186A
python3 scripts/rep196/write.py --lines       the 16 kinds; the file says how to find the certificates again
python3 scripts/rep196/look.py --hard         section 4, needs python-sat
```

**Shared files changed:** none. The modules are registered as examples by files of their own. No declaration is generated, so there are no pins. No production, CI, command or policy change.
