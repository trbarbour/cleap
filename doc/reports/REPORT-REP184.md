# Report: step REP184 (three long words and one short one)

30 December 2026 · Claude for Timothy Barbour · Brief REP184 of the work packages after #1508 (`TASK-LEAN-AFTER-1508.md`, #1570) · Base: `001d878051e87f7514eb0b44309bd2989dde4260` (`main` with #1569) · Lean 4.36.0 · Modules `Cleap/Bridge/REP184{Short,Forced}.lean` · Tests `Cleap/Tests/REP184*.lean` · Programs `scripts/rep184/` · Trace [REP184](../trace/REP184.md)

## 1. Answer

**The shape `D, D, S, W` is impossible for tables with 1,961 tails, in both of its cases.** One of `D` and `S` is the mask with all seven fields, the other one has all but the exceptional field `g`, and `W` is any mask.

| Result | Lean |
| --- | --- |
| No table with 1,961 tails has the shape. | `tables` |
| The same for any fewer than 1,964 tails that serve all demands. | `no_masks` |
| The word of `W` with its order, from the views alone. In a view without `g` nothing of `g` is seen, and still one word fits all views. | `Short.word` |
| The family `lone` of step REP171 has the shape, with an empty `W`. So the views alone don't exclude it. | `lone_shape` |

**One premise is stated and not proved here:** at most three faces are tight (`Three`). Step REP183 proves this for fewer than 1,969 tails. `REP183.three_faces` has the same conclusion, so the join can pass it on as it is.

The bounds for seven fields don't move: they stay at 6,400 to 6,427. **Axioms:** `propext` and `Quot.sound` at most.

## 2. The argument

**The word.** A field in all four masks has a tight face, so `W` lacks at least three fields besides `g`. Then each view has one word that lacks two fields besides `g`, and three that lack none. The short words of the views agree with each other, so they are one word `s` (`Short.word`).

**Where `s` stands.**

* If `s` is a tail, and not the only empty one, six faces are tight without it. Step REP94 allows four.
* If `s` is the only empty tail, the six faces other than that of `g` are tables of step REP111, and no four of those agree (`REP173.not_four`).
* Otherwise `s` is the only surplus of each face without a field that `s` lacks, other than `g` (`Lone.face`). It has at least four fields by step REP95. Each of its fields but `g` has a tight face, so there are at most three of them. So **`s` has four fields, and `g` is one of them**.
* Step REP121 then gives its order, and that each other field comes before all of `s` or after all of it. So all seven fields stand in a row, and `s` is four neighbours backwards (`ordered`). Read backwards, a table is a table again (`over_mirror`), so two places are left: `4321` and `3210`.

**What is left is finite.** Each tight face has one of the six tables of step REP74 (`Board.table`). The searches are about the face without the field 6, which has `s` as its only surplus.

| Short word | Exceptional field | Reason |
| --- | --- | --- |
| `4321` | 1 | the face without 2 is tight, and with none of its six tables is there a table without 6 |
| `4321` | 2, 3 or 4 | table 2 is the only one for the face without 1 that fits beside another tight face, and with it there is no table without 6 |
| `3210` | 1 or 2 | the faces without 0 and 3 are both tight, but no two of their tables fit together |
| `3210` | 0 | only the tables 2 and 0 fit for the faces without 1 and 3, and with them there is no table without 6 |
| `3210` | 3 | see below |

**The last case.** The faces without 0, 1 and 2 are tight. Only table 2 fits at 0, and with it the face without 6 has **exactly one table** (`forced_sound` says that each table has all its tails). This table fits only with table 2 at 1 and at 2. So 974 tails are known. Weights for the demands that they leave show that at least 990 more are needed, so there are **1,964 or more** (`Board.first_least`).

This last case is the only one where the number of tails counts. The 1,964 is a lower bound and need not be reached.

## 3. The certificates

`scripts/rep184/certificate.rs` looks for them, and Lean checks them. `Quiet.forced` is step REP126's search with one more way to end a state: it has all tails of a given list.

| Search | Steps for the three starts | Tables |
| --- | --- | --- |
| `mid1`, `mid2a`, `mid2b`, `mid2c` | 1,378, 1,735, 1,860, 570 | none |
| `end0a`, `end0b`, `end13` | 2,787, 329, 404 | none |
| `last` | 2,929 | one |

**Time.** Each of the 18 checks takes the kernel between 17 and 25 seconds with three running side by side. A longer search is split into three theorems, one for each start (`thirds`). About 20 seconds is the aim that was set for the weekly second checker. `Mid`, `End` and `Last` need 4.3 to 4.7 GB each. `Last` imports `End`, so that a build has at most two of them running at once.

**A cheaper way to count.** With step REP163's table of 13,700 weights each part of the count took 25 seconds, and 20 of them went into building that table. Rows of 28 weights in one number bring a part down to 5 seconds (`trie` in `Cleap/Tests/REP184Kept.lean`). `walk_parts` splits step REP176's walk by the first field of the tail. Steps with weights for seven fields could use both.

## 4. Controls

| Control | Lean |
| --- | --- |
| The family `lone` has the shape | `lone_shape` |
| `g` is in two of the three long masks, or in one | `multiplicities` |
| The certificate for one table is refused for another | `other_table` |

## 5. What is not met

* **The premise `Three`** comes from step REP183, and `Masks` from step REP180. Neither is imported. `mask` and `Masks` are copied word for word. The marks of step REP180 aren't needed.
* That a table with 1,961 tails has this shape at all in some case is the matter of step REP182. This step doesn't need its condition that `W` lacks two of the six fields, since `Three` gives three.
* Seven fields only.

## 6. Proposals

Each is something to weigh, not a decision.

* The join can use `tables` with `REP183.three_faces` and `REP180.masks`.
* Later checks with weights for seven fields can use the rows of section 3.
* No change to a procedure, command or default is proposed.

## 7. Checks and reproduction

All with success: `lake build --wfail`, `lake build --no-build --wfail`, `lake test`, `lake exe coverage`, `lake exe inventory`, the scripts `check-{owner-imports,source-deps,forbidden,guard-order,classical,compat,trace}.sh`, `gen-e3-company.py --check`, `import-bounds.py` and `value_readers.py`. The self-tests are left to CI.

```text
lake build Cleap.Tests.REP184Seven             five minutes, most of it for the certificates
python3 scripts/rep184/short.py --certificates half a minute, needs rustc
python3 scripts/rep184/short.py --weights      half a minute, needs scipy
python3 scripts/rep184/short.py --cases        the searches from other starts, needs rustc
```

**Shared files changed:** none. The modules are registered as examples by files of their own. No declaration is generated, so there are no pins. No production, CI, command or policy change.
