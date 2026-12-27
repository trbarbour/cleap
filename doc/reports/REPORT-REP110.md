# Report: step REP110 (two absent tails with the same three fields)

27 December 2026 · Claude for Timothy Barbour · Brief REP110 in `doc/TASK-LEAN-AFTER-1033.md` (PR 1147) · Base `b19ded70933e805712f383c5b68402905aaaf960` (`main` with #1143) · Lean 4.36.0 · New modules `Cleap/Bridge/REP110{Walk,Reduce}.lean` · Tests `Cleap/Tests/REP110{Data,Three}.lean` · Scripts `scripts/rep110/` · Trace [REP110](../trace/REP110.md)

## 1. Answer

**With six fields or more this can't happen, and Lean proves it.** Take a table with the surplus `p, q` of step REP100. If both lists are absent and `p` has three fields, then `q` doesn't have the same three (`not_same_three`, `not_same_fields`).

**For any number `n` of fields the answer is complete** (`exactly`): such a table exists exactly if `n ≤ 5` and `q` is `p` read backwards.

| Class of `p, q` | 3 fields | 4 | 5 | 6 or more |
| --- | ---: | ---: | ---: | ---: |
| `abc, abc` (equal) | 0 | 0 | 0 | none |
| `abc, acb` | 0 | 0 | 0 | none |
| `abc, bca` | 0 | 0 | 0 | none |
| `abc, cba` | 4 | 16 | 296 | none |

The column for six or more is proved, and so are the first three rows for every number of fields. The numbers 4, 16 and 296 are the count of `scripts/rep110/check.py`, for fixed names.

**The four classes** are all ordered pairs of orders of three fields, up to other names, exchange of `p` and `q`, and reading both backwards. Each of the 36 pairs is in exactly one (`classes`).

**What is assumed.** REP100's equations, the empty tail is there, no field is twice in `p` or in `q`, both are absent. That no tail is there twice follows from five fields on (`of_surplus_five`). No premise is left open.

**For the 1,959 tails** of step REP100 (`seven`): if both lists are absent and one has three fields, the other has not the same three. That such tails exist isn't known.

**Axioms.** `propext` and `Quot.sound` at most, pinned.

## 2. Three classes fail at once

Look only at the tails over the three fields. They lack `p` and `q` too (`Lacks.within`).

Let `p` and `q` both be `abc`. Without `a`, three tails must give `bc`. There are four such lists, `bc`, `abc`, `bac` and `bca`, and `abc` is absent. So the other three are there. In the same way `ac`, `bac` and `acb` are there, and `ab`, `cab` and `acb`. Now `bca` and `cab` are both there. Without `b` both give `ca`, but only one tail may.

The classes `abc, acb` and `abc, bca` fail in the same way (`three_ok`, in the kernel). So **`q` is `p` read backwards, whatever other fields there are** (`turned_back`).

## 3. The last class

The tails over `a, b, c` are then one of four sets. They differ in how the three pairs run:

`ab ac cb`, `ab ca cb`, `ac ba bc`, `ba bc ca`.

Other names and reading backwards turn each of these into the second one (`normal`). The other three fields get names so that their pairs run forwards (`forwards`). Then a search shows that six fields are impossible:

1. For each demand of `p` and `q`, all choices of two tails are tried. 729 combinations fit (`contexts`).
2. Every other demand has one tail, and the search of step REP95 goes on from each (`walk_sound`).

The 729 certificates have 10,842 steps, 6,175 of them for one start. 665 end after one step. The kernel takes about 50 seconds.

**The brief suggests the three tight faces.** Without `a`, `b` or `c` the table is indeed tight (`Lacks.face`). I use this only to put the other fields in order. The direct search was short enough, and it needs no list of all tight tables for five fields.

## 4. What can be used again

`Cleap/Bridge/REP110Walk.lean` isn't about three fields. **`Lacks ws gone xs`** is a table without any number of given tails, which may be equal. The choices, the search and their soundness hold for all of them. For one tail it is the table of step REP74 (`Lacks.single`).

## 5. Evidence

| Search | Written from | Result for six fields |
| --- | --- | --- |
| Lean, `not_same_three` | the definitions | none, proved |
| `scripts/rep110/check.py` | the definitions, no shared code | none, 75,515 steps |
| a SAT solver, before this step (not in the repository) | the brief | none, for each class |

## 6. Controls

| Control | Result |
| --- | --- |
| The same list twice, absent (`equal`) | impossible for each number of fields |
| Both lists there (`present`) | possible for six fields: any tight table with `p` and `q` once more. So absence is needed |
| Five fields (`REP100Cases.apart`, used in `exactly`) | possible |
| A certificate of 24 steps without one step (`lost`) | refused, but for three steps that it doesn't need |
| A start without a certificate (`left_out`) | refused |
| A start without one word of a double demand (`open_demand`) | refused |
| A third word for a double demand (`third`), a second one for another demand (`second`) | refused |

## 7. Limits

* **Only the same three fields.** Lists with some fields in common, or of different lengths, are other cases. Step REP112 is about four common fields.
* **Both lists absent.** If one is the empty tail, it is step REP111's case.
* **Stored certificates.** `Cleap/Tests/REP110Data.lean` holds about 37 KB that `certificate.rs` can make again in five seconds. A search inside Lean at compile time would avoid that, as in REP74. I kept to REP95's way, because the program can then try several settings and keep the shortest certificate.

## 8. Checks and reproduction

On the base above, all with success: `lake build --wfail`, `lake build --no-build --wfail`, `lake test`, `lake exe coverage`, `lake exe inventory`, the scripts `check-{owner-imports,source-deps,forbidden,guard-order,classical,compat,trace}.sh`, `gen-e3-company.py --check` and `value_readers.py`. The self-tests are left to CI.

```text
lake build Cleap.Tests.REP110Three
python3 scripts/rep110/check.py               # 15 seconds
rustc -O -o /tmp/certificate110 scripts/rep110/certificate.rs && /tmp/certificate110
```

**Shared files changed:** none. The modules are registered as examples by files of their own. No declaration is generated. No production, CI, command or policy change.
