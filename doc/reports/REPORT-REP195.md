# Report: step REP195 (one order of each absent list for all faces)

31 December 2026 · Claude for Timothy Barbour · Brief REP195 in `doc/TASK-LEAN-AFTER-1570.md` (PR 1635) · Base `e09f24f230f2c1b1ced7ee339ba192b522900799` (#1659) · Lean 4.36.0 · Library `Cleap/Bridge/REP195Orders.lean`, tests `Cleap/Tests/REP195Count.lean` · Trace [REP195](../trace/REP195.md)

## 1. Answer

**If the note's eleven rules hold, the four absent lists of a table with 1,961 tails have one order each that fits all rules at once.** `necessary` proves it for any rules and fields of any type, and `remains` for step REP186A's one case that is left. A search, `fits`, decides whether a pattern has such orders, and `fits_iff` proves that it is exact.

| Patterns, by the number of fields that at most one list lacks | 0 | 1 | 2 | 3 | 4 | 5 | Total |
| --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| step REP186A | 227 | 1,350 | 3,609 | 4,911 | 3,787 | 2,630 | 16,514 |
| without an impossible pair | 0 | 4 | 132 | 1,321 | 2,734 | 2,414 | 6,605 |
| with orders that fit | 0 | 3 | 114 | 1,257 | 2,702 | 2,414 | **6,490** |

These are the note's numbers. **What is proved and what is evaluated**: that a table's pattern is among those `fits` accepts, is a theorem with the rules as premises. The numbers come from evaluating this filter with `#guard`. No theorem states them.

**One rule does all the work of the common orders.** The last step excludes 115 patterns. They stay excluded if only the rules that forbid a pair and the rule for two lists of four fields with two in common are used (also evaluated). So the join can do without the exact lists for three and five fields, and for four common fields, unless it uses them for something else.

No bound changes: seven fields need 6,400 to 6,427 orders.

**Axioms.** `propext` and `Quot.sound` at most, pinned.

## 2. The argument

1. A `Rule` is step REP191's `Only a b c qs`. A field that just two lists lack has a face, a table for six fields that lacks these two. So a rule for them applies. Exchange of the two lists puts the shorter one first.
2. The names in the pattern are places of fields. Common fields and `label` don't change with the names, so the table's own four lists give orders of the pattern's lists. They are the same four for all faces, which is all that is needed.
3. A pair without a rule is free.

## 3. A conflict, and why

`conflict`: with the lists `0 1 4 6`, `1 2 5 6`, `2 3 4 5 6` and `3 4 5 6`, in any order, each face with a rule is possible by itself, but no orders fit both. `no_table`: so no table has this pattern, if the rules hold.

`reason`: two lists of four fields that share just two have these at places 1 and 3 of one list, and at 2 and 4 of the other. So what a list shares with two others is the same two fields, or has nothing in common. Here the first list shares `4, 6` with one and `1, 6` with another.

## 4. Controls

* **`needs_rule`**: without the rule for four fields with two in common the pattern of `conflict` fits.
* **`fitting`**: three faces that fit together, with their orders.
* **`free`**, `no_rules`: a pair without a rule demands nothing, and without rules every pattern fits.

## 5. First unmet obligation

The premise `∀ r ∈ rules, r.Holds`. Steps REP191 to REP194 prove these rules one by one, and the join puts them in. After that, 6,490 patterns are left. The filter doesn't compare the tails of different faces, and it doesn't use step REP186's joins of faces. The second is step REP197.

## 6. Checks and reproduction

On the base above, all with success: `lake build --wfail Cleap.Tests.REP195Count`, the scripts `check-{owner-imports,source-deps,forbidden,guard-order,classical,compat,trace}.sh`, `gen-e3-company.py --check`, `import-bounds.py` and `value_readers.py`. The full build and the self-tests are left to CI. The test file takes about 25 seconds, nearly all for the numbers.

**Shared files changed:** none. No declaration is generated. No production, CI, command or policy change.
