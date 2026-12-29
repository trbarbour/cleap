# Report: step REP161 (the long six-field signatures)

29 December 2026 · Claude for Timothy Barbour · Brief: [TASK-LEAN-AFTER-1379.md](../TASK-LEAN-AFTER-1379.md), REP161 (PR 1440) · Base `792233c37b65f754441c27bf58c994f6867b4e09` with step REP160 (PR 1444) · Lean 4.36.0 · Modules `Cleap/Bridge/REP161Parts.lean`, `Cleap/Tests/REP161*.lean` · Trace [REP161](../trace/REP161.md)

## 1. Answer

* **All 106 long signatures are impossible** (`long`). Let the extra words of a table for six fields be the empty one and the absent word `01234`. Then the table doesn't have all words of any of these signatures. No signature is left over.
* With step REP160 both exclusions that 6,400 orders for seven fields need are proved. What is left is to join them with the proof that each table for seven fields leads to one of these signatures (steps REP158, REP159 and REP162).

No bound changes here: seven fields need 6,399 to 6,427 orders until that join.

**Axioms.** `propext` and `Quot.sound` at most, pinned.

## 2. The statement

```lean
theorem long : ∀ c ∈ codes, ∀ F : List Nat → Prop, Bij.Exact [0, 1, 2, 3, 4] (List.range 6) F → ¬ ∀ w ∈ arranged c, F w
```

`codes` has the 106 signatures of the review's note, in its order. `Exact` is step REP149's: one word more than a bijective table, and the empty word left out. `arranged` is step REP160's. `long_tails` says the same for a list of tails with the empty one. The owner of steps REP159 and REP162 agreed to this form.

## 3. The proof

The checker is that of step REP160, with one absent word. Since the counts are exact, it needs no list of forbidden triples as step REP149 did.

A long certificate is cut into parts where few states are left. The states at a cut are written down, and the next part begins with them. `leads_sound` and `starts_sound` say that no part loses a table.

## 4. Cost

Before the scale-up one small and one large certificate were measured, each alone in a module:

| Steps | Time with the import | Memory |
| ---: | ---: | ---: |
| 137 | 8.3 s | 2.5 GB |
| 4,287 | 16.5 s | 3.4 GB |

So a theorem takes about 8 s to begin with and then 2 ms a step. In larger theorems a step takes about 1 ms. Hence the certificates are put together, with up to 15,000 steps in a theorem.

| Item | Value |
| --- | --- |
| Steps | 169,468 for all 106; half of the signatures need at most 423, the longest 28,625 |
| Source | 0.6 MB in four modules, with 15 theorems |
| Finding them | under ten minutes on three cores |
| Checking them | 57 to 76 s for each module, and 57 s for the final one with its controls |
| Memory | 4.3 GB for the largest module; the modules import each other in a row, so only one is built at a time |

These are single runs, partly beside other work. For comparison, step REP149 estimated 9 MB and two hours for all tables with an absent word of five fields. The review's projection to these signatures is what saves this.

The first search found certificates with 248,903 steps together, one of them with 69,889. The one that is used looks at all demands, and for some signatures one step further.

## 5. Controls

* **A mismatched start** (`mismatched`): the first certificate is accepted for its signature. It is refused for the next signature, for another absent word, and for a list that isn't a signature.
* **A truncated trace** (`cut_short`): each of the certificates in the first list is refused without its last step.
* **A wrong end** (`wrong_end`): a part of a long certificate is refused if it doesn't end at the states that the next part begins with.
* **A positive control** for the same checker is step REP160's `real_open`: no certificate excludes an ordinary table for six fields.
* `counts`: 106 different signatures, all of the right form.
* `modules.py` goes through each certificate with its own program before it writes.

## 6. What is left

The first unmet obligation for 6,400 orders is the join of the two exclusions with the projections, on a `main` that has steps REP158 to REP162.

## 7. Checks and reproduction

With success: `lake build --wfail Cleap.Tests.REP161Long`, the scripts `check-{owner-imports,source-deps,forbidden,guard-order,classical,compat,trace}.sh`, `gen-e3-company.py --check`, `import-bounds.py` and `value_readers.py`. The full build and the self-tests are left to CI. `scripts/rep161/modules.py` says how to find the certificates again.

**Shared files changed:** none. No declaration is generated. No production, CI, command or policy change.
