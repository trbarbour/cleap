# Report: step REP160 (the short six-field signature)

29 December 2026 · Claude for Timothy Barbour · Brief: [TASK-LEAN-AFTER-1379.md](../TASK-LEAN-AFTER-1379.md), REP160 (PR 1440) · Base `792233c37b65f754441c27bf58c994f6867b4e09` · Lean 4.36.0 · Modules `Cleap/Bridge/REP160Exact.lean`, `Cleap/Tests/REP160Data.lean`, `Cleap/Tests/REP160Short.lean` · Trace [REP160](../trace/REP160.md)

## 1. Answer

* **The short signature is impossible** (`short`). Let the extra words of a table for six fields be the empty one and the two absent words `012` and `210`. Then the table doesn't have all words of the signature `x3453453503453513524`. The kernel checks a certificate of 696 steps.
* With a proof that each table of the short kind has these words (step REP158), no table for seven fields has the empty word and two absent words with the same three fields as extra words.

No bound changes: seven fields need 6,399 to 6,427 orders.

**Axioms.** `propext` and `Quot.sound` at most, pinned.

## 2. The statement

```lean
theorem short : ∀ ws : List (List Nat), Rest.With₀ ws (List.range 6) [0, 1, 2] [2, 1, 0] →
    ¬ ∀ w ∈ arranged [6, 3, 4, 5, 3, 4, 5, 3, 5, 0, 3, 4, 5, 3, 5, 1, 3, 5, 2, 4], w ∈ ws
```

`With₀` is step REP141's, for tables with the empty word. `arranged` gives the words of the digits: for the digit `m` the two words with `m` in the middle, and for 6, the review's `x`, the four words of `0, 1, 2` that aren't absent. The owner of steps REP158 and REP162 agreed to this form.

## 3. The checker

The checkers of the steps before this one leave the absent word open, or need the empty word in the table. Here the absent words are known, and the number of words for each demand is exact (`Counts`): one, and one more for each absent word that serves the demand.

A state has two numbers. One has a bit for each full demand, the other for each demand that is full after one more word. A new word makes those of its demands full whose bit is in the second number. A certificate is only a list of demands: at each of them the search goes on with each word that has no full demand.

* `refuted_sound`: whatever the certificate is, no table is lost. This holds for any number of absent words, as long as no two of them serve the same demand (`Apart`).
* `counts_two` and `counts_exact` give the premise `Counts` from `With₀` and from step REP149's `Exact`. So step REP161 can use the same checker.

## 4. Cost

| Item | Value |
| --- | --- |
| Certificate | 696 steps, 2.1 KB of hexadecimal digits |
| Finding it | 4 s |
| Checking it, with the import | 9 s, 2.8 GB at most (the import alone: 1 s, 1.7 GB) |
| The whole module with its controls | 26 s, 3.1 GB at most |

These are single runs on a machine that did other work, so they show the size only.

## 5. Controls

* **An ordinary table for six fields** (`real_table`, `real_words`, `real_open`): step REP72's table has exact counts without absent words, and all words of its signature `20402054052114513353`. So no certificate at all excludes this signature.
* **Not a signature** (`not_signed`): a digit that isn't one of the three fields, a missing digit, and the digit 6 at a wrong place are refused, whatever the certificate.
* **An incomplete certificate** (`refused`): without the last step or without the first one it is refused. So it is with one step more or one changed step.
* **Another problem** (`refused`): the certificate is refused if only `012` is absent, if no word is, and for the signature of the ordinary table.

## 6. What is left

The first unmet obligation is that each table of the short kind has the words of this signature, under some names. That is step REP158.

## 7. Checks and reproduction

With success: `lake build --wfail Cleap.Tests.REP160Short`, the scripts `check-{owner-imports,source-deps,forbidden,guard-order,classical,compat,trace}.sh`, `gen-e3-company.py --check`, `import-bounds.py` and `value_readers.py`. The full build and the self-tests are left to CI.

```text
rustc --edition 2021 -O -o /tmp/search160 scripts/rep160/search.rs
/tmp/search160 012,210 x3453453503453513524       # prints the lines of `steps`
/tmp/search160 - 20402054052114513353             # no absent word: prints a table
```

**Shared files changed:** none. No declaration is generated. No production, CI, command or policy change.
