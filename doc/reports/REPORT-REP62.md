# Report: step REP62 (no normalized table for seven fields)

26 December 2026 · Claude for Timothy Barbour · Brief [REP62](../TASK-LEAN-AFTER-811.md) · Base `01be3ec8` · Lean 4.36.0 · New modules `Cleap/Bridge/REP62Tight.lean`, `Cleap/Bridge/REP62Search.lean` · Tests `Cleap/Tests/REP62Small.lean`, `Cleap/Tests/REP62Six.lean` · Trace [REP62](../trace/REP62.md)

## 1. Answer

**The note's finding holds, and Lean now proves it for tables with the pairs in order.** The words are the tails of orders, their letters the fields that are left. A table is *tight* if, whichever letter is taken out of all its words, each word over the other letters comes out exactly once. It is *normalized* if it has the pair `xy` whenever `x` is before `y` in the alphabet.

1. **All tables are known** (`three`, `found_four`, `found_five`, `found_six`, with `search_exact`). There are exactly 1, 3, 21 and 6 normalized tight tables for three, four, five and six letters. These are the note's numbers.
2. **The signatures at places 1 and 3 never agree** (`signatures_apart`). One word is enough to see it. Each of the six tables has `abdef`, and none has `bcdef`. Without the unused letter both are `abcde`.
3. **Seven letters or more have no such table** (`no_seven`). So a list of tails that meets REP46's condition for seven fields, with the pairs in one order, has at least 1,958 members (`more_than_least`).

**What is assumed.** That the pairs are in one order. The note argues that each tight table has such an order, up to names. This is part of REP61 and not proved here. Until then the bound 1,958 is proved for lists with ordered pairs only.

**Two definitions.** `Search.Tight` is a predicate on words. REP61, which landed first, has `Tight` for lists, with the empty tail and without repetitions. They were written independently, as the brief asks, and this step uses nothing of REP61.

**Axioms.** `propext` and `Quot.sound` at most, pinned for the headline theorems.

## 2. The search

The note chooses a table for each five of the six letters, 148,485 choices that fit together, and then fills in the rest. This would need a proof about how the parts fit. The search here is simpler and shorter.

* A *demand* is a letter and a word without it. A tight table has exactly one word for each demand. For six letters there are 1,956 demands.
* The search takes a demand that isn't served, and tries each of the at most seven words that serve it. A word that shares a demand with the words that are there is left out.
* Which demand comes next is the **certificate**, a list of numbers. For six letters it has 15,656, in the test module.

**Why nothing is skipped** (`search_complete`). Take any normalized tight table. It has a word for the demand that is taken. That word can't share a demand with another word of the table. So the table is still possible in one of the next states (`fits_push`). The search keeps all states on a stack and doesn't end while one is left. The proof holds for *every* certificate. A bad one makes the search fail or take longer.

**Why nothing is added** (`search_tight`). A state is returned only when all demands are served, and its words share none. So `search_exact` says: the tables returned are exactly the normalized tight tables.

A state is one number. It has a bit for each demand that is served and one for each word that is there, so the kernel compares states with a few operations on large numbers. The numbering of words is checked (`Setup.Good`), not trusted.

| Letters | Entries of the certificate | Tables | Time in the kernel |
| ---: | ---: | ---: | ---: |
| 3 | 3 | 1 | under 0.1 s |
| 4 | 18 | 3 | under 0.1 s |
| 5 | 584 | 21 | about 1 s |
| 6 | 15,656 | 6 | 51 s |

These are single runs. The brief allows for isolating the case of six if a full replay is too costly. That wasn't needed. `found_six` is one `decide +kernel` under the normal limits, and its module builds in about a minute.

## 3. Seven letters

Take a normalized tight table over `a` to `g`. The words without `a` are a tight table over `bcdefg` (`Tight.onto`). Its third letter is `d`, so it has the word `bcefg`. The words without `d` are one over `abcefg`. Its first letter is `a`, so it does *not* have `bcefg`. The table can't both have and not have this word. For more letters the same holds for the first seven.

## 4. Controls

* **A lost branch** (`lost`, `lost_end`). Without any one of its 18 entries, the certificate for four letters makes the search fail or still gives all three tables. Cut short anywhere, it fails.
* **Wrong entries** (`served`, `early`). A demand that is served already is refused, and so is a table with an open demand.
* **A repeated deletion** (`repeated`). No word can be added to a tight table, whichever it is.
* **The right numbers and a collision** (`collision`). In a table for four letters `cba` is replaced by `abc`. It has as many words of each length as before and all pairs in order, and isn't tight.
* **The assumption** (`reversed`). With the names the other way round the table for three letters is tight and not normalized.
* **Without Lean.** `scripts/rep62/tables.py` finds the same numbers by a search of its own, without the note's parts and without the certificate. It rechecks each table, and prints them with `--print`. It also finds other places without a common signature: 1 with 3, 4, 5 and 6, 2 with 5 and 6, and 3 and 4 with 6.

## 5. What is left

* **The order of the pairs** (REP61). With it `no_seven` holds for every tight table, and 1,958 tails and 6,397 orders become lower bounds for the condition of REP46.
* **The least number for seven** isn't known. This step gives no table for seven.
* **Not covered:** families that decide without meeting the condition. REP54 (PR 835) has the converse, and it isn't used here.
* **Reuse.** `search` works for any setup of words. For seven letters without the pairs the certificate would be far longer. The restriction makes this unnecessary.
* **No use in the command.** No executable procedure changes.

## 6. Checks and reproduction

On the base above, and again after merging main with REP61, all with success: `lake build --wfail`, `lake build --no-build --wfail`, `lake test`, `lake exe coverage`, `lake exe inventory`, the scripts `check-{owner-imports,source-deps,forbidden,guard-order,classical,compat,trace}.sh`, `gen-e3-company.py --check`, `import-bounds.py` and `value_readers.py`. The self-tests are left to CI.

```text
lake build Cleap.Tests.REP62Six
python3 scripts/rep62/tables.py             # the tables, by another search (9 s)
python3 scripts/rep62/tables.py --modules   # the certificates in the modules are those that certificate.rs finds (needs rustc)
```

Machine: four cores of an Intel Xeon at 2.1 GHz, 15 GB of memory, Linux.

**Shared files changed:** none. The four modules are registered as examples, each by a file of its own. No declaration is generated. No production, CI, command or policy change.
