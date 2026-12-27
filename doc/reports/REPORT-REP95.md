# Report: step REP95 (one absent surplus tail of three fields)

27 December 2026 · Claude for Timothy Barbour · Brief REP95 in `doc/TASK-LEAN-AFTER-976.md` (PR 1017) · Base `d4b040b4e08da41f331411834f5893cb8300a5ec` · Lean 4.36.0 · New modules `Cleap/Bridge/REP95{Walk,Reduce}.lean` · Tests `Cleap/Tests/REP95{Data,First,Last,Three}.lean` · Scripts `scripts/rep95/` · Trace [REP95](../trace/REP95.md)

## 1. Answer

**There is no such table, and Lean proves it.** Take six fields and 327 distinct tails, one more than the least number, with the empty tail among them. By step REP71 one tail `w` explains the surplus. If `w` isn't one of the 327, it has four fields or more (`missing_four`). So it never has three.

**The same holds for every larger number of fields** (`not_three`, `fields_four`), since the tails for fewer fields are such a table too (`Surplus.within`).

**For six fields, four is sharp.** For `w` with four, five and six fields there is a table each (`four`, `five`, `six`). So a tail over six fields can be the missing one **exactly if it has at least four of them** (`exactly`).

| Fields in the table | A missing tail of three fields | Source |
| ---: | --- | --- |
| 3 | 3 tables | `scripts/rep95/check.py` |
| 4 | 18 tables | the same; one is proved in REP74 (`four₃_ok`) |
| 5 | 360 tables | the same; two are proved (`not_for_five`) |
| **6** | **none** | **proved** (`not_three`) |
| 7 or more | none | proved (`not_three`); for seven this is a case of REP74, here without its premise |

The numbers of tables are for one fixed missing tail. **Six fields are the first number at which it fails.**

**Assumptions.** Nothing is assumed about pairs, names or directions. The empty tail must be among the tails, as the brief says. Two SAT solvers also found no table for six fields without this demand. Lean says nothing about that.

**Axioms.** `propext` and `Quot.sound` at most, pinned.

## 2. Which orders of the pairs extend

Let `a, b, c` be the missing tail. In each table the tails over these three fields are one of three sets.

| Pairs, and the tails with all three | 3 fields | 4 | 5 | 6 |
| --- | ---: | ---: | ---: | ---: |
| `ab`, `ac`, `bc` with `acb`, `bca` | 1 | 8 | 164 | 0 |
| `ab`, `ac`, `bc` with `bac`, `cab` | 1 | 8 | 164 | 0 |
| `ab`, `bc`, `ca` with `acb`, `bac` | 1 | 2 | 32 | 0 |

So **each order that is possible for three fields extends to four and five fields, and none to six.** The third one is a cycle. The first two are each other read backwards. The counts are the script's. That the last column is 0 is proved.

## 3. Why the search of step REP72 needed a change

A *demand* is a field `m` and a tail `u` without it. Its words are those that give `u` when `m` is erased. A table with one tail too many has one word for each demand, but two for the six demands of `w`. REP72's search relies on there being exactly one.

1. **Start with the double demands** (`contexts`). For each demand of `w` all choices of two words are tried. Those that give another demand two words are dropped at once. Out of 5,832 combinations 81 are left.
2. **Then every other demand has one word**, and the search is like REP72's (`walk`). `walk_sound` holds for each certificate. A poor one makes the check fail, and can't lose a table.
3. **Names** (`named`). The fields of `w` become 0, 1, 2. The other three become 3, 4, 5 in the order in which their pairs run.
4. **Direction** (`normal_of`). A table with the tail `2, 0, 1` is read backwards, and then doesn't have it. This leaves 54 of the 81 starts.

**The size.** The 54 certificates have 28,412 steps. One start alone has 17,907: `w` is `0, 1, 2`, the pairs run forwards, and all of `0 3 1 2`, `0 4 1 2`, `0 5 1 2`, `0 1 2 3`, `0 1 2 4`, `0 1 2 5` are there. Half of the others have fewer than 50 steps. The kernel takes about 90 and 50 seconds for the two modules, which are built at the same time.

**The five-field tables weren't needed.** The brief suggests to put a table together from those of step REP62. I counted 29,786 ways in which three five-field tables fit. The direct search has fewer steps in total than there are such ways.

## 4. Evidence

| Search | Written from | Result |
| --- | --- | --- |
| Lean, `not_three` | the definitions of REP74 | none, proved |
| `scripts/rep95/check.py` | the definitions, no shared code | none, 179,718 steps |
| two SAT solvers with two encodings, before this step (not in the repository) | the brief | none |

## 5. Controls

| Control | Result |
| --- | --- |
| A surplus tail `0, 1, 2` that is there (`present_three`) | possible, with each of REP74's six tables |
| Five fields (`not_for_five`) | a tail of three can be missing |
| A certificate of 28 steps without one step (`lost`) | refused, but for step 15, which it doesn't need |
| A start without a certificate (`left_out`) | refused |
| A start without one word of a double demand (`open_demand`) | refused |
| A third word for a double demand (`third`), a second one for another demand (`second`) | refused |
| No choice of direction (`both_ways`) | 81 starts instead of 54 |

## 6. Limits

* **A study of tables.** It changes no bound for orders. Six fields still have the least number 326, which REP61 and REP62 are about.
* **Longer absent tails.** For seven fields, that a tail of four fields or more can't be absent still rests on REP74 and its premise, that the six normal tables for six fields are all. For three fields the premise isn't needed any more.
* **Stored certificates.** `Cleap/Tests/REP95Data.lean` holds about 90 KB that `certificate.rs` can make again in 16 seconds. A search inside Lean at compile time, as in REP74, would avoid the file. I didn't measure how long it would take.

## 7. Checks and reproduction

On the base above, all with success: `lake build --wfail`, `lake build --no-build --wfail`, `lake test`, `lake exe coverage`, `lake exe inventory`, the scripts `check-{owner-imports,source-deps,forbidden,guard-order,classical,compat,trace}.sh`, `gen-e3-company.py --check` and `value_readers.py`. The self-tests are left to CI.

```text
lake build Cleap.Tests.REP95Three
python3 scripts/rep95/check.py                 # about half a minute
rustc -O -o /tmp/certificate95 scripts/rep95/certificate.rs && /tmp/certificate95
```

**Shared files changed:** none. The six modules are registered as examples, by a file each in `Audit/examples/`. No production, CI, command or policy change.
