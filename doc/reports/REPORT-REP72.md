# Report: step REP72 (the empty tail is never the one surplus tail for seven fields)

26 December 2026 · Claude for Timothy Barbour · Brief [REP72](../TASK-LEAN-AFTER-867.md) · Base `a5558f9c` · Lean 4.36.0 · New modules `Cleap/Bridge/REP72Family.lean`, `Cleap/Bridge/REP72Search.lean` · Tests `Cleap/Tests/REP72{Small,Example,Six,Seven}.lean` · Trace [REP72](../trace/REP72.md)

The brief and the note `NOTE-ONE-EXTRA-TAIL.md` come with PR 928.

## 1. Answer

**Case B of the note is impossible, and Lean proves it.** The words are the tails of orders, their letters the fields that are left. A table has *bijective deletions* if, whichever letter is taken out of all its words, each word over the other letters comes out exactly once.

1. **No such table without the empty word exists for seven letters or more** (`no_seven`). For seven the brief asked for a construction or a finite obstruction. It is an obstruction.
2. **So the empty tail is never the one surplus tail** (`no_empty_surplus`). No list of tails without repetitions gives each tail over the other fields once, whichever field is erased, and the empty tail once more.
3. **Both forms are equivalent** (`surplus_empty_iff`), for any number of letters. A list without repetitions has the empty tail as its one surplus exactly if it has the empty tail, and its other tails have bijective deletions. That the empty tail must be there is proved, not assumed.
4. **For six letters there is one.** `example_real` checks 326 words that the review found. With the empty word they meet REP46's condition with 327 tails, one more than the least number (`example_covers`).

**What this gives for seven fields.** Of the two cases that the note leaves for 1,958 tails, B is settled. The bound doesn't rise by this step alone. It needs REP71 (the surplus fits one word), REP73 or REP74 (case A), and REP62.

**No order of the pairs is assumed.** There are no pairs at all (`Fam.no_pair`).

**Axioms.** `propext` and `Quot.sound` at most, pinned for the headline theorems.

## 2. The numbers

| Letters | Tables, other names counted apart | How |
| ---: | ---: | --- |
| 3 | 3 | proved (`three`) |
| 4 | 42 | proved (`four`) |
| 5 | 9,348 | in parts, see below |
| 7 or more | 0 | proved (`no_seven`) |

An *arrangement* says for each three letters which one is in the middle of the words of these three. For five letters, Lean proves that at most 201 arrangements are possible (`arrangements_five`), and that six of them have exactly 32, 8, 184, 10, 114 and 68 tables (`five`). The script finds that the 201 are these six under 60, 30, 15, 60, 30 and 6 names. The sum is 9,348 (`sum_five`). The script also counts the 9,348 directly. So this number is checked by a program, and its parts are proved.

## 3. Why seven is impossible

The plain search from five to six letters takes 3.6 million steps. The proof has about 12,000. Three things make it short.

* **Arrangements first.** Of the 81 arrangements of four letters 21 are possible. For six letters 14 are left, up to names, if each four of the letters have a possible one. Nine of the 14 are enough: `right₆` refutes them, and `right₇` shows that each arrangement of seven letters has an impossible four or one of these nine among its letters. The other five needn't be refuted. One of them does have tables.
* **What failed is used again.** If a branch fails, only some of its words are to blame. These words are kept as a refuted set. A later branch ends at once if it has them under any other names, or all of them backwards (`Refuted.onto`, `Refuted.back`). This is clause learning with symmetry. Without it the hardest arrangement takes 60,000 steps, with it 5,700.
* **Seven letters only for triples.** The step to seven uses words of at most three letters, 260 in all.

**The search** (`run`) is like that of REP62. A *demand* is a letter and a word without it. A table has exactly one word for each demand. The search takes an open demand and tries each word that serves it. Which demand comes next, and where a refuted set is used, is the *certificate*, found by `scripts/rep72/certificate.rs`. Nothing relies on this program. `run_sound` holds for every certificate: a poor one makes the check fail, and can't lose a table.

| Theorem | Sets refuted | Numbers in the certificates | Module builds in |
| --- | ---: | ---: | ---: |
| `right₆` | 57 | 10,144 | 57 s |
| `right₇` | 99 | 1,940 | 62 s, with the controls |

These are single runs on the machine below, under the normal limits.

## 4. Controls

* **A set that some table has can't be refuted** (`no_free`), by any certificate and with any refuted sets.
* **Each of the twelve arrangements is needed** by the certificate for seven (`needed`). It also fails without its first, 41st or 98th item (`lost`).
* **Names that aren't all different** or too few are refused (`not_two`).
* **A lost entry never loses a table** (`REP72Small.lost`): without any one entry the search for four letters fails or still ends with all 42.
* **Too early** (`early_served`): a table with an open demand and a demand that is served are refused.
* **Damage to the example** (`one_less`, `turned_not`): it isn't a table without any one of its words, nor with one word read backwards.
* **A tight table without its empty word** has one word too few (`tight_not`). So this case is really a different one from REP62's.

## 5. What is left

* **The bound 1,959 for seven fields.** It needs the other cases, see section 1.
* **The number for six letters.** The review counted 360 tables, one up to names and direction. Lean proves that there is one, not how many. This would need the five other arrangements, about 40,000 steps more.
* **No first obstruction in the proofs.** Two in the search were: the plain certificate for one arrangement was too long, and the bits of each word were worked out up to six times. The first led to the reuse of refuted sets, the second to a table that is looked up (`look_eq`).
* **Names.** The definitions about tables are in the namespace `Bij`, the search in `Reuse`, so other steps can use the same words.
* **No use in the command.** No executable procedure changes.

## 6. Checks and reproduction

On the base above, all with success: `lake build --wfail`, `lake build --no-build --wfail`, `lake test`, `lake exe coverage`, `lake exe inventory`, the scripts `check-{owner-imports,source-deps,forbidden,guard-order,classical,compat,trace}.sh`, `gen-e3-company.py --check`, `import-bounds.py` and `value_readers.py`. The self-tests are left to CI.

```text
lake build Cleap.Tests.REP72Small Cleap.Tests.REP72Example Cleap.Tests.REP72Seven
python3 scripts/rep72/tables.py             # the counts, by another search (6 s)
python3 scripts/rep72/tables.py --modules   # the certificates are those that certificate.rs finds (3 min, needs rustc)
```

Machine: four cores of an Intel Xeon at 2.1 GHz, 15 GB of memory, Linux.

**Shared files changed:** none. The six modules are registered as examples, each by a file of its own. No declaration is generated. No production, CI, command or policy change.
