# Report: step REP150 (an absent list of three fields)

29 December 2026 · Claude for Timothy Barbour · Brief `doc/TASK-LEAN-AFTER-1314.md` (PR 1379) · Base `5a3df3da925f27308e7ec899c02aec2e32423e3e` · Lean 4.36.0 · Modules `Cleap/Bridge/REP150Learn.lean`, `Cleap/Bridge/REP150Kinds.lean`, `Cleap/Tests/REP150Six.lean` · Trace [REP150](../trace/REP150.md)

## 1. Answer

The review's reconstruction is right, and the part that the seven-field case needs is now proved.

* **Six fields** (`no_near`). A table that lacks a list `p` of three fields doesn't lack another list of three or four fields of which one or two aren't in `p`.
* **Seven fields** (`with_three`). If one of three absent lists has three fields, the two others have five each: those three, and two of the four other fields. No other field is in both.
* **17 of the 23 triples of lengths of step REP141 are left** (`sizes`). (3, 3, 3), (4, 3, 3), (5, 3, 3), (4, 4, 3), (5, 4, 3) and (6, 4, 3) are out, so (5, 5, 3) is the only triple with a 3. Together with step REP147, which takes three others, 14 are left. That join isn't in this step, because REP147 isn't merged.
* **All eleven proposed survivors are possible** (`possible`): each has a table, which the kernel checks. The disjoint one is `3, 4, 5`, and the long ones have five or six fields.

No bound changes: seven fields need 6,399 to 6,427 orders.

**Axioms.** `propext` and `Quot.sound` at most, pinned.

## 2. The kinds

Step REP141 counted 178 pairs of `0, 1, 2` and another list, up to names and reading backwards. If the other list has three fields too, the two can also change places. Then there are **175** (`counted`): `0, 3, 1`, `2, 0, 3` and `3, 0, 4` are pairs that were counted twice.

| Of 175 kinds | Number | Evidence |
| --- | --- | --- |
| refuted | 44 | 42 certificates, and `four_none` for `0, 1, 2, 3` and `0, 1, 3, 2` |
| possible | 11 | a table for each, `lacksAll` |
| open | 120 | step REP141's solver found no table; no proof here |

The open ones have five or six fields, or none outside `0, 1, 2`. The seven-field case doesn't need them: the restriction in `no_near` is the weakest that gives `with_three`. A list of five fields could only be excluded where it has all three, and that is where a possible kind is.

## 3. The method: a search that keeps what it has refuted

The certificates of step REP128 are trees. For these pairs such trees are too long for the kernel. `Cleap/Bridge/REP150Learn.lean` lets the search use **lessons**: a set of words that no table has together. When a state is refuted, only some of its words were used, and these are the lesson. A lesson also holds under other names of the fields, if the renaming only exchanges the absent lists.

* A certificate is a list of numbers. Each says at which demand to go on, or which lesson to use, and under which names.
* The kernel checks each lesson with those before it. The last one is the empty set, so there is no table (`none_left`).
* `Course.sound` is more general than this step needs: the first lessons can be premises. So a classification ("each table is one of these") can use the same checker.
* The 42 certificates have 384,671 steps. In samples they were about 20 times shorter than trees. A step takes about 1.5 ms in the kernel.

The program `scripts/rep150/search.rs` finds the certificates, and `write.py` writes the five modules from them. Nothing trusts either.

## 4. Controls

* **Five fields are too few** (`five_possible`): `0, 3, 4` and `0, 2, 3, 4` are refuted for six fields, and there is a table for each with five fields. So the number of fields matters, and `no_near` isn't a statement about the lists alone.
* **Mistakes are refused**: one step less (`lost_step`), another demand, or a lesson that isn't known yet (`wrong_step`), and a renaming that moves an absent list (`wrong_turn`).
* **Where the checker says nothing** (`same_demand`): for `0, 1, 3, 2` both absent lists serve one demand. The checker needs that they don't, so step REP110's `contexts` does these two lists.

## 5. What is left

The first unmet obligation is the triple (5, 5, 3): three common fields, and two of the four others in each long list. Step REP151 is about that. Then the triples with four fields or more, and the case with an empty list.

## 6. Checks and reproduction

On the base above, all with success: `lake build --wfail`, `lake build --no-build --wfail`, `lake test`, `lake exe coverage`, `lake exe inventory`, the scripts `check-{owner-imports,source-deps,forbidden,guard-order,classical,compat,trace}.sh`, `gen-e3-company.py --check` and `value_readers.py`. The self-tests are left to CI.

```text
lake build Cleap.Tests.REP150Six                      # about 17 minutes, 5 GB; one module after the other

rustc -O -o /tmp/search150 scripts/rep150/search.rs   # only to find the certificates again: 40 minutes
/tmp/search150 WIDTH SCALE DIRECTORY TAG < lines.txt  # lines like 012,034; the ten settings are named in the program
python3 scripts/rep150/write.py DIRECTORY
```

**Shared files changed:** none. No declaration is generated. No production, CI, command or policy change.
