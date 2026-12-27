# Report: step REP74 (a second search for an absent tail)

26 December 2026 · Claude for Timothy Barbour · Brief REP74 in `doc/TASK-LEAN-AFTER-867.md` (PR 928) · Base `a5558f9c` (#926), which contains REP61 · Lean 4.36.0 · New modules `Cleap/Bridge/REP74{Table,Check,Sound,Reduce,Find}.lean` · Tests `Cleap/Tests/REP74{Plan,First,Last,Absent}.lean` · Script `scripts/rep74/check.py` · Trace [REP74](../trace/REP74.md)

## 1. Answer

Take seven fields and a table with one tail more than the least number, so that one tail `w` may be absent and its demands are met twice. **Then `w` is the empty tail.** The review's case A is confirmed: no such table lacks a tail with fields in it.

| Result | Status | Where |
| --- | --- | --- |
| Only the empty tail can be absent, **if the six normal tight tables for six fields are all there are** | proved | `only_empty` |
| The absent tail has no fields or at least three | proved, no premise | `Surplus.three` |
| The six tables exist: each is tight and in normal order | proved | `six_tight` |
| The six are all | exhaustive search in Python; a premise in Lean (`Complete six 6`) | `scripts/rep74/check.py` |
| 110, 100 and 2 ways for the faces to fit, and 1,308 attempts to complete them, all without success | exhaustive search in Python | `scripts/rep74/check.py` |
| With four fields there are tables without a tail of three and of four fields | proved by example | `four₃_ok`, `four₄_ok` |

**What is still missing** is the premise. REP62 (PR 884) is about exactly this, and hadn't landed when I started, so nothing here uses it. When it has, a short lemma can remove the premise.

**Axioms.** `propext` and `Quot.sound` at most, pinned.

**Independence.** I wrote the Lean check and the script from the definitions. They share no code with each other, nor with the programs of the review or of REP62. I read REP62's report for the size of its search.

## 2. The definition

`Surplus ws w xs` counts. For each field `m` and each list `u` over the other fields, the table `ws` has one tail that gives `u` when `m` is erased, and two if `w` gives `u` as well. The empty tail is there and `w` isn't. That a family of tests with 1,958 tails leads to such a table is not part of this step.

If `w` is empty, the definition contradicts itself, since the empty tail is there. So **the case of an absent empty tail is separate**. It is REP72's subject, and nothing here says anything about it.

## 3. From any table to finitely many cases

* **Faces.** Take a field of `w` and keep the tails without it. This is a tight table for the other six fields (`Surplus.face`), so up to names it is one of the six.
* **Names.** Name the first field of `w` 6. Name the others 0 to 5, in the order in which the pairs run on that face (`normal_form`). Then the face without 6 is one of the six tables as it stands. The face without another field `j` is one of the six with 6 put in at one of six places (`faces_there`).
* **The omitted middle field.** The review treats two situations: either the pairs of the three fields run in order, or the face without the middle field has the other two reversed. With the names above there is only one situation. A test of the reversed order is therefore not needed as a separate branch, and can't be forgotten.
* **Which faces fit.** For each choice of faces that is left out, the plan names two tails that clash. The kernel checks all of them (`plan_ok`).

| Fields of `w` | Ways to fit, review's count | Ways to fit, with these names | Attempts, review | Cases here |
| --- | --- | --- | --- | --- |
| 3 | 110 in order, 100 reversed | 430 (= 3 · 110 + 100) | 1,260 | 860 |
| 4 | 2 | 8 | 48 | 48 |
| 5 to 7 | 0 | 0 | 0 | 0 |

The script checks the review's numbers, and the theorem `counts` those with my names. The relation between 430 and 110 is an observation, not a theorem.

## 4. The contradiction for each case

A certificate is a list of demands. Each step asks one demand, and says which word is chosen for it. A word is impossible if a face or an earlier choice has met one of its demands. When no word is left for a demand, the branch is closed.

* **Some orders need one step.** Example: `w` is `6, 1, 0`. Two words other than `w` can meet the demand "`6, 1` when 0 is erased", and in each of the 74 cases the faces exclude at least one of them.
* **Only 2 of the 30 orders of three fields are hard,** `6, 0, 1` and `6, 4, 5`. Their largest cases have 582 and 699 steps, their 74 cases together 9,208 and 7,275, counted with repeats. For the order `6, 2, 3`, as a comparison, no case needs more than 9.
* **"At most two" is never used.** For the demands of `w` it is enough that there are at least two tails.
* **Each refutation leaves one field unused** that isn't in `w`. Cases that differ only in tails with this field then share their refutation. This doesn't show the same for six fields, because the faces come from tables for six fields, not five.

The kernel does the work with numbers: each demand that is met and each chosen word is one bit (`Cleap/Bridge/REP74Check.lean`). `Case.sound` proves that the check loses no table. The certificates aren't stored. A search in Lean finds them when the tests are compiled, and nothing depends on that search being right.

## 5. Checks that must fail

| Change | Result |
| --- | --- |
| A demand without one of its words (`omitted_branch`) | refused |
| A demand of the absent tail counted as met by one tail (`false_quota`) | refused |
| A second tail claimed for another demand (`false_second`) | refused |
| One case left out (`omitted_case`) | refused |
| One list of faces left out of the plan (`omitted_faces`) | refused |
| Four fields instead of seven (`not_for_four`) | the statement is false there |

## 6. Limits

* **The premise** that the six tables are all. The Python search supports it, and Lean doesn't know it here.
* **Seven fields.** The method takes the number of fields as a parameter, but the certificates are for seven.
* **Time.** The four test modules take about four minutes of processor time, about half of it in the kernel. The two hard orders are in modules of their own, so that they are compiled at the same time.
* **Trust.** The Lean results rest on the kernel only. The script's results rest on the script.

## 7. Checks and reproduction

On the base above, all with success: `lake build --wfail` (2,697 jobs), `lake build --no-build --wfail`, `lake test` (43,257 declarations audited), `lake exe coverage`, `lake exe inventory`, the scripts `check-{owner-imports,source-deps,forbidden,guard-order,classical,compat,trace}.sh`, `gen-e3-company.py --check` and `value_readers.py`. The self-tests are left to CI.

```text
lake build Cleap.Tests.REP74Absent
python3 scripts/rep74/check.py        # about 35 seconds on four cores
```

**Shared files changed:** none. The nine modules are registered as examples, by a file each in `Audit/examples/`. No production, CI, command or policy change.
