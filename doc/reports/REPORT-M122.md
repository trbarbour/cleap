# Report: step M122 (rows traced back when guards are left out)

27 December 2026 · brief: `doc/TASK-LEAN-AFTER-976.md`, M122 (PR 1017) · base: main d4b040b4, Lean 4.36.0 · theory: `Cleap/Bridge/M122Source.lean` · tests: `M122Client.lean`, `M122Tests.lean` · trace:
`doc/trace/M122.md`

**When guards are left out of a term, the rows that remain are exactly the original rows of the kept guards, in the same order, with the same coefficients and constants.** Each one's number and origin in the
original can be computed. This is proved for every choice of guards, for requests about every value and about one.

- **There is one exception, and it was a surprise.** If all guards are left out and a private number is bound right after them, that number moves to the front. Then the unknowns are numbered differently and new
  rows can appear. Section 3 has the example. One kept guard is enough to rule it out.
- **Rows have to be traced by position.** A search for the same coefficients and constant finds the wrong row for a repeated guard and for a swapped equation.
- **Nothing is proposed for a command.** No derivation is moved here and no message changes.

## 1. What is proved

`drop keep term` is the term with the kept guards. `rowPlaces` lists, for each of its rows, the row's number in the original.

| Theorem | It says |
| --- | --- |
| `tagged_drop` | The rows with their traced origins are the original's rows, filtered by "is this guard kept?" |
| `lookup` | Row `j` of the shorter term is row `rowPlaces[j]` of the original: same coefficients, constant and origin |
| `rowPlaces_rises`, `rowPlaces_all` | The order stays, no row is met twice, and every kept row is met |
| `ahead_back` | The way from the original to the shorter term and back ends where it began. A guard that is left out has no place |
| `tagged_drop_value`, `lookup_value` | The same with the equation of the requested value left out. It has a flag of its own and isn't counted as a guard |
| `tagged_rows`, `find_place` | These are the rows that step M23 checks a derivation against, and its check reads the same row at the new number |

An equation has two rows, "at most" and "at least". They are kept or left out together, and each keeps its side.

## 2. The cases of the brief

The query `twice` has the guards `w + 2u + 2v = p`, the same with its sides swapped, `u ≤ v`, `u ≤ v` again, and `u = w + 1`. With the equation of the value that makes ten rows, 0 to 9.

| Left out | Rows of the original that remain | A search by content |
| --- | --- | --- |
| the first `u ≤ v` | 0 1 2 3 **5** 6 7 8 9 | finds row 4, which is gone |
| the second `u ≤ v` | 0 1 2 3 **4** 6 7 8 9 | finds row 4, right |
| the first equation | **2 3** 4 5 6 7 8 9 | finds rows 1 and 0, which are gone, on the other side |
| the first `u ≤ v` and the value's equation | 0 1 2 3 5 6 7 | |
| every guard | 8 9, the value's equation | |

The numbers of rows are also computed for all 32 choices of guards, with and without the equation.

## 3. The exception

`late` binds `x`, demands `x ≤ 3`, and only then binds `y`, with `y ≤ x`. The table reads only the guards before the second binding, so the request has one unknown and one row. Without `x ≤ 3` the binding of `y`
stands at the front. Now there are two unknowns, and `y ≤ x` is a leading guard with a row that the original doesn't have.

So the theorems have a condition, `Clear`. It holds if one guard is kept (`clear_of_kept`), or if anything but the binding of a private number follows the guards (`clear_of_after`). It holds for every choice in
`twice`.

This isn't a fault of a rule or a command: neither leaves out guards.

## 4. Beside other steps

- **M108** (PR 996, not in this base) moves a derivation when the guards that it doesn't need are *replaced*. The number of guards stays the same there. Here guards are *deleted*, and only the rows are traced. This
  step doesn't import M108.
- **M98** says for one term which guard is behind each row. This step carries that over to the shorter term.

**First unmet obligation:** moving a whole derivation along `rowPlaces`. `find_place` is the part of it about rows. A refusal would still name the shorter term's row number, so it has to be traced back before it is
shown.

## 5. How to check it

`lake build Cleap.Bridge.M122Tests`. Nothing was measured. No command, table, rule or default changes.
