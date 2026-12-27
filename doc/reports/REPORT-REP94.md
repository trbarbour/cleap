# Report: step REP94 (at most four tight faces)

27 December 2026 · Claude for Timothy Barbour · Brief [REP94](../TASK-LEAN-AFTER-976.md) · Base `d4b040b4e08da41f331411834f5893cb8300a5ec` (`main` with #1005) · Lean 4.36.0 · Tests `Cleap/Tests/REP94Four.lean` · Trace [REP94](../trace/REP94.md)

## 1. Answer

**At most four faces are tight together, and four are possible.** Take any set of tails for seven fields. Its *face* without the field `m` has the tails that don't contain `m`. Of the seven faces no more than four are tight tables for the other six fields (`four`). So five are excluded.

The set may be anything. Nothing is assumed about surplus or absent tails, or about its size. The theorem has no premise about tables: REP62 supplies that the six normal tight tables for six fields are all there are (`complete`).

**Four faces look like one of two things** (`two_kinds`). The fields have an order in which the missing ones are

* the second to the fifth, and the faces are the four tables of `early`, or
* the third to the sixth, and the faces are the four tables of `late`.

Each has 973 tails in its four faces (`sizes`), and each is the other one read backwards (`mirror`). Both are there, with these four tight faces and no other (`reached`).

**Axioms.** `propext` and `Quot.sound` at most, pinned for every theorem.

## 2. The proof

1. **What faces have in common** (`Faces.once`). Two tails that are the same without `m` are the same, if both lack another field whose face is tight. So two faces can clash.
2. **The renaming** (`Faces.named`). One missing field gets the last name, and the pairs of the others run forwards. REP74 has this for a table without a tail. Here it is proved for the faces alone.
3. **The lists of REP74** (`Faces.covers`). REP74 checked in the kernel which copies of the six tables go together, and gave a clash for each list that it left out. Its proof speaks of a table without a tail. The clashes need step 1 only, so its checks (`plan_ok`) hold here without running anything else. For five faces no list is left.

`at_most_four` is for `n + 1` fields and any tables, with `Complete` and the checks as premises. `four` is the case of seven fields, without them.

## 3. The same count without Lean

`scripts/rep94/faces.py` tries each of the six tables under all 720 names for each face, and compares whole sets of tails. The first face is a normal table.

| Tight faces | Choices that go together | Sets of missing fields |
| --- | --- | --- |
| 2 | 172 | 6 |
| 3 | 430 | 7 |
| 4 | 8 | 2 |
| 5 | 0 | 0 |

The 8 fall into the same two kinds, 4 each. 172, 430 and 8 are also the numbers in REP74's lists. The tables come from the search in `scripts/rep74/check.py`.

## 4. Controls

* **One field less** (`all_six`). For six fields all six faces can be tight. So the bound is about seven fields.
* **A further tail** (`spoiled`). With `[2, 1]` next to `[1, 2]` only the faces without one of these two fields can still be tight.
* **A wrong table** (`swapped`). With two tables exchanged the check of a face and the check of the kinds both fail.
* **A kind left out** (`one_kind`). Neither kind is enough alone.

## 5. The check of `complete`

`complete` needs that the six tables differ. Comparing their tails in pairs took the kernel more than 14 GB, which was too much for this computer. `Cleap/Bridge/REP94Marks.lean` makes each list of tails one number with a bit for each tail. The same facts then take 3 seconds. REP89's own proof of `complete`, which isn't in `main` yet, has the old form and should get this one.

## 6. What it is for, and what is left

* **Two surplus tails.** The review says that a face of a table with two extra lists is tight exactly if its missing field is in both. If so, the two have at most four fields in common, and with four the 973 tails of the faces are known. That join isn't made here.
* **Which sets of fewer faces** go together is in REP74's lists (`Faces.covers` gives them for two and three faces). I haven't sorted these into kinds.
* Nothing is said about faces that are nearly tight.

## 7. Checks and reproduction

On the base above, all with success: `lake build --wfail`, `lake build --no-build --wfail`, `lake test`, `lake exe coverage`, `lake exe inventory`, the scripts `check-{owner-imports,source-deps,forbidden,guard-order,classical,compat,trace}.sh`, `gen-e3-company.py --check`, `import-bounds.py` and `value_readers.py`. The self-tests are left to CI.

```text
lake build Cleap.Tests.REP94Four    # under a minute, after REP62 and REP74
python3 scripts/rep94/faces.py      # half a minute
```

**Shared files changed:** none. The modules are registered as examples by files of their own. No declaration is generated. No production, CI, command or policy change.
