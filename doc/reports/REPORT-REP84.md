# Report: step REP84 (two tails too many, seen on fewer fields)

27 December 2026 · Claude for Timothy Barbour · Brief REP84 of the work packages after #928 (`TASK-LEAN-AFTER-928.md`, #976) · Base `99c108b08b7df4d6e8ce510848fa3f3f67c6625b` (`main` with #970, which has step REP71) · Lean 4.36.0 · New module `Cleap/Bridge/REP84Faces.lean` · Tests `Cleap/Tests/REP84Supports.lean` · Trace [REP84](../trace/REP84.md)

## 1. Answer

A table has the *surplus* `p`, `q` if, without any field `m`, its tails are the lists over the other fields, once each, and `p` and `q` without `m` once more. That is the brief's assumption. **On fewer fields, exactly those of the two lists are left that lie over them** (`Surplus.keep`): leave out, whole, every tail with another field, and the rest is a table for the smaller set with this surplus.

**The faces.** Take away one field `x` of five or more (`faces`, and `seven` for the case of 1,959 tails):

| `x` is in | What the face is |
| --- | --- |
| both `p` and `q` | tight: the least size |
| one of them | one tail too many, and the other list is its extra list in the sense of step REP71 |
| none | two tails too many, with the same `p` and `q` |

So a six-field face of a seven-field table **must be tight exactly if its missing field is in both lists** (`face_tight`). If `p` or `q` is empty, no face is.

**Leaving out a tail** `v` of the table. For five fields or more the rest still meets the condition of step REP46 exactly if `v` is `p` or `q`, and the empty tail is still there (`erase_passes`). Then the surplus is the other list (`Surplus.erase`).

Nothing here says that `p` or `q` is in the table. `absent` is a table in which neither is.

All of this is proved. Most of it holds for a surplus of any number of lists. **Axioms:** `propext` and `Quot.sound` at most, pinned for three theorems.

**About the base.** The brief gives #920. I took #970, a later `main`, for step REP71's counting lemmas and its extra list. Nothing pending is used, nothing of REP81 or REP82.

## 2. Why

* **Fewer fields.** For `m` in the smaller set, a tail lies over that set exactly if it does without `m`. So "leave out whole tails" and "erase `m`" can be done in any order (`keep_map`). Left out on both sides of the assumption, the demands of the smaller set remain, once each, and the lists of the surplus over it.
* **Sizes.** With two fields or more the size is the least one plus the number of lists left (`Surplus.size`). This gives the "only if" for tight faces. With one field left the least size is another number, since a table with the empty tail alone never tests that field.
* **Leaving out `v`.** The demand `v` without `m` is met once more only if some list of the surplus is the same without `m` (`free_iff`). That may be `p` for one field and `q` for another. With five fields one of the two serves for three, and three determine a list.

## 3. Examples and controls

Two lists added to step REP46's table for four fields, and their surplus on all four faces: the same two fields, no field in common, one in the other, one field in common, one list empty, both empty, the same list twice. With two lists over all four fields **every face is tight and the table isn't** (`all_tight`). So tight faces alone don't show that a table is.

* **`absent`**: 18 tails with the surplus `d b a` and `d c a`, and neither is a tail. The faces without `a` and without `d` are tight. No tail can be left out.
* **`other_two`**: with four fields a tail can be left out that is neither of the two lists. So five can't be made less in `erase_iff`.
* **`last_empty`**: the empty tail is the surplus, and all demands are met without it. It has to stay all the same, for the result alone.
* **`short`**: a table that lacks a demand has no surplus at all.
* **`damaged`**: with `d` erased from the tails, in place of leaving them out whole, the count is wrong.

`scripts/rep84/faces.py` shares no code with Lean. It goes through all 2,145 pairs of lists for four letters on all 16 sets of letters. It leaves out every tail of every seventh of these tables, and of the table of `absent`.

## 4. What it is good for, and what is open

For seven fields and 1,959 tails, if the surplus comes from two lists (REP81 and REP82 together are to show that):

* Every field that both lists have gives a tight table for the other six. Step REP62 has listed those.
* If a tail of the table is `p` or `q`, and the empty tail stays, 1,958 tails are enough. Then step REP71's two cases apply.
* The hard case is as for one extra list: neither is in the table, or the empty one is the only one that is.

Whether such a table exists is open, and this step gives no evidence either way.

## 5. Checks and reproduction

On the base above, all with success: `lake build --wfail`, `lake build --no-build --wfail`, `lake test`, `lake exe coverage`, `lake exe inventory`, the scripts `check-{owner-imports,source-deps,forbidden,guard-order,classical,compat,trace}.sh`, `gen-e3-company.py --check`, `import-bounds.py` and `value_readers.py`. The self-tests are left to CI.

```text
lake build Cleap.Tests.REP84Supports
python3 scripts/rep84/faces.py              one second
```

**Shared files changed:** none. The two modules are registered as examples, each by a file of its own. No declaration is generated, so there are no pins. No production, CI, command or policy change.
