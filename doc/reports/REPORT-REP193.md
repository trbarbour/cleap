# Report: step REP193 (two absent lists of four fields)

31 December 2026 · Claude for Timothy Barbour · Brief REP193 in `doc/TASK-LEAN-AFTER-1570.md` (PR 1635) · Base `e09f24f230f2c1b1ced7ee339ba192b522900799` (#1659) · Lean 4.36.0 · Tests `Cleap/Tests/REP193*.lean`, result in `REP193Four.lean` · Trace [REP193](../trace/REP193.md)

## 1. Answer

A table for six fields lacks just two lists `p` and `q`, and each has four fields. All 192 cases of the note are decided, with fields of any type:

| Common fields | Cases | Searched, one for each class | Left, if `p` is `0, 1, 2, 3` | Theorem |
| --- | ---: | ---: | --- | --- |
| 3 | 96 | 32 | none | `three_shared` |
| 2 | 72 | 25 | `4, 0, 5, 2` and `1, 4, 3, 5` | `two_shared` |
| 4 | 24 | 12 | `1, 0, 3, 2` | `four_shared` |

**The note's three survivors are right.** Each has a table (`possible`), so nothing more can be excluded (`sharp`).

For seven fields: if just two of the absent lists lack a field and both have four fields, they don't share just three (`not_three`).

No bound changes: seven fields need 6,400 to 6,427 orders.

**Axioms.** `propext` and `Quot.sound` at most, pinned.

## 2. The argument

1. **Names and classes.** Step REP191's `only_of` turns `Only a b c qs` into finitely many refutations. Reading all tails backwards and exchanging `p` and `q` are built in, so 71 classes stand for the 192 cases. Two of these classes are the survivors.
2. **Refutations.** Step REP192's search `Full.refutes` checks a certificate for each of the 69 other classes. It also takes lists that serve the same demand, such as `0, 1, 3, 2`, and equal lists. So no case needs another method.
3. **Certificates.** They have 726,090 steps together, from 17 for `3, 2, 1, 0` to 63,056 for `0, 1, 4, 3`. They are plain trees. Keeping refuted states, as step REP150 does, saved only about 3 per cent on a sample of twelve, because the search looks ahead at every demand.

**A way that didn't help enough.** Once the words of four fields are known, most tables are refuted in about 50 steps, and for `0, 4, 2, 1` only one choice of these words is left. But finding the possible choices takes most of the steps, in whatever order the search goes.

## 3. Controls

* **`equal_lists`**: `p` and `q` aren't the same list. This is one of the 24 cases with four common fields.
* **`backwards`**: `4, 0, 5, 2` and `1, 4, 3, 5` turn into each other. `1, 0, 3, 2` turns only into itself. None of them is covered by the refutations.
* **`classes`**, `needs_refutation`: no class is searched twice, and without one of the refutations the cases aren't covered.
* **`five_fields`**: with five fields, `0, 1, 2, 3` and `0, 1, 2, 4` can both be absent. So the number of fields matters.
* **`lost_step`**, `other_list`: a certificate is refused without its last steps, and for another list, whether that has a table or not.

## 4. For the join and step REP195

`three_shared`, `two_shared` and `four_shared` are the common wording's `Only 4 4 3 []`, `Only 4 4 2 [[4, 0, 5, 2], [1, 4, 3, 5]]` and `Only 4 4 4 [[1, 0, 3, 2]]`. Step REP195 can take them as premises. **First unmet obligation**: which patterns of step REP186A they exclude together with the other groups.

## 5. Checks and reproduction

On the base above, all with success: `lake build --wfail Cleap.Tests.REP193Four`, the scripts `check-{owner-imports,source-deps,forbidden,guard-order,classical,compat,trace}.sh`, `gen-e3-company.py --check`, `import-bounds.py` and `value_readers.py`. The full build and the self-tests are left to CI.

The kernel takes about 7 minutes of processor time in six modules, which can be built side by side. Each has three to six proofs and needs up to 5.5 GB. A proof with 30,000 steps takes about 20 seconds, of which more than half goes into the masks of the words. The certificates for `0, 1, 4, 3` and `0, 1, 2, 4` are longer, 63,056 and 56,663 steps. Each is cut into three parts of 14 to 16 seconds, where few states are open (`cut_sound`).

```text
rustc --edition 2021 -O -C target-cpu=native -o /tmp/search193 scripts/rep193/search.rs
/tmp/search193 70 < scripts/rep193/pairs.txt > /tmp/c70     # two minutes; 749,939 steps, and a table for the two other classes
python3 scripts/rep193/write.py /tmp/c70                    # with files for more settings it takes the shortest for each pair
```

The certificates in the modules are the shortest from ten settings and two variants of the search. Nothing relies on these programs.

**Shared files changed:** none. No declaration is generated. No production, CI, command or policy change.
