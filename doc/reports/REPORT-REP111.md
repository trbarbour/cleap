# Report: step REP111 (the empty list as an extra list)

27 December 2026 · Claude for Timothy Barbour · Brief [REP111](../TASK-LEAN-AFTER-1033.md) · Base `b19ded70933e805712f383c5b68402905aaaf960` (#1143) · Lean 4.36.0 · Modules `Cleap/Bridge/REP111{One,Free}.lean` · Tests `Cleap/Tests/REP111{First,Others,Six,Empty}.lean` · Trace [REP111](../trace/REP111.md)

## 1. Answer

**With seven fields or more this case is void.** No table without repeated tails has the empty list and an absent list `p` as its two extra lists, whatever the length of `p` (`empty_void`). The brief asked for a restriction on the length of `p`. The restriction is that no length is possible.

**So for any 1,959 tails that are enough for seven fields**, once repetitions are removed, both extra lists are absent and neither is empty (`seven`). Whether 1,959 tails can be enough is still open. The bounds stay at 6,398 and 6,433 orders.

**For five fields such a table exists** (`five`, REP100's table). So the number of fields matters. For six fields the question is open.

**Axioms.** `propext` and `Quot.sound` at most, pinned.

## 2. Which arrangements of six fields remain

Take the tails without the empty one, and leave out those with a letter of `p`. What is left is a table for six fields of the kind that step REP72 studied: each deletion is bijective, and the empty word isn't there (`Lone.face`). In such a table exactly one of any three letters is in the middle. An *arrangement* says which one, for all 20 triples.

**Only one arrangement remains, up to names** (`has_real`). It is the same in both directions, and has 90 forms (`kinds_count`).

* REP72 refuted twelve sets of words. Four more arrangements had to be refuted (`first`, `others`: 177 items with certificates).
* A search with 39 items then shows that each table has the arrangement `real`. This search treats `real` as refuted, although it isn't, and so shows that no table is without it. `Cleap/Bridge/REP111Free.lean` proves that this is sound.

## 3. Why no length is possible

| Fields of `p` | Reason | Fields of the table |
| --- | --- | --- |
| 0 | the word of one letter would be there twice | any |
| 1 | `p` would be a tail, as every single letter is | any |
| 2 | by the arrangements, some `y` is in the middle of `1, y, z` and of `0, y, z` (`no_two`), and then no tail gives `y, z, 0` without `1` (`Lone.not_middle`) | seven |
| 3 | two of the tails that `p` requires are the same without its first letter (`Lone.not_three`) | any |
| 4 or more | the arrangements without four of the letters of `p` never agree on the letters that they share (`no_four`) | seven |

With eight fields or more, seven of them, among these the ones that the argument uses, are enough.

The review expected REP93's support counts to force the short tails. They do so for one letter. For two and three the order of the letters is needed as well.

## 4. Controls

* **The finite checks aren't empty.** Two arrangements agree in 90 cases (`two_left`), and three in twelve (`three_left`). So `p` with three letters really needs its own argument.
* **Fewer fields**: a table for five fields with `p = 0 1 2 3 4`, and one for four fields with `p = 0 1` (`five`, `four`).
* **Absence is needed**: a table where `p` has three letters and is a tail (`present`).
* **The certificates**: with `real` or any of the four new arrangements spoiled, the check fails (`needed`). It fails too without an item (`lost`).
* `scripts/rep111/gluing.py` counts the arrangements again without Lean: 90, then 90, 12 and 0 for two, three and four faces.

## 5. Cost

| Module | Time | Memory |
| --- | --- | --- |
| `REP111First` | 3 min | 5 GB |
| `REP111Others` | 2.5 min | 6 GB |
| `REP111Six` | 0.5 min | 3 GB |
| `REP111Empty` | 1.5 min | 5 GB |

In one piece `First` took 12 GB and `Others` 14 GB, because the kernel keeps what it has computed until a proof is done. They are checked in parts now (`part`), one after the other. That takes about a minute longer in each.

## 6. What is left

* **Joining this with REP109**, once both are in `main`: its case `one` goes away, and two absent lists remain. This step doesn't import REP109, as the brief asks.
* **Six fields with an empty extra list** is the first obligation that isn't met. The argument needs seven, because it compares tables for six fields. My search outside Lean found no table where `p` has five fields or fewer, and didn't decide six. Nothing here relies on that.

## 7. Checks and reproduction

On the base above, all with success: `lake build --wfail`, `lake build --no-build --wfail`, `lake test`, `lake exe coverage`, `lake exe inventory`, the scripts `check-{owner-imports,source-deps,forbidden,guard-order,classical,compat,trace}.sh`, `gen-e3-company.py --check`, `import-bounds.py` and `value_readers.py`. The self-tests are left to CI.

```text
lake build Cleap.Tests.REP111Empty
python3 scripts/rep111/gluing.py                            # a second
rustc -O -o /tmp/certificate scripts/rep111/certificate.rs  # finds the certificates again
/tmp/certificate first                                      # a minute; also: others, all
```

**Shared files changed:** none. The modules are registered as examples by files of their own. No declaration is generated. No production, CI, command or policy change.
