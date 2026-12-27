# Report: step REP82 (two lists from what's left of them without each field)

26 December 2026 · Claude for Timothy Barbour · Brief REP82 of the work packages after #928 (`TASK-LEAN-AFTER-928.md`, #976), with the note `NOTE-TWO-SURPLUS-WORDS.md` of the same PR · Base `99c108b08b7df4d6e8ce510848fa3f3f67c6625b` (`main` with #970, which has step REP71) · Lean 4.36.0 · New module `Cleap/Bridge/REP82Pairs.lean` · Tests `Cleap/Tests/REP82Glue.lean` · Trace [REP82](../trace/REP82.md)

## 1. Answer

**The note's lemma holds, and it is proved in Lean** (`pairs_iff`). For each of seven or more fields, let two lists without that field be given, with no word on which is which. If any two of these pairs agree on what they share, there are two lists `p` and `q` that leave exactly these pairs. They are computed (`glue₂`), and they are the only ones, but for their order.

| Claim | Fields | Status |
| --- | --- | --- |
| Pairs that agree come from two lists | seven or more | proved (`glue₂_fits`) |
| The same for six | six | **false**, proved with the note's example (`six_no_pair`) |
| At most one pair of lists has given parts, but for the order | five or more | proved (`pair_unique`) |
| The same for four | four | **false**, proved with an example (`four_two`) |

So both numbers are the least possible. The note claims uniqueness for seven only.

Equal entries are allowed everywhere, and two equal lists count twice. `Same₂` is the same as a rearrangement of two-element lists (`same₂_iff_perm`), for a study that counts multisets.

**Axioms.** `propext` and `Quot.sound` at most, pinned for three theorems.

**About the base.** The brief gives #920. I took #970, a later `main`, because it has step REP71's `glue`, which joins the parts of *one* list. Otherwise this step would have had to repeat it. Nothing pending is used, and nothing of REP81.

## 2. The proof

1. **Tell the two apart** (`clue`). If some pair has two different lists, there are two fields `x` and `y` about which they say something different: which of them is there, or in which order (`eq_of_keep`). `clue` takes the first such case.
2. **All fields but `x` and `y`** are five or more. Erasing such a field changes nothing in what a list says about `x` and `y`. So in each of these pairs exactly one list says the same as the first list of the clue. It goes first. In this order the pairs agree list by list.
3. **The fields `x` and `y` themselves** are the step that the note calls missing. `vote` settles it: *if a pair agrees with five others, each time in one of two ways, and the five agree with each other, it agrees with all of them in the same way.* Three of the five agree in one way. For any other field `j`, erase one of these three as well. Then both ways of `j` give the same. Three erased fields determine a list, so the two ways are the same way.
4. **Glue** the first lists, and the second ones, with step REP71's `glue`.

Step 3 is shorter than the note's argument. It needs no second distinguishing feature, and it also gives uniqueness for five fields at once. The number seven is two fields of the clue and five that vote.

If no pair has two different lists, any order does.

## 3. Examples and controls

* **Equal entries** (`equal`), **the same fields in another order** (`order`), **one field more** (`support`), and lists that differ in everything (`mixed`). In all of them every other pair is given the other way round, and `glue₂` computes in the kernel.
* **A collision after one deletion** (`collide`): the lists of `order` are the same without `0`, and without `1`.
* **The fields of the clue** (`anchors`): the pair of one of them is given the wrong way round, the clue doesn't help with it, and it comes out right.
* **Six fields** (`six_agree`, `six_none`): the note's pairs. That no list fits is shown from three of the six pairs, not by going through the 1,957 lists.
* **Four fields** (`four_two`): `abcd` with `badc`, and `abdc` with `bacd`, have the same parts.
* **Spoilt** (`spoilt`): one entry changed, and the pairs don't agree.
* **An importing client** (`seven`).

`scripts/rep82/pairs.py` shares no code with Lean. It goes through all pairs of lists of three, four and five letters. There are 7 and 6 ambiguous families for three and four, and none for five. It checks the six pairs against all 1,957 lists. It also finds 20,000 pairs of lists for seven letters again from their parts. That last part is a sample.

## 4. What this doesn't say

* **Nothing about tables yet.** That the two lists left over in a table with two tails too many do agree is REP81. That a table with 1,959 tails exists or doesn't is open.
* `p` and `q` need not be in the table.
* For six fields the example is one of pairs only. Whether such pairs come from a table is REP83.

## 5. Checks and reproduction

On the base above, all with success: `lake build --wfail`, `lake build --no-build --wfail`, `lake test`, `lake exe coverage`, `lake exe inventory`, the scripts `check-{owner-imports,source-deps,forbidden,guard-order,classical,compat,trace}.sh`, `gen-e3-company.py --check`, `import-bounds.py` and `value_readers.py`. The self-tests are left to CI.

```text
lake build Cleap.Tests.REP82Glue
python3 scripts/rep82/pairs.py              two seconds
```

**Shared files changed:** none. The two modules are registered as examples, each by a file of its own. No declaration is generated, so there are no pins. No production, CI, command or policy change.
