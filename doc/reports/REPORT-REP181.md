# Report: step REP181 (four distinct profiles)

30 December 2026 · Claude for Timothy Barbour · Brief: [TASK-LEAN-AFTER-1508.md](../TASK-LEAN-AFTER-1508.md), REP181 (PR 1570) · Base `001d878051e87f7514eb0b44309bd2989dde4260` · Lean 4.36.0 · Modules `Cleap/Bridge/REP181Masks.lean`, `Cleap/Tests/REP181Four.lean` · Trace [REP181](../trace/REP181.md)

## 1. Answer

**The case of four different masks ends where the note says, and the note's argument holds.** The mask of a word is the set of its fields. Suppose the four spare words of each view come from four different full masks, and each single question has a definite answer in each of the four slots. Then for seven fields one of two things is true (`four_masks`):

* there are four global words, or
* there is a `Tree`. Three fields are the labels of three edges that connect the four masks, one edge for each field: the two masks at its ends differ in that field only. Two order questions fail, and their four ends are the four other fields. These four are in every spare word.

For an actual table with four tails too many, the four fields have tight faces. So the table contains step REP94's `early` or `late` arrangement (`arranged`), and the four masks have one of the eight lists of sizes.

This excludes nothing. Step REP183 has to. The bounds stay at 6,400 to 6,427 orders.

**Axioms.** `propext` and `Quot.sound` at most, pinned.

## 2. The statements

```lean
theorem fails_collapses (h : Parts 4 P xs) (M : Masks P xs ms) (hd : ms.Nodup) (R : Right P xs ms a) (hm : m ∈ xs) (mq : Sees m q)
    (mr : Sees m r) (bad : Fails P xs ms a m q r c) (hg : g ∈ xs) (gq : Sees g q) (gr : Sees g r) : Collapses ms g
theorem four_masks (h : Parts 4 P xs) (hx : xs.Nodup) (h₇ : xs.length = 7) (all : ∀ x, x ∈ xs) (M : Masks P xs ms) (hd : ms.Nodup)
    (K : ∀ q, ∃ rs, Marks P xs ms q rs) :
    (∃ rows, Shows P xs rows) ∨ ∃ a, Right P xs ms a ∧ ∃ g₁ g₂ g₃ q r, Tree P xs ms a g₁ g₂ g₃ q r
theorem arranged … (W : More 4 ws xs) (M : Masks (spare ws xs) xs ms) (hd : ms.Nodup) (K : ∀ q, ∃ rs, Marks (spare ws xs) xs ms q rs) :
    (∃ rs, Glues (spare ws xs) xs rs) ∨ Arranged ws xs ms
```

`Masks` and `Marks` are premises here, in the wording that steps REP180 to REP184 share. Step REP180 is to prove them.

`Fails` counts two yes among the words of a view with one given mask. A plain count over the whole view that is wrong is wrong for some mask, so this includes the note's failing pair.

## 3. The proof

* **Where no two masks become equal, single questions are enough.** A word is found from its mask, so all its answers together are right (`joint`).
* **`fails_collapses`.** Let `q` and `r` fail in the view `m`, and let `g` be a field that they aren't about. If `g` doesn't collapse, the view `g` has the right answers to both together. Carry them to `m`. This loses the presence of `g` there, and it does no harm: if two slots are the same without `m`, they differ in `m` only, and a third slot that is the same without `m` and `g` would differ from one of them in `g` only.
* **Only pairs can fail** (`rows_show`). At most two different masks are the same without a field, and fewer than four rows are determined by pairs of questions.
* **The tree.** A label's bit is different along its own edge and the same along the edges of the other labels. The kernel checks all 216 triples of edges: they connect the slots. A field that isn't one of the three labels is then the same in all four masks, so it can't be a label. At least three fields are outside two questions, hence there are exactly three, and the questions have four different ends.
* **The four fields.** They are in all masks or in none. A field in none gives the global words already (step REP169).

The digest's exchange of anchors isn't needed: `Marks` has the answers of each slot, whatever the anchors were. The premise that at most four fields are in all masks isn't needed either.

## 4. The eight patterns

Checked three times: for any table (`Tree.sizes`); by the kernel over three fields (`eight_reached`, 32 of 70 sets); and by brute force over all 10,668,000 sets of four masks (`scripts/rep181/patterns.py`, 2.5 s), which uses nothing of the proof.

| Sizes | 4555 | 4556 | 4566 | 4567 | 5566 | 5567 | 5667 | 6667 |
| --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| over three fields | 1 | 6 | 3 | 6 | 6 | 3 | 6 | 1 |
| times 35, and by brute force | 35 | 210 | 105 | 210 | 210 | 105 | 210 | 35 |

The sum is 1,120, as in the note. 280 are stars and 840 are paths. No set has four fields that collapse.

## 5. Controls

* `five_tree`: **step REP169's views `five` meet every premise**, `Marks` included, and have no four rows. Their tree is a star whose centre is the last slot, with sizes 6667. So the premises on views don't exclude the case, and the tree does occur.
* `lone_repeats`: step REP171's views `lone` have one mask twice and no four rows. Only one field collapses there, so without different masks the conclusion is wrong.

## 6. Commands

```
lake build --wfail Cleap.Tests.REP181Four
python3 scripts/rep181/patterns.py
```

## 7. First unmet obligation

A table with `Arranged` has to be excluded. It has four tight faces, whose 973 tails are fixed up to the names of the fields, and three more fields, each of which has to be in a spare word. That is step REP183.
