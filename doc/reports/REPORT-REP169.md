# Report: step REP169 (actual tables with 1,961 tails)

30 December 2026 · Claude for Timothy Barbour · Brief: [TASK-LEAN-AFTER-1440.md](../TASK-LEAN-AFTER-1440.md), REP169 (PR 1508) · Base `9af8c3685439b64c221a5cb0a1358998bd9e1d58` · Lean 4.36.0 · Modules `Cleap/Bridge/REP169Table.lean`, `Cleap/Tests/REP169Seven.lean` · Trace [REP169](../trace/REP169.md)

## 1. Answer

**Seven fields need 6,401 orders exactly if no table for the fields `0` to `6` is `Left`** (`exact`). `Left` says all that this step knows of a table with 1,961 tails:

* It is clean, none of its tails can be left out, and none is there twice. The empty tail is there once.
* Without any field it leaves four spare words, and any two of these views agree, each word as often.
* Then one of two cases holds. Either some field is in no spare word. Then the four words of its own view are the global ones, and account for the surplus. Or each field is in some spare word, and the presence of at least three fields varies. All other fields are in all spare words (`Open`).

Any 1,961 tails that pass the condition are of this form once they are clean (`left`). Nothing here says whether such a table exists. The bounds stay at 6,400 to 6,427 orders.

**Axioms.** `propext` and `Quot.sound` at most, pinned.

## 2. The statements

```lean
theorem left (hx : xs.Nodup) (h₇ : xs.length = 7) (all : ∀ x, x ∈ xs) (h : Passes ws (wanted xs) xs) (hl : ws.length = 1961) :
    Left (ws.map (clean xs)) xs
theorem exact (h : (Leaf.all c).length = 7) :
    (∀ F : List (Order c), Decides F → 6401 ≤ F.length) ↔ ∀ ws, ¬ Left ws (digits 7)
```

One direction is the bound that the later steps want. The other one says that nothing was lost: a table that is `Left` gives 6,400 orders that decide equality (`orders`).

## 3. The proof

* **No tail to spare** (`least`, `firm`). Step REP162A excludes every table with three extra lists, and step REP138B brings any 1,960 tails to such a table. Hence 1,961 are needed, whatever the names of the fields.
* **Four words that agree** (`parts_spare`). This is step REP140's `spare_fit`, for any number of spare words. Counting is with multiplicity throughout.
* **A field that is nowhere** (`absent_glues`). Each other view already lacks it, so it is the field's own view without one more field.
* **Three that vary** (`three_vary`). How many words have a field doesn't depend on the view (`has_same`). So a field that doesn't vary is nowhere or everywhere (`steady`). If it is everywhere, its face is tight (step REP139), and step REP94 allows four tight faces.

## 4. `Open` alone excludes nothing

`five_odd` has four words for each field that agree and are `Open`, but no global words, and not even global rows. Take five things in which a word can differ from `0123456`: it lacks `0`, it lacks `1`, it lacks `2`, it has `3` and `4` swapped, it has `5` and `6` swapped. Together these use all seven fields. So each view sees four of them, one in each word. Four rows can't have five.

So three variable presences are not enough for gluing. An argument for gluing has to use that the words are the spare ones of an actual table. The thread of step REP171 found this example by hand.

## 5. Controls

* `empties`: a table for four fields with four more empty tails. The four spare words are empty and glued, but tails can be left out. So it isn't `Firm`.
* `twice`: a table with repeated tails. The copies are spare words, each as often as it is there.
* `mixed`: a table for four fields where no field is nowhere. All four presences vary.

These are tables for four fields. For seven no table with 1,961 tails is known, so `Left` has no example there.

## 6. Cost

The two modules build in 1.4 s and 4.2 s, once the earlier steps are built. There is no certificate and no search. The theorems rest on the exclusions of steps REP94 and REP138 to REP162, whose modules took this machine about two hours to build again, two at a time.

## 7. What is left

The first unmet obligation for 6,401 orders is `∀ ws, ¬ Left ws (digits 7)`. By the two cases of `either` it has two parts: exclude four global words, which is step REP175's subject, and glue the words in the case `Open`, or exclude it. By section 4 the second part needs the cover equations.

## 8. Checks and reproduction

With success: `lake build --wfail Cleap.Tests.REP169Seven`, the scripts `check-{owner-imports,source-deps,forbidden,guard-order,classical,compat,trace}.sh`, `gen-e3-company.py --check`, `import-bounds.py` and `value_readers.py`. The full build and the self-tests are left to CI.

**Shared files changed:** none. No declaration is generated. No production, CI, command or policy change.
