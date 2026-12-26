# Report: step REP35 (can the translation give out fresh labels by itself?)

26 December 2026 · Claude for Timothy Barbour · Brief [REP35](../TASK-LEAN-AFTER-654.md) · Base `790d90cb` · Lean 4.36.0 · New module `Cleap/Bridge/REP35Fresh.lean` · Tests `Cleap/Tests/REP35Supply.lean` · Trace [REP35](../trace/REP35.md)

## 1. Answer

**Yes, for every program of REP31's language.** [REP31](REPORT-REP31.md) proved that the shares of the answers `v` add up to the number of ways in which the source gives `v`. One of its premises was that the programmer's labels are fresh: no label names two draws. Here the source has no labels. The translation gives them out from a supply, and freshness is a theorem (`Raw.alloc_fresh`).

**The count now has two premises instead of three** (`Raw.count_ways`): the result isn't an unread unknown, and the node budget sufficed. One unit of fuel is still enough.

**Axioms.** `propext` and `Quot.sound` at most, pinned for the headline theorems. The theorem about what the supply gives out (`Raw.alloc_sites`) uses none.

## 2. How it works

`Raw` is REP31's grammar without labels, so a reused label can't be written. `Raw.trans` translates in one pass: it takes the next free label and returns the one after its last.

| Theorem | What it says |
| --- | --- |
| `trans_eq` | The one pass gives exactly REP31's translation of the labelled program `alloc`, at every fuel and place |
| `alloc_sites` | The labels are the numbers from the first to the last, each once, in the order of the text. Guards count too |
| `alloc_disjoint` | A part that starts where another ended, or later, shares no label with it |
| `outcomes_erase`, `outcomes_alloc` | The source's meaning never read a label. So labelling keeps the list of results: the same results, as often, in the same order |
| `trans_linked` | The search tree of every program is linked, at every fuel, with no premise |
| `count_erase` | Any two fresh labellings of one text give the same count for each value |

**Alternatives for the supply.** I weighed three.

* **A checked label** (REP31's `Fresh`) finds a mistake only for a given program, and each use needs the check.
* **Label intervals in the type of the source** would also exclude reuse, but every program would carry arithmetic in its type.
* **No labels in the source** excludes reuse by the type, with one theorem about one function. I chose this.

## 3. Examples

Each count of the search comes from the theorem.

| Program | Labels | `true` | `false` |
| --- | --- | --- | --- |
| One shared bit differs from itself (`shared`) | 0 | 0 | 2 |
| Two separate bits differ (`apart`) | 0, 1 | 2 | 2 |
| Three nested `let`s and a guard (`nested`), 16 ways | 0 to 3 | 4 | 4 |
| Branches that need two labels and one (`uneven`) | 0 to 3 | 7 | 2 |

In `uneven` the second branch starts after the label of the first branch's guard. A path knows only one branch, and its share counts the draws of the other.

**Labels on existing examples.** REP31 wrote the labels of its programs by hand. For all seven that I compared, the supply gives the same ones (`same_labels`). So the six generated queries that REP31 tied to labelled programs are one-pass translations of programs without labels (`translations_raw`).

## 4. Without a supply

`restart` is a translation with the fault: each part starts at the label where the whole starts, so it doesn't know what is taken. **Its source is always right** (`restart_erase`), so a check of the source's meaning can't find the fault.

| Program | What goes wrong |
| --- | --- |
| Two separate bits (`restart_wrong`) | They become one. The search finds no way to differ, and the source has two |
| Unequal branches (`restart_uneven`) | One label is a bit in one branch and a draw of three in the other. No world with one entry for each ID has both |
| Two branches of the same form (`restart_twins`) | The tree is linked and both values are found, but the count is 2 where the source has 4 |

So branches that exclude each other can't share labels either, if ways are to be counted. REP31's own program with a reused label is a case of `restart`, and the supply repairs it (`repaired`).

## 5. Where the construction ends

**A part that is labelled once and used twice.** Two copies with their labels fixed clash; if the second starts where the first ended, they don't (`copies`). The language has no functions and no recursion, so each part of the text is translated once. A definition that is called twice, or calls itself, needs a place for each call. A counter over the text can't give that. I haven't tried it.

**The premises that are left** each fail alone. `let x := free; x` has one open answer, and a reader that must name a bit says `false` twice (`unread`). After one node the two ways to differ are missing, and `budgetCut` says so (`too_few`). A bound on the nodes is step REP36.

## 6. What isn't proved

* **Nothing about the production generator.** The six queries are six facts. No theorem says that its site numbers are fresh, or that they follow this order for other queries.
* **One round** of the search, bits only, as in REP31.
* **Trusted:** Lean's kernel, and `Raw.outcomes` as the meaning of the source. It has the same equations as REP31's.

## 7. Recommendation

Use `Raw` rather than labelled programs where a later step builds on REP31's count. Keep REP31's `Fresh` for a program whose labels come from elsewhere, such as the generator. I propose no change to the library.

## 8. Checks and reproduction

On the base above, all with success: `lake build --wfail` (2,302 jobs), `lake build --no-build --wfail`, `lake test` (43,257 declarations audited), `lake exe coverage`, `lake exe inventory`, the scripts `check-{owner-imports,source-deps,forbidden,guard-order,classical,compat,trace}.sh`, `gen-e3-company.py --check` and `import-bounds.py`. The self-tests are left to CI.

```text
lake build Cleap.Tests.REP35Supply
```

Both modules are registered as examples, by their own entry files. No line in `CleapTests.lean`, and no library module, command, setting or CI file changed.
