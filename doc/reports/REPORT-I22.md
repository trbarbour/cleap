# Report: step I22 (the road to `Equality`)

24 December 2026 · Claude for Timothy Barbour · Brief `doc/TASK-I22.md` · Trace `doc/trace/I22.md`

Part I22.1 landed first, as PR 411. Parts I22.2 and I22.3 share one pull request: both touch files near the root, so together they cost one rebuild for everyone and not two.

## 1. Summary

- **`Meaning` and `Equality` don't reach `Search` any more,** and a check keeps it so. `Program` moved to `Core`, unchanged.
- **An edit of `Search` reaches five modules fewer, and not up to 74.** `WellScoped`, just above `Meaning`, states its predicates about the search's decision maps, and nearly everything else is above `WellScoped`.
- **The examples that run a search in the kernel are clients now.** No library file holds one, so the library asks nothing of `Search` that laws can't give it.
- **`Lifted`, `Meaning` and `Equality` are modules, and no other file needed a new proof.** `Equality` is proved from the laws of the other two, without `import all`.
- **No rebuild is shorter yet.** Files without a `module` header see every body, so they are built again as before. Section 5 has the figures.

## 2. The cut (I22.1)

Which file uses what was read from the compiled constants: of the 356 modules that name a constant of `Search`, 43 would lose it with `Meaning`'s import. One of these is below all the others, `WellScoped`. It now names `Search`, and no other file had to. So of the brief's 74 modules, one names `Search` again, five are free of it, and the rest reach it through `WellScoped`.

| An edit of | Modules above it, before | After | No longer above it |
| --- | --- | --- | --- |
| `Search` | 651 | 646 | `Meaning`, `Equality`, `EqualityTests`, `Numerals`, `Cleap.Bridge.ChoicePick` |
| `Order` | 652 | 647 | The same five |
| `Lifted` | 653 | 650 | `Meaning`, `Numerals`, `Cleap.Bridge.ChoicePick` |

Read from the import lines, of the 746 modules outside `Audit`, which the brief's count of 769 includes. Observed before the change: one edit of a body in `Search` built 660 modules in 12 min 44 s on four cores.

**Why no import line can save much more.** `Search` holds two things: decision maps with the reading of terms under them, and the breadth-first search. Were it divided there, an edit of the second half would still reach 640 of the 646, because `Proofs`, `Levels` and `Sorts` state facts about the search and nearly every later file stands on them. So dividing `Search` isn't worth a step by itself. What can cut the rebuild is that those files, too, become modules, so that a change of a body stops at their interfaces.

## 3. The examples (I22.2)

An example that runs a search in the kernel needs the bodies of `Search`. Such examples are in two files now, both listed as examples and imported by no library file. Names, statements and proofs are the same, and each file they left says where they went.

| From | To | What |
| --- | --- | --- |
| `Proofs` | `KicsLean/SearchExamples.lean` | `freeProgram`, `Outcome.toNat?`, `theorem5_counterexample`, `cyclicGuard`, `theoremE_arbitrary_map_counterexample` |
| `Reference` | The same | `exX`, `exY`, `illScopedBinds`, `built_admits_ill_scoped` |
| `Completeness`, `AliasBranch` | The same | `coin_complete`; `canon_value_dead` |
| `Sorts` | `KicsLean/SortCounterexample.lean` | Its counterexamples, from the context `Γx` to `z8_agree` |

- **`SortCounterexample` was a library module and imported by `Sorts`.** The direction is turned round, so the file is an example, and the generator's closure is one module smaller (159).
- **`coin_good` stays in `Completeness`,** because `Goodness` uses it, and it runs nothing.
- **The seventh file needed nothing.** `ProductQueries` was an example already.
- **How it was checked:** `scripts/body-needs.lean` withholds each body of `Search` and asks the kernel which proofs fail. What is left in library files are general facts, such as `le_of_mem_rounds`, which a law can serve.

## 4. The three modules (I22.3)

| File | Exposed | Hidden, with laws |
| --- | --- | --- |
| `Lifted` | Nothing but the instances of `Unify`, which only name functions | Every lift. A body `f.G` has a law for each data constructor, and `f.G_passes` for the five constructors that lifting adds. `f.L` has its two equations |
| `Meaning` | What says the meaning: `sem` and `decode` at each type, `Coherent`, `Defined`, `Sat`, `InScope`, `ScopeSat`, `BindsScoped`, `Constraint.Scoped`, `answersRaw`, `Instance` | What computes: `Decision.holds`, `satB`, `Constraint.holds`, `Constraint.gate`, `choose`, `Sem.map`, `Sem.seq2`, `Sem.ofOption`, `GTerm.ctorIs`, the equality of ground terms |
| `Equality` | `gsem` at both types, `Valuation.ofRoots` | `Sem.isValue`, `Sem.decodeWith` |

- **`Passes` says once what every lifted function does with a choice, a failure, a hole, a guard and a cut.** It is a structure of five equations, so a law for a new lift is one line for each data constructor and one `Passes`. With it the four cases that every lemma on the unifier repeated are proved once.
- **`import all` was tried for `Equality` and dropped.** With it, `simp` left 55 equations of hidden functions in the compiled public file, so an edit of a body would have rebuilt every client. `scripts/module_files.py` found them. The unifier's functions at numbers and Booleans have laws instead. At lists and pairs they have none, since nothing is proved about them.
- **A cost of hiding:** `decide` on the equality of ground terms doesn't run in a client that is a module. No such client exists yet.

## 5. What an edit rebuilds (T1)

*Being measured: a private proof, a public law and a private body of `Search`, before and after, each from a real rebuild. The table comes with this pull request's last commit, before it lands.*

What is certain already is the reason why no figure can be better yet. Lake builds a module again when a file that it read has changed. A client without a `module` header reads the private part of every module that it imports, so an edit of a hidden body still reaches it.

## 6. Tests

- **T2:** two lines in `scripts/import-bounds.txt`. The control puts the import back into `Meaning`, and the check names both files.
- **T3, part 1:** 105,229 constants of 746 modules compared with main by name, module, type and axioms. One moved, `KicsLean.Program`; none is lost or new, and nothing else differs.
- **T3, parts 2 and 3,** against the same main:
  - No constant that a person wrote has another type, and none has other axioms.
  - Lost is `CleapLibraryModule.KicsLean.SortCounterexample.runtime`, the marker of a library module, since the file is an example now.
  - Moved are the examples of section 3, and `Sem.map_value`, `map_fail` and `map_cut` from `Equality` to `Meaning`.
  - New are the laws, `Passes`, the test clients, and ten private lemmas of `Equality`.
  - Lean's own auxiliaries differ, as after any new proof: matchers, equation lemmas and `simp` lemmas. One of them, the equation `N.L.bindK.eq_def` that Lean makes in `PairUnify`, names a matcher that has another name now.
- **T4:** `Cleap/Tests/I22Client.lean` proves by the laws alone and is refused a hidden body, for each of the three files, with the message pinned. `Cleap/Tests/I22Run.lean` runs the code. `scripts/module_chain.py` makes five more edits: a hidden body or a proof of any of the three files rebuilds its own module and at most the client that runs the code, a public law everything above it.
- **N5:** the full build of all clients, `lake test`, coverage and inventory pass. No file above the three needed a new proof.

