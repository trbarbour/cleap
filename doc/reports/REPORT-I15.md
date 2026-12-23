# Report: step I15 (Lean modules: the experiment, the tools, one converted group)

22 December 2026 · Claude for Timothy Barbour · Brief `doc/TASK-I15.md` · Trace `doc/trace/I15.md`

Sections 2 to 4 are parts I15.1 and I15.2 (PR 333); section 5 is I15.3, the converted group.

## 1. Summary

- **Modules do stop a private change on Lean 4.25.0**, and the experiment that shows it can be run: `python3 scripts/module_experiment.py`, about half a minute.
- **The cause of the proof edits that spread is found, and it reaches further than those edits.** When a proof uses `simp [f]` or `rw [f]`, Lean makes the equation lemma of `f` and writes it to the public file of the module. That lemma states the body of `f`. So **a hidden body isn't hidden from the build once a proof beside it uses its equation lemma**: an edit of the body then rebuilds every client. A client still can't unfold `f`.
- The remedy is small: a private lemma that says what `f` is, proved by `rfl` or, for a function without recursion, by `unfold f; rfl`. The laws use that lemma.
- The Python scripts share one reader of module headers, held to Lean's own parser. An import that it doesn't understand is an error.
- "The body isn't available" is an answer of its own, and the audit and the coverage check refuse to start without every body.
- **`KicsLean.Linear` and `KicsLean.Solver` are now modules** (section 5). Thirteen bodies are exposed, each with its reason; the rest are hidden, and a check holds that no hidden one is given away. No file above them had to change. An edit of a hidden body in `Linear` no longer rebuilds `Solver`. **It still rebuilds every legacy client**, so this group alone saves almost nothing: the saving comes only as the clients are converted.

## 2. The experiment (I15.1)

Lean 4.25.0, `experimental.module`, artifact cache off. `C` imports `B`, which imports `A`; every edit is of `A`. The table says what Lake built again. After each edit all outputs were the same as a clean build's.

| Edit of A | All legacy | All modules | C legacy |
| --- | --- | --- | --- |
| a private helper | A B C | **A** | A C |
| a hidden body | A B C | **A** | A C |
| a hidden body, when a proof in A uses its equation lemma | A B C | **A B C** | A B C |
| an exposed body | A B C | A B C | A B C |
| a proof, no equation lemma used before or after | A B C | A | A C |
| a proof, from `by simp [f]` to `by rw [f]` | A B C | A | A C |
| a proof that uses the equation lemma from now on | A B C | **A B C** | A B C |

**Why two of five proof edits spread (N2).** Comparing the parts of `A.olean` before and after shows one new theorem, `f.eq_1` under its private name, and its entry among the lemmas that hold by definition. Nothing else differs. Both edits that spread changed whether some proof asked for that lemma. The lemma's statement is `f n = n * 2`, the body.

What asks for it: `simp [f]`, `simp only [f]` and `rw [f]`; for a recursive `f` also `unfold f`, whose lemma is `f.eq_def`. It makes no difference whether the proof that asks belongs to a private theorem. What doesn't: `unfold f` without recursion, `delta f`, `rfl`, and a private lemma proved by those and then used in `simp`. The rows "own lemma" of the script show the remedy with and without recursion.

A separate module of laws that says `import all A` and proves them by `simp [f]` has the same leak, one module later; with the private lemma there, an edit of the body stops at that module.

**With a generator in A** (`B` runs it, `C` imports `B`, `D` imports `C`):

| Edit of the generator | `meta import A`, B's result hidden | `meta import A`, B's result exposed | `public meta import A` |
| --- | --- | --- | --- |
| its output is the same | A B | A B | A B C D |
| its output changes | A B | A B C D | A B C D |

A `B` that uses only a theorem of `A`, by a plain import, is built again in both cases: the compiled code of `A`'s metaprograms is in the public file. This confirms the brief: laws and generators go in separate modules.

"Built" means that Lake elaborated the module and wrote its C code. Native compilation and linking weren't part of it. No time was measured, and none is claimed.

## 3. The tools (I15.2)

**Headers (N3).** `scripts/lean_header.py` reads text, since `rebuild-sets.py` reads earlier commits from git and the job that runs the integration scripts has no Lean. Its test compares it with `lean --deps-json` on every Lean file of the tree, on the headers of T2, and on 400 generated ones. Lean's header parser ends the header at a token it doesn't know, for example at `private import B`, and leaves the refusal to the elaborator. This reader refuses such an import itself.

| Reader of imports | Before | Now |
| --- | --- | --- |
| `rebuild-sets.py` (and `integrate.py` through it) | its own; `public import` ended the header | `lean_header.py` |
| `ci-targets.py` | two of its own, one by line and one by words; it read imports after a module's documentation, which Lean refuses | `lean_header.py`; a stand-in keeps the `module` line |
| `gen-e3-company.py` | lines that begin with `import` | `lean_header.py`; the copied client's import lines are counted against it |
| `check-compat.sh` | lines that begin with `import` | `lean_header.py` |
| `check-owner-imports.sh` | `lean --deps-json`, but a refused header counted as one without imports | refused |
| `check-source-deps.sh`, `lake exe inventory` | Lean's parser, errors refused | unchanged |

On this tree the rebuild sets, the build targets and the company modules come out as before.

**Reach (N4).** `rebuild-sets.py` says that its sets are an estimate from the graph and an upper bound. For a module it doesn't try to say where a change would stop. The experiment shows that this depends on the proofs inside the file, which a graph of imports doesn't hold.

**Bodies (N5).** `Cleap.Meta.bodyOf` answers with one of: the body; not available, with the kind the constant was declared as; an axiom; no body by its kind; unknown. It uses Lean's own record of the declared kind. Where there is no record it says "axiom", so a doubt is a false alarm and not a pass. Read inside a module (T3):

| Constant | Lean shows | `bodyOf` says |
| --- | --- | --- |
| a definition with a hidden body | an axiom | not available, declared as a definition |
| an imported theorem | an axiom | not available, declared as a theorem |
| an axiom | an axiom | an axiom |
| a private helper | nothing | unknown |

From a legacy file every body is there. With `import all A` those of `A` are, and those of its other imports, Lean's own library included, are not. So **`import all` isn't enough for a walk over everything a constant reaches**. The audit and the coverage check load their environment as a legacy file does, and now test that nothing is missing before they start.

## 4. Decisions

| Choice | Why |
| --- | --- |
| The other readers of bodies in `Cleap/Meta` and `Cleap/Bridge` are unchanged | They are near the root, and this part may not touch it. They all run in legacy files, where every body is loaded, and nothing in this tree is a module yet. The first conversion brings the check into them (section 5) |
| `Cleap/Meta/Body.lean` states its category by the marker and imports only Lean | T3 compiles this very text as a module. A module can't import `Cleap/Category.lean`, a legacy file |
| The self-test holds six rows and not the leak | The brief's N1; the rest may change with Lean |

**Where this differs from the brief.** Its table gives A B C for a proof edit with a legacy C, and calls a hidden body's edit A without condition. Both depend on the equation lemma: without it the first is A C, and with it the second is A B C.

## 5. The converted group (I15.3)

**The group (N6).** `KicsLean.Linear` (the checked rules of linear arithmetic) and `KicsLean.Solver` (the driver, a client of `Linear`'s laws). Nothing of ours is imported below them. The third module, below `Solver`, is a new test, `Cleap/Tests/I15Client.lean`: every present client also imports files that aren't converted, and splitting `Solver` to obtain a third would have been a change for the count's sake.

**What is promised (N7).** The statements of both files, and these bodies. Everything else is hidden from a client that is a module.

| Exposed | Reason |
| --- | --- |
| `dot`, `Lin.eval`, `Atom.lin`, `Atom.holds`, `Models`, `envOf` | The meaning of a store. The laws are stated in them, and a client that uses a law has to unfold them to say anything of numbers |
| `coeffAt`, `update` | The same, for the law of `project` |
| `Leaf.store`, `Leaf.isClosed`, `Leaf.isUnresolved` | The driver's laws are stated in them |
| `solveW`, `solve` | `RefSolver`, `IntervalRefine`, `ExtremalCloser`, `IndexedRounds` and the tests prove laws of their own by the driver's equations |

- **Hidden:** the arithmetic of `Lin` (`add`, `scale`, `sub`, `var`, `const'`, `isConst`, `addC`), `combine`, `onlyEqs`, the checkers `checkDerive`, `checkClose`, `checkModel`, `splitAtoms`, and `project` and `dropEntailed`. Each has laws that say what a client needs.
- **Private:** the search for a pivot and its lemmas (`pick`, `elimLin`, `elimAtom` and six laws), and `Lin.dot_replicate_zero`. Nothing outside used them.
- **There is no `import all`** in the group or its test.
- `coeffAt` and its laws moved from `Solver` to `Linear`, with their names, because their proofs need the hidden bodies of `Lin`. Otherwise `Solver` would have needed `import all`.
- Three legacy files unfold bodies that are now hidden: `IntervalCloser` (`combine`, `checkClose`, `Lin.add`, `Lin.scale`), `RefSolver` (`splitAtoms`, `Lin`'s arithmetic, `addC`) and `AtomTheory` (`Lin`'s arithmetic, `addC`). They compile as before, since a legacy file sees every body. They need laws before they are converted.

**What a client sees (T4).** In `Cleap/Tests/I15Client.lean` five theorems use the laws and the exposed bodies. Six attempts at what is hidden fail, and the pinned messages give the reason: `rfl` ("not unfolded because their definition is not exposed"), `simp only [Lin.add]` ("Expected a definition with an exposed body"), `unfold`, `decide` on a checker, and two private names.

**No hidden body is given away.** `scripts/module_files.py` (check CH2) reads the compiled public file of every converted module and refuses an equation lemma of a hidden or private definition (section 2). It found none in the three files, and its tests make it find one of each kind. The two files needed sixteen private lemmas for this.

**What Lake builds (observed on this tree).** Edits of `Linear` or `Solver`, artifact cache off, in a copy that holds `KicsLean` and the new client. `Constrained` is the smallest legacy client.

| Edit | Built |
| --- | --- |
| `Linear`: the hidden body of `Lin.var` | `Linear`, `Constrained` |
| `Linear`: a new private lemma, which also moves the lines below it | `Linear`, `Constrained` |
| `Solver`: a new private definition | `Solver`, `Constrained` |
| `Linear`: the exposed body of `envOf` | `Linear`, `Solver`, `I15Client`, `Constrained` (whose proof then fails, as it should) |
| `Linear`: a new public theorem | `Linear`, `Solver`, `I15Client`, `Constrained` |

So the private edits stop at the modules and not at a legacy client. No time was measured, and none is claimed.

**The audit, the inventory and the evidence (T5).** The verdicts are those of `main` at 1f11ddf. The audit finds no violation (32427 declarations; before, 32428), with the same two uses of `Classical.choice`, 151 waived findings and 246 library modules. The number of declarations that R9 checks went from 47768 to 47748. The names of the two files, compared before and after, differ only by the private lemmas above and by lemmas that Lean makes itself (equation, matcher and proof lemmas). The inventory has one module more, the test. Coverage prints the same figures line for line (5877 declarations, 21495 proofs, 73 types, 27451 pairs), and all 521 pin files agree without an edit. The new test is one more module among those it reads.

**Missing bodies (N5).** The generators, `#audit_generated`, `PairTarget` and the case compiler are unchanged, against the note in the first version of this section. Two reasons: the brief puts the generators out of its scope, and the case can't arise. They are legacy files, a module can't import a legacy file, and a legacy file is given every body. Check CH2 keeps this true: a file that is a module and reads bodies must import `Cleap.Meta.Body`. The audit and the coverage check, whose verdict covers the whole tree, test it when they run. **The limit:** CH2 sees that the file imports it, not that it uses it well.

**Small things that a conversion needs.** `experimental.module = true` in `lakefile.toml`, for the package. The library marker is `public theorem`, which the inventory's reader now accepts. `#print axioms` is refused in a module, so the group's eight axiom pins moved to `Cleap/Tests/Solver.lean`, unchanged.

## 6. What next

- **The next closed group is `KicsLean.Core`, `KicsLean.Order`, `KicsLean.Lifted` and `KicsLean.Search`** (about 1500 lines), with no import of ours below them. Every other file of the runtime is above it. It has hardly any `simp` or `rw` with a definition's name, but most of its bodies would have to be exposed: the generated programs and their proofs compute with them. So it opens the way for the files above more than it saves itself. `KicsLean.Meaning`, `KicsLean.WellScoped` and `KicsLean.Agreement` come next.
- **I propose not to convert more before a reason beyond build time, or a measured one, is given.** A conversion pays only when the whole chain from the edited file to its costly clients is converted, and the costly clients are the generated ones.
- **What a generator needs before it can be split into laws and code:** its laws in a module that holds no `meta` definition; its generated definitions free of `simp [f]` proofs beside them, or with a lemma of their own; clients that say `meta import`, and not `public meta import`; `requireBodies` or `bodyOf` where it reads a body; and everything it imports converted, which today includes `Cleap/Category.lean`.
