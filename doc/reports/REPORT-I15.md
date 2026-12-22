# Report: step I15 (Lean modules: the experiment checked in, the tools)

22 December 2026 · Claude for Timothy Barbour · Brief `doc/TASK-I15.md` · Trace `doc/trace/I15.md`

Parts I15.1 and I15.2. Part I15.3, which converts a group of `KicsLean`, lands last in the round, alone.

## 1. Summary

- **Modules do stop a private change on Lean 4.25.0**, and the experiment that shows it can be run: `python3 scripts/module_experiment.py`, about half a minute.
- **The cause of the proof edits that spread is found, and it reaches further than those edits.** When a proof uses `simp [f]` or `rw [f]`, Lean makes the equation lemma of `f` and writes it to the public file of the module. That lemma states the body of `f`. So **a hidden body isn't hidden from the build once a proof beside it uses its equation lemma**: an edit of the body then rebuilds every client. A client still can't unfold `f`.
- The remedy is small: a private lemma that says what `f` is, proved by `rfl` or, for a function without recursion, by `unfold f; rfl`. The laws use that lemma.
- The Python scripts share one reader of module headers, held to Lean's own parser. An import that it doesn't understand is an error.
- "The body isn't available" is an answer of its own, and the audit and the coverage check refuse to start without every body.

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

## 5. For I15.3 and after

- **The proposed group is `KicsLean.Linear` and `KicsLean.Solver`**, with no import of ours below them. `Solver` is a client of `Linear`'s laws. The brief asks for a third module below that; the next one, `KicsLean.Constrained`, needs `KicsLean.Accumulated` and most of the runtime converted first. Splitting `Solver` into its functions and their laws would give the third.
- Both files prove most of their laws by `simp` or `rw` with the names of definitions. **Adding `module` alone would hide the bodies from clients' proofs and stop hardly any rebuild.** For each definition whose body should be free to change, the group needs the private lemma of section 2.
- The library facts of step I9 are theorems named after the module (`CleapLibraryModule...`). In a module they have to be `public`, and the inventory's text reader must accept that form.
- The walks of `#audit_generated`, `PairTarget` and the case compiler should call `requireBodies` or use `bodyOf`.
- **What a generator needs before it can be split into laws and code:** its laws in a module that holds no `meta` definition; its generated definitions free of `simp [f]` proofs beside them, or with a lemma of their own; clients that say `meta import`, and not `public meta import`; and everything it imports converted, which today includes `Cleap/Category.lean`.
