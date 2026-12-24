# Report: step CAF1 (which Cubical results CLeaP can rely on)

24 December 2026 · Claude for Timothy Barbour · Brief [TASK-CAF1](../TASK-CAF1.md) · Trace [`doc/trace/CAF1.md`](../trace/CAF1.md) · Base `3d9e090`, with CA8, CA9A, CA9B and CA9C · Everything run is under [`agda/caf1/`](../../agda/caf1/)

## 1. Answer

**Rely on proofs in the compatible core. Treat every theorem that needs a Cubical mode as provisional.** On our pin, Agda 2.8.0.2, all four reported defects are real, and three of them prove an empty type in `--safe --cubical`.

| Part of the pilot | Verdict on the pin | Reason |
| --- | --- | --- |
| Compatible core: runtime, generator, translation proofs | **No exposure found** | It can't import the primitives of the first three defects, even indirectly, and it doesn't use erasure, which the fourth needs |
| Full Cubical proofs | **Provisional** | Contradictions are available through the library's ordinary names. We found none in use |
| Clients with erased theorems (`WithEvidence`, `SearchWithEvidence`) | **Their answers stand on the core. Their erased theorems are provisional** | An erased contradiction can become a false proof at run time (section 3) |

- **No current result of the pilot is shown to be wrong.**
- **A wrong executable answer is reproduced**, in a program made for the purpose: proved `false`, prints `true`, in the client's own mode. The pilot's rule that warnings are errors refuses it.
- **The pilot's search for primitive names is a weak guard.** We prove an empty type in a copy of the pilot without naming a primitive.
- **No available Agda is free of all four.** Two fixes are still proposals, and the fourth defect has no fix. We recommend no change of pin now.

## 2. The four defects

"Adverse" means that the compiler accepts an empty type or prints an answer that differs from the proved one. Full table, with every mode and the first error of each refusal: [`recorded/observed.txt`](../../agda/caf1/recorded/observed.txt).

| Compiler | 9032 faces | 9031 levels | 8974 conversion | 6990 erasure |
| --- | --- | --- | --- | --- |
| 2.8.0.2, the pin | adverse | adverse | adverse | adverse |
| 2.9.0, the last release | adverse | adverse | adverse | adverse |
| `a62bcdda`, before the fix of 8974 | adverse | adverse | adverse | adverse |
| `7dbc943b`, the fix of 8974 | adverse | adverse | refused | adverse |
| `153f16c7`, upstream's `master` | adverse | adverse | refused | adverse |
| `d04490fe` = `master` + PR 9033 | adverse | refused | refused | adverse |
| `0c7988db` = `master` + PR 9034 | refused | adverse | refused | adverse |
| `master` + both | refused | refused | refused | adverse |

Each fix is compared with its own parent commit, so each change of verdict belongs to that one commit. On every compiler the nearby valid programs survive.

**By mode, on the pin:**

| Mode | 9032 | 9031 | 8974 | 6990 |
| --- | --- | --- | --- | --- |
| `--cubical-compatible` | primitive unavailable | primitive unavailable | primitive unavailable | needs `--erasure` |
| the same with `--erasure` | primitive unavailable | primitive unavailable | primitive unavailable | the faulty step is accepted, with a warning. No contradiction without univalence |
| `--erased-cubical` | **empty type** | Glue refused outside erased code | the same | needs `--erasure` |
| the same with `--erasure` | **empty type** | **through an erased import** | **through an erased import** | **proved `false`, prints `true`** |
| `--cubical` | **empty type** | **empty type** | **empty type** | with `--erasure` the step is accepted. The mode can't be compiled |
| `--cubical=no-glue`, 2.9.0 only | **empty type** | Glue unavailable | Glue unavailable | with `--erasure` the step is accepted. Without univalence we have no wrong answer |

All probes say `--safe`, use only Agda's builtin modules, and have no postulates. That the backend refuses `--cubical` says nothing about the checker's consistency. The illustration in CU0 with a postulated univalence isn't used here.

### 2.1 Issue 9032: a face that is dropped

`primFaceForall (λ i → φ i)` asks where φ holds for all `i`.

| Step | Result |
| --- | --- |
| `∀ i. i ∨ (x ∧ ~ y)`, two variables | `x ∧ ~ y` (`FaceDistinct`) |
| Put `x` for `y`, then compute | `i0` before the fix (`FaceEqualDropped`), `x ∧ ~ x` after it (`FaceEqualKept`) |
| Negate | `i1` before, `~ x ∨ x` after |

`x ∧ ~ x` holds at neither end point, so as a *face* it may be dropped. But Agda's interval isn't Boolean: `x ∧ ~ x` isn't `i0` (`IntervalNotBoolean`). Once negated, the difference counts. `~ i0` is true everywhere, and gives a proof that every `x` is an end point. Transport from `⊤` at one end to the empty type at the other then goes through (`I9032`, the example of the issue). PR 9034 keeps the face.

**An ordinary transport reaches it.** Agda's rule for Glue computes `∀ φ`, and `mkGComp` in its source also uses the negation of the result as a face. A transport that names no such primitive shows both in its computed term (`exposure/GlueTransport`). We didn't get a contradiction that way, and we don't know whether there is one. For the paths `ua e` that the pilot uses, φ is `i ∨ ~ i`, with no second variable to identify.

### 2.2 Issue 9031: a Glue type smaller than its base

`primGlue` takes a base in `Set ℓ` and partial types in `Set ℓ'`, and lands in `Set ℓ'`. **The first invalid judgement** is `U : Set` for `U = primGlue Set {φ = i0} …`: where the partial types are nowhere, this is a copy of `Set` inside `Set` (`GlueSmall`). Decoding gives back the type by computation. A tree whose branches are indexed by all trees is then its own branch, which contradicts induction (`I9031`; the argument is ours, since we could read the issue only through the pull request's test).

PR 9033 uses one level throughout. The path that swaps the Booleans still computes, and a small type can still be glued on a larger base if it is lifted first (`SameLevelGlue`, `LiftedGlue`). **Effect on the library:** one file, `Cubical.Core.Glue`, needs a change of levels ([patch](../../agda/caf1/one-level.patch)). After it, the 22 modules that use Glue by name are accepted. We didn't check the whole library.

### 2.3 Issue 8974: terms not compared on the face

For terms of a Glue type, the checker compared only their bases. Two terms with one base may still differ where the face holds. Upstream's tests stop at that step. We carry it to an empty type: a type with one element up to a path has two elements that the checker tells apart, `here` and `there`, and every path between them must swap the Booleans (`Contractible.swaps`). The defect gives such a path that computes as if it moved nothing, so `true ≡ false` (`I8974Glue`, and `I8974HComp` for a composition in the universe).

The fix `7dbc943b` is in `master` since 9 December and **in no release**. 2.9.0 is older. The valid boundary case, two terms that do agree on the face, still needs and gets the extensional rule (`GlueAgree`). By upstream's own note, terms over a face with no variable to substitute are now compared without that rule, so some valid programs of that kind may be refused.

### 2.4 Issue 6990: an erased equation taken out of its box

`unbox : [ x ] ≡ [ y ] → x ≡ y`, where `[_]` holds an *erased* value, is accepted by matching on `refl`. It is the only wrong step:

1. The swap of the Booleans is an erased path. That is legitimate.
2. `[ Bool ]` equals `[ Bool ]` along it, at run time too, since the box is empty there. That is legitimate.
3. `unbox` turns this into an equation between the types that isn't erased. The information that they were swapped is gone.

| Program, `--safe --erased-cubical --erasure`, all eight compilers | Proved | Printed |
| --- | --- | --- |
| `MainI6990`, cast along that equation | `false` | **`true`** |
| `MainExplicit`, an explicit map with a proof that it agrees with transport | `false` | `false` |

The checker itself doesn't finish computing the first Boolean, because it doesn't compute `unbox` on a transported equation. The proof goes by a lemma for all paths (`I6990Proof.agrees`). Agda warns at `unbox` (`UnsupportedIndexedMatch`), and `-W error` makes that a refusal. A second form of the step, with an erased index and no warning, is refused in every Cubical mode (`ErasedIndex`). `--without-K` accepts it, but a Cubical module can't import such a module.

## 3. What this means for the pilot

[`recorded/exposure.txt`](../../agda/caf1/recorded/exposure.txt) lists what each root imports, by Agda's own dependency graph.

| Root | Modules | Reaches Glue and `primFaceForall` | Classification |
| --- | --- | --- | --- |
| `Interface.Choice`, `clients/Plain`, `Link.Correct`, `Link.Component`, `Translated`; CA8's `Search.Consumer`, `SearchPlain`, `SearchCertified`; CA9A's `Naturals`, `Products`, `Labels`, `Canonical`; CA9B's `Examples`, `Controls`, `ScriptProof`; all of CA9C | 11 to 56, all in the compatible mode or builtin | No | **Unavailable** |
| `Univalence.Choice`, `ByTransport`, `Occurrences`, `Compare`, `Enumeration`, `clients/PlainProof`, `SearchProof`, `CA9A/Structured`, `CA9B/Quotient` | 160 to 194 | Yes, through `Cubical.Core.Glue` and `Agda.Builtin.Cubical.HCompU` | Glue is **exercised** by every `ua`. The defects are **reachable, not observed** |
| `Univalence.Verified`, `Searched`, `clients/WithEvidence`, `SearchWithEvidence` | 161 to 194 | Yes, in erased code | The same, and issue 6990 is **available**, held off by `-W error` |

No claim of the pilot is **demonstrated to be invalid**. After the fixes of 9032, 9031 and 8974 all 98 files are still accepted (section 4), so none of them depends on those three defects *in the form in which the fixes close them*. That isn't a proof that Cubical Agda is sound.

**Which guards work.** Each line was tried on a disposable copy of the pilot.

| Guard | Tried with | Result |
| --- | --- | --- |
| The search for `primGlue` and `primFaceForall` in our sources | The contradiction of 9031 through the library's `Glue` (`exposure/LibraryGlue`) | **Not noticed.** Accepted with `--safe -W error` |
| Erased imports | A client that proves, *at run time*, the branch law that the core refutes for the crossed map (`exposure/FalseClient`) | **Not noticed.** Accepted |
| `-W error` | The faulty step of 6990 | Refused |
| Agda's own rule on modes | A core module that imports the false client, or Glue | Refused (`InfectiveImport`) |
| The same | A Cubical module that imports a `--without-K` one | Refused (`CoInfectiveImport`) |

The library's own file switches the warning of 6990 off, so `-W error` doesn't speak for library code. That does no harm to our clients now: the library's modules are in full Cubical mode, so in the client's mode everything from them is erased.

**A correction to CU0.** [Its section 2.3](REPORT-CU0.md) says that the refusal to use Glue at run time "is what keeps compiled programs right today". `MainI6990` uses the real, erased univalence, passes that check, and prints the wrong answer.

### An enforceable restriction

**For the core, yes, and it exists already:**

| | |
| --- | --- |
| Allowed | Every module of a primary claim says `--safe --cubical-compatible` and not `--erasure`, under `-W error` |
| Transitive check | Agda refuses an import from a Cubical mode, however indirect. `exposure.sh` lists the closure |
| Positive and negative tests | The roots of the first row above, and the last two refusals of the guards table |
| What remains assumed | Agda's checker without its Cubical part, MAlonzo, GHC, and that no further defect reaches this mode |

The first two are checks of syntax and options. That the compatible mode is consistent, and that compiled code agrees with it, would need metatheory that we don't have.

**For full Cubical, no.** Issue 8974 lies in the comparison of ordinary Glue terms, and `ua` is made of those. A list of allowed names can't exclude it. So the defensible position is **independent proofs in the core, with Cubical evidence beside them**.

## 4. The candidate toolchain

The candidate is `master` with both open pull requests, and the Cubical library 0.9 with two changes: its own fix for the fixities (from CA7) and the change of levels above. The pilot's tests ran on a copy ([pin](../../agda/caf1/recorded/pilot-pin.txt), [2.9.0](../../agda/caf1/recorded/pilot-v290.txt), [candidate](../../agda/caf1/recorded/pilot-allFixes.txt)).

| Tests of the pilot | Pin | 2.9.0 | Candidate |
| --- | --- | --- | --- |
| Accepted files | 98 of 98 | 98 of 98 | 98 of 98 |
| Files that must be refused | 78 refused | 78 refused | 78 refused |
| … of them with other words or another error name | 0 | 52 | 52, the same ones |
| Two faults in the generator (CA4A, CA8) | found | found | found |
| Compiled routes: answers and generated code | as expected | as expected | as expected |
| Compiled clients | as expected | as expected | as expected |
| Seconds: library, proofs, refusals, mutations | 111, 350, 41, 304 | 64, 152, 40, 149 | 59, 152, 43, 147 |

The times are single runs, all three at once on one machine. The pin took about twice as long as the other two in most groups. So the newer versions aren't slower, and we claim no more.

**The changed diagnostics all come with 2.9.0, and none with a fix.**

- 27 refusals by our generator are now called `UserError` instead of `GenericDocError`. The reason that each file names is still in the message.
- 6 are now `UnequalTypes` and not `UnequalTerms`, since Agda separates types from terms. All but `RowMissing` also word the message differently.
- 19 keep `UnequalTerms`. The message now says "The terms … and … are not equal" where it had `!=`.

A move would mean editing those 52 expectations. **We withhold a recommendation to move**: two of the fixes aren't merged, issue 6990 is open, and the whole library wasn't checked.

## 5. Recommendations

**Current research.**

1. Stay on the present pin. Prove every primary claim in the core, as CA8 and CA9 do, and label Cubical theorems provisional.
2. Keep `-W error` in every mode with `--erasure`. It is the only guard we have against issue 6990. Never switch off `UnsupportedIndexedMatch`.
3. Describe the search for primitive names in `check.sh` as hygiene. It doesn't exclude the defects.
4. Don't let a run-time value or proof come from an erased contradiction: a client's *run-time* laws should come from the core.

**Future production assurance.** Reconsider when all of these hold:

| Blocker | Check that resolves it |
| --- | --- |
| 9032, 9031 and 8974 fixed in one release | `agda/caf1/run.sh judge <path to its bin/agda>` |
| 6990 fixed, or its step refused without relying on a warning | The same command. It fails while `ErasedMatch` is accepted |
| A library that goes with that release | `run.sh pilot`, and a check of the whole library |
| Confidence beyond known defects | None that we can run. It needs metatheory, or an independent checker |

**Upstream.** Nothing was sent. If Tim wants to write, three things may be new to the maintainers: the closed contradiction from the first step of 8974, the use of a negated `∀ φ` inside `mkGComp` (a question, not a defect that we can show), and a small `--safe` program for 6990 with its proof. We didn't see the current discussions of 9031, 9032 and the two pull requests (section 6), so check there first.

**For the other threads.** To test a revision of theirs, run `agda/caf1/run.sh judge pin` for the compiler and `run.sh exposure` for the roots. New roots go in the list in `exposure.sh`.

## 6. Limits

- **Sources upstream.** The commits and tests were read from Git on 24 December. GitHub's pages for issues 9031, 9032 and both pull requests couldn't be read, since the fetching service was over its limit. Of 8974 and 6990 we read stored copies from 13 December and 27 September. A later comment may change a detail.
- **"Open"** for the two pull requests means that their commits aren't in `master`, whose head on 24 December was still `153f16c7`.
- The six upstream versions are built with GHC 9.12.5 and without upstream's `-Werror`. The five that only serve comparison are built without optimisation.
- These probes find known defects. A compiler that passes `judge` isn't thereby sound.
- Only the GHC backend was run.
- `run.sh pilot` repeats the accepted and refused files, both faults, the routes and the clients. It leaves out `check.sh`'s searches of import lists and of generated Haskell, and the separate programs in `agda/ca9a` and `agda/ca9b`.

## 7. How to repeat it

| Command | What it does |
| --- | --- |
| `agda/caf1/run.sh observe` | The table of section 2, compared with the recorded one. It records history and never fails because a defect is gone |
| `agda/caf1/run.sh judge [compiler]` | The criterion: fails if a contradiction or a wrong answer is accepted, or a control is lost |
| `agda/caf1/run.sh exposure` | Section 3 |
| `agda/caf1/run.sh pilot <compiler>` | Section 4 |
| `agda/scripts/check.sh` | The ordinary check of the pilot, which none of this touches |

The first use builds six versions of Agda, about an hour on four cores. `observe` then takes two minutes, the others three to eighteen. All sources are pinned by hash in `agda/caf1/toolchain.nix`.
