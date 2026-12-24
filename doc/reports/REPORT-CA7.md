# Report: step CA7 (which Cubical interfaces an executable client can use)

24 December 2026 · Claude for Timothy Barbour · Brief [TASK-CA7](../TASK-CA7.md) · Trace `doc/trace/CA7.md` · Base `8f372099` · Sources `agda/src/Interface/`, `agda/src/Univalence/{Choice,Verified}.agda`, `agda/clients/`, `agda/newer/`

## 1. Answer

**A separately compiled Agda program can import one interface that holds both an operation and a theorem about it by univalence, and use both.** It works on our pin, Agda 2.8.0.2, in the mode `--erased-cubical --erasure`. The operation runs. The theorem is erased, and is used to discharge further proof obligations of the client.

Three conditions come with it:

1. **What runs can't come from a full Cubical module.** A function from one can't run, even when it uses nothing Cubical. It must be defined in the core, as our maps are, or in the erased mode, as the client's own program is.
2. **Theorems never reach run time.** They can't decide what the program does. Only explicit maps can.
3. **A client in the core's own mode can't import such an interface.** It gets the operation, and laws stated with builtin equality.

**We recommend this mode for CA8, with the core as it is and the proofs in full Cubical modules.** A separate proof module remains the fallback. Section 6 has a test for CA8.

## 2. The experiment

A two-way choice is encoded as `left`/`right` and as `c0`/`c1`. Two conversions are given with their inverses: `straight`, and `crossed`, which swaps the codes. Each encoding has its own definition of the branch it picks, and neither mentions the other.

| Statement | `straight` | `crossed` |
| --- | --- | --- |
| Both inverse laws | hold | hold |
| Is transport along its own equivalence, forward and back, on any input | proved | proved |
| Keeps the branch | proved | refuted (`crossed-breaks`) |

So the agreement with univalence says nothing about whether the conversion is the intended one. Only the branch law does.

**Which goals need a lemma.** For these two types, transport on a variable input reduces to the explicit map, so `refl` proves the agreement. This is particular to data types without parameters. For any correspondence at all, the library's computation theorem `uaβ` is needed. The transported *observation*, on branches of a variable type, is stuck and needs two steps by `transportRefl`.

## 3. The clients

Each program reads a route and a list of sides from standard input, so its input isn't known when it is compiled. The answers are compared with `clients/expected.txt`, written by hand from the meaning of the letters.

| Input | Answer | Input | Answer |
| --- | --- | --- | --- |
| `sL` | `c0:left` | `xL` | `c1:right` |
| `sR` | `c1:right` | `xR` | `c0:left` |
| `sLRRL` | `c0:left c1:right c1:right c0:left` | `xLRRL` | `c1:right c0:left c0:left c1:right` |

- **`WithEvidence`** imports `Univalence.Verified`. Each converted list carries two erased proofs of its own: that it is the transport of the input list along univalence, and that it picks the same branches. Both are proved from imported theorems. The route is a run-time choice between two explicit maps.
- **`Plain`** imports the core alone. It proves the second obligation from the core's branch law. It can't state the first.
- **`PlainProof`** is a full Cubical module that proves the first obligation about the function that `Plain` runs. Nothing that runs can import it.

**What survives erasure.** In the generated Haskell a converted list is a `newtype` around its codes, and the verified interface is a pair of maps, taken from `Interface.Choice`. No module of the proofs or of the Cubical library is generated. `check.sh` checks these facts. The inspection covers the generated text, and not what GHC makes of it.

## 4. The matrix, on Agda 2.8.0.2, cubical 0.9 and GHC 9.12.4

| | Core's mode, proofs apart | Erased Cubical with `--erasure` | Full Cubical as entry point |
| --- | --- | --- | --- |
| Example | `Plain`, `PlainProof` | `WithEvidence` | `MainFull`, `MainFullTransport` |
| Modules it may import | core's mode | all | all |
| Module direction that fails | core importing any Cubical module: `InfectiveImport` | none | none |
| Checked with `--safe` | yes | yes | yes; drivers aren't safe |
| Uses the operation | yes | yes | yes |
| Uses the theorem by univalence | no, only in the module apart | yes, where erased | yes |
| Closed input reduces | yes | yes, tried by hand | yes (`reduces`) |
| Generates code | yes | yes | **no**: `CubicalCompilationNotSupported` |
| Links and runs | as expected | as expected | unreachable |

The backend refuses full Cubical at the entry point whatever the program uses. `MainFull` uses no path at all, and is refused like the other. The erased client may *import* full modules, and then everything in them counts as erased.

**The same definition is shared throughout.** Proofs and programs refer to `Interface.Choice.straightTo`. Nothing is copied.

| Control in `agda/test/refused` | Refused with |
| --- | --- |
| `ErasedChoosesRoute`: an erased route selects the map | `VariableIsErased` |
| `ErasedLawChoosesCode`: a code is read off the theorem | `DefinitionIsErased` |
| `RuntimeTransport`: transport along univalence runs | `DefinitionIsErased`, at `ua` |
| `RuntimeUseOfFullOperation`: a map from a full module runs | `DefinitionIsErased` |
| `WithoutErasure`: the mode without `--erasure` | `CubicalNotErasure` |
| `PlainImportsProof`: the core's mode imports the interface | `InfectiveImport` |
| `WrongTheorem`, `WrongOperation` | `UnequalTerms`, at the two maps |
| `MissingProof` | `CoverageIssue`, at the missing field |
| `CrossedKeepsBranch` | `UnequalTerms` |
| `OpenObservation` | `UnequalTerms`, stuck at type `B` |

The first four, and the three about a wrong or missing proof, each have an accepted twin in the same file. So none is refused because of an import.

**Transport at run time.** In the erased mode transport may run along a path that doesn't use univalence. The backend compiles it as the identity. That is right only because paths by univalence are refused there, so this refusal protects the answers and not just the performance.

## 5. Agda 2.9.0

Agda 2.9.0 is out, and nixpkgs has it on a development branch. `agda/newer/check.sh` runs the same files on it, with our GHC and library. It takes about a minute and isn't part of CI. The pin is unchanged.

- **All verdicts above are the same.**
- **The library needs a small fix.** Release 0.9 doesn't parse, since the fixities of three primitives were dropped. The script makes the library's own fix. We saw no release of the library that has it.
- **There is a new mode, `--cubical=no-glue`.** It compiles, and it gives a program paths, function extensionality and transport at run time. An erased client may use what it defines at run time. But it can't import the Cubical library, so it can't state a theorem about univalence. It doesn't replace the erased mode for our purpose.

On 2.8.0.2 this mode is not available.

## 6. For CA8

**A cost to expect.** Agda compiles every module in the core's mode that a program reaches, even when it is reached only through a proof. We added an unused `import Univalence.ByLibrary` to `MainWithEvidence`, which is compiled with `--erased-cubical --erasure`. The generated Haskell grew from 0.13 MB in 32 modules to 1.18 MB in 50, including the source meaning and the generator. A clean build took 37 seconds and not 7. No code is generated for `Univalence.ByLibrary` itself, which is a full Cubical module, but the modules in the core's mode that it imports are all compiled. So moving a proof into a full Cubical module saves only that module. The large translation proofs of CA4B are in the core's mode, and would be compiled too. The remedy that remains is to keep the theorem in a module apart. CA8 should measure the list of generated modules.

**Proposed acceptance test.** One compiled program in the erased mode reads a number `n`, runs the bounded search on the generated `upTo`, and returns its answers with an erased certificate.

1. The certificate says that each value's derivations in the source are, by a path from univalence, the derivations of the tree that was searched. It comes from `closed-correct` or `open-correct`, for the very definition that runs.
2. The client uses it for an obligation of its own, for instance that the number of answers for a value is the number of source derivations. A search that was cut must be unable to produce it.
3. With the generator that reuses its parent's identity, the program without the certificate still compiles and loses an answer. The one with the certificate is refused at the certificate.
4. The report states build time, the size of the generated code, and which proofs had to stay in a module apart.

The [independent review](../REVIEW-CA7-CU0.md), section 4, sharpens this test, and we agree with its changes. It separates the translation, which holds for every run, from the completeness of the search, which needs exhaustion. It also corrects item 3: the fault that `check.sh` injects reuses a supply across sibling arguments, and can't show in `upTo`, which has one argument. CA8 needs a fault that gives two successive recursive choices the same identity.

If the certificate can't be imported at acceptable cost, the separate route still guarantees that a theorem holds of the exact function that was compiled. What a client loses is the ability to require that theorem by its types.

## 7. Trust, limits and cost

- **Outside the verified part:** `clients/main/Interact.agda` postulates one input and output function. Agda's GHC backend, GHC and the shell comparison are trusted.
- **`--safe` is weaker in the Cubical modes.** Agda issues 9032 and 9031 report that an empty type can be given an element there, through `primFaceForall` and `primGlue`. The CU0 study ran the first ([report](REPORT-CU0.md)), and we repeated it on our pin: a closed term of an empty type is accepted with `--safe` in full and in erased Cubical, and refused in the core's mode, which can't reach these primitives. We haven't run the second. `check.sh` now refuses a module of ours that names them. The Cubical library uses `primGlue`, and the first isn't used in it.
- **The operation is tiny.** This shows that the interface is feasible, and nothing about scale or speed.
- **The branch law didn't need univalence.** It is two cases of `refl` in the core. Whether a theorem that does need it is worth having in a program is CA8's question.
- **Not tried:** the JavaScript backend for the erased client, and a client in another package.

The whole check passes from a clean copy on four cores in 8.9 minutes, as long as before this step. It accepts 60 files and confirms 55 refusals. The clients' part takes about 20 seconds by itself. The faulty generator is still found, and all three routes behave as before.

## 8. Decision for Tim

**May CA8 go ahead in the erased mode, on the present pin, with the test of section 6 as the review sharpens it?** We recommend yes. Moving to Agda 2.9.0 gains nothing for it now, and would mean patching the library.
