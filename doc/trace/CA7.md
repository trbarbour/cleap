# Step CA7: which Cubical interfaces an executable client can use (24 December)

Source: `doc/TASK-CA7.md` (PR 423). Report `doc/reports/REPORT-CA7.md`. Code under `agda/`. The generator, the Lean build, `ci.yml` and the toolchain's pin are unchanged.

| Requirement of the brief | Met by | Verified by |
| --- | --- | --- |
| Interface with two encodings, independent observations, a swapped equivalence | `Interface.Choice` | Three modes of `check.sh`; `straight-keeps`, `crossed-breaks` |
| The exact map related to transport, on a variable input | `Univalence.Choice` | `forward`, `backward`; `forward-reduces` by `refl` |
| Closed reduction, open equation, goals that need a lemma | `Univalence.Choice` | `closed-…`, `moved-pick`; `test/refused/OpenObservation` |
| A client that uses the operation and the theorem | `clients/WithEvidence`, `Univalence.Verified` | Compiled and run |
| The separate route | `clients/Plain`, `clients/PlainProof` | Compiled and run; accepted |
| Input at run time, both tags in separate runs, a mixed sequence, a truth table | `clients/Reading`, `clients/main`, `clients/expected.txt` | `clients` in `check.sh` |
| Full Cubical as entry point, with a control without univalence | `MainFullTransport`, `MainFull` | `CubicalCompilationNotSupported` |
| Evidence of erasure | Generated Haskell | Three tests in `clients` in `check.sh` |
| Erased evidence, run-time transport, wrong theorem or operation, missing proof | Eleven files in `test/refused` | Refused with the expected error |
| A newer toolchain, and a mode without Glue | `agda/newer/` | `agda/newer/check.sh`, by hand |

## Decisions, and what was rejected

**The types are new, and `Univalence.Selection` is untouched**, since it is the baseline of CA1 and lives in a full Cubical module, whose operations can't run.

**Any correspondence satisfies `Verified`.** We could have put the branch law into it, which would exclude `crossed`. Keeping them apart shows that agreement with univalence doesn't choose the map.

**The branch law is in the core.** It needs no paths, and there it serves both kinds of client.

**The clients aren't part of the route copies.** Those replace the mode in the text, and here each file's mode is what is tested.

**The build of Agda 2.9.0 from Hackage was dropped** when the CU0 thread found it ready-built. The newest library was tried and not used, since it has renamed fields that our modules use; the fix was taken alone.

**The newer toolchain isn't in CI**, as the brief asks to keep comparisons apart from the pin.

## Left open

CA8. The rerun of Agda issues 9031 and 9032. Whether proofs in full Cubical modules avoid the generated code at the size of CA4B.
