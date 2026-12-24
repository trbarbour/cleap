# Step CA8: a compiled search whose client can use a proof about its answers (24 December)

Source: `doc/TASK-CA8.md` (PR 433), and Tim's "Add it to CA8" of 24 December for the one requirement that CU1 had left. Report `doc/reports/REPORT-CA8.md`. Code under `agda/`. The generator, the Lean build, `ci.yml` and the toolchain's pin are unchanged.

| Requirement of the brief | Met by | Verified by |
| --- | --- | --- |
| §1 One result for list, status and evidence, at the requested fuel | `Search.Certificate.Certificate`, indexed by its result; `this-run` | `certificate`, by `refl` |
| §1 Translation for every input, by the rules | `Search.UpTo.translated`, from `upToᵗ` and `numᵗ` through `closed-correct` | Three modes of `check.sh`; `upToCall 2 ≡ upToTwoᴱ` by `refl` |
| §1 Soundness on every run; exactness given exhaustion | Fields `soundness`, `exactness`; `source`, `complete` | `two-on-a-cut`; `test/refused/ExactFromCut`, `ExactUnasked` |
| §1 A cut proves neither absence nor incompleteness of a fibre | The type of `exactness` | `one-is-missing`, `cut-is-not-exact` for one run, no general claim |
| §2 Plain client, and a core consumer that uses the inverse laws | `clients/SearchPlain`, `Search.Consumer` | Compiled and run; `listed`, `recovered`, `absent` |
| §2 Proof apart | `Univalence.Enumeration`, `clients/SearchProof` | Accepted; no program imports them unerased |
| §2 Erased interface | `Univalence.Searched`, `clients/SearchWithEvidence` | Compiled and run; generated Haskell |
| §2 Dependent comparison, position convention | `Search.Positions`, `enumerateS`, `by-position`, `transported`, `agreement`, `recovers` | For any certificate, exhaustion, value and number |
| §3 Table | `clients/search.txt`, and `Search.Consumer` by `refl` | `clients` in `check.sh`; status and bag compared apart |
| §3 Multiplicity | `two-zeros`, `two-occurrences`, `wrong-listing` | `test/refused/SwappedListing`; `z 1` in the table |
| §3 Missing or misattached agreement | `test/refused/AgreementMissing`, `AgreementOfAnother` | Refused, each beside an accepted twin and the operation |
| §3 Recursive collision | `recursive_collision` in `check.sh`, `test/refused/RecursiveCollision` | Compiled plain mutant prints `exhausted 2 0`; evidence refused at `upToᵗ` |
| §3 Existing mutation | `faulty_generator`, unchanged | `check.sh` |
| §4 Core apart, its imports recorded, a forbidden dependency caught | `expected/core-imports.txt`, `core_imports` in `check.sh`; the route `cubical-compatible` | Two planted imports, one accepted by Agda and one refused by it |
| §5 Costs | `agda/scripts/measure.py`, by hand | Report, section 6 |
| CU1: the input chooses the equivalence, in both directions | `Reading`, `Plain`, `WithEvidence` (`returnAll`) of CA7 | Seven more rows of `clients/expected.txt` |

## Foundational issues

| Agda issue | Kind | Evidence it touches | Status here |
| --- | --- | --- | --- |
| [9032](https://github.com/agda/agda/issues/9032) | Consistency, `primFaceForall` | `Univalence.*`, `SearchProof`, erased obligations | Reproduced on 2.8.0.2 in full and erased Cubical (CA7); refused in the core's mode |
| [9031](https://github.com/agda/agda/issues/9031) | Consistency, `primGlue` at two levels | The same | Not reproduced in CA8; CAF1 reports it on 2.8.0.2 and 2.9.0 |
| [6990](https://github.com/agda/agda/issues/6990) | Erasure and execution, a match on erased equality | `SearchWithEvidence`, `WithEvidence` as programs | Not reproduced in CA8; CAF1 reports a wrong printed answer on 2.8.0.2 and 2.9.0, in this mode. Agda warns, and our check makes warnings errors. No code of ours that runs matches on an erased argument |
| [8974](https://github.com/agda/agda/issues/8974) | Consistency, fixed after 2.9.0 | `Univalence.*` | Not reproduced in CA8; CAF1 reports it on 2.8.0.2 and 2.9.0 |

None of them is known to be used by our proofs, and that isn't evidence of soundness.

## Decisions, and what was rejected

**The certificate is indexed by the result**, and doesn't compute one. A client that has a list can't pair it with evidence about another run. The rejected form was a pair of a list and a statement about `search`, which leaves the link to the reader.

**`Verdict` of `Kics.Runtime` was not extended.** It drops the translation, and its `some` promises less than soundness with distinct positions. It stays as it is for its present users.

**Queries are a type with two cases.** So one certificate and one driver cover the recursion and the value that occurs twice, whose types differ.

**The equation is about each position.** A theorem about the count alone was rejected, since `swapped` satisfies it.

**The fault is in the callee's supply, not in `ident`.** It is the mistake of forgetting to split. The rules for `_+_`, `coin` and `double` still hold with it, so the refusal is at `upTo`.

**The core's imports are a recorded list**, and not a pattern of allowed names: any new dependency shows as a difference to be reviewed.

**A fourth client was added**, `SearchCertified`, since the brief asks for the simplest interface that the evidence supports.

## Left open

Replay of evidence after a run. Agda issues 9031, 6990 and 8974 on our pin, before any change of assurance or pin: CAF1 has these.
