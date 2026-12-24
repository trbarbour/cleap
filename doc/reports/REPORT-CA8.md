# Report: step CA8 (can a compiled search client use a proof about the answers it returns?)

24 December 2026 · Claude for Timothy Barbour · Brief [TASK-CA8](../TASK-CA8.md) · Trace `doc/trace/CA8.md` · Base `55f57e6b`, with CA7 at `102c358b` · Sources `agda/src/Search/`, `agda/src/Univalence/{Enumeration,Searched}.agda`, `agda/clients/Search*.agda`

## 1. Answer

**Yes. A compiled program can read `n` and a fuel, run the generated `upTo` once, and return a result that its types tie to a proof about exactly those answers.** The proof covers every `n`, every fuel and every value. It is in the compatible core, and needs nothing from Cubical Agda.

**The same guarantee is available without univalence, and we recommend that form.** We built one client more than the brief asks for. It is in the core's own mode and carries the certificate as an ordinary field.

| Route | Can a client demand the evidence by its types? | What it trusts beyond the core | Verdict |
| --- | --- | --- | --- |
| Plain client, proof beside it | No | Nothing | **Works.** The smallest program |
| Certified client in the core | Yes | Nothing | **Works. Recommended** where a client needs the evidence |
| Separate univalent proof | No | Cubical Agda, for that proof alone | **Works.** Keep for study |
| Erased interface with univalence | Yes | Cubical Agda, and erasure for the program | **Works on our tests; its assurance is provisional** (section 7). A program 0.6 MB smaller, and no stronger guarantee |

The univalent theorem says that a transported listing returns what the explicit maps select. A client that has the explicit maps has the conclusion already. The proof that connects the two is short, and it saved none of the other proofs.

**The proof does catch a generator fault that replay accepts.** With two successive choices of `upTo` sharing an identity, the plain client compiles and answers `2 0` to `upTo 2`, exhausted. Each client that asks for the evidence is refused, at the translation of `upTo`.

## 2. The contract

One value `result q fuel` is searched once. For a value `v`, write S for its source derivations, D for its derivations in the tree, and M for its positions in the returned list.

| Field of `Certificate e t n result` | Statement | When |
| --- | --- | --- |
| `this-run` | `result ≡ search n [] t` | always |
| `translation` | S ≅ D | always, whatever the fuel |
| `soundness`, and `source` from it | M → D, M → S | always, also after a cut |
| `distinct` | two positions never have the same derivation | always |
| `exactness`, and `complete` from it | M ≅ D, M ≅ S | given `Exhausted (status result)` |
| `same-map` | exactness sends a position where soundness does | given exhaustion |

The status decides at run time what a client may conclude. The premise of `exactness` has no proof when the status is `cut`.

**Variable input.** `upToCall n` is the source expression `upTo n`. `Search.UpTo.translated` relates it to `upToᴸ (left s) (numᴸ n)`, by the rule for calls, a numeral witness by recursion on `n`, and the existing `upToᵗ`. `closed-correct` gives the translation. `certified` is then about `result (up-to n) fuel`, which is the function that all clients run. At 2 the family is the registry's own `upToTwo`, by `refl`. Nothing is inferred from tests of single numbers.

**The position convention**, stated once in `Search.Positions`: number 0 is the first occurrence of `v` from the front, and other values aren't counted. `enumerateS` lists S by these numbers. `by-position` says that entry `j` is the source derivation behind position `j` of the returned list, which is more than having the right length.

**Scope.** The theorem is about this family of programs. The parser, the reading of source intent and the generator for arbitrary declarations are outside it.

## 3. The comparison with univalence

`Univalence.Enumeration`, for any certificate, any proof of exhaustion and any value:

- `D≡S` is the path that univalence makes of the translation.
- `transported` is the listing of D by position, moved along it.
- `agreement`: entry `j` of `transported` is entry `j` of `enumerateS`. It needs `uaβ` for the entry and `transportRefl` for the number.
- `recovers`: the explicit inverse finds `j` from the transported entry. This is the client's obligation.

**What needs univalence:** only the statement of `transported`, and so `agreement`. **What doesn't:** `recovered`, the same obligation for the explicit listing, is one inverse law in the core. So are `listed` (every source derivation is in the list) and `absent` (a value not in an exhausted list has no derivation).

CA5 found that transport pays from about four or five clients of one equivalence. Here there is one client and the observation equation has to be proved too, so it doesn't pay.

## 4. The clients

All read `u <n> <fuel>` or `z <fuel>` after compilation, and print the status and the list. The table `clients/search.txt` is written by hand. `check.sh` compares the status, and separately the bag.

| Request | Status | Bag |
| --- | --- | --- |
| `upTo 0`, fuel 0 | exhausted | 0 |
| `upTo 1`, fuel 0 and 1 | cut; exhausted | none; 0, 1 |
| `upTo 2`, fuel 0, 1 and 2 | cut; cut; exhausted | none; 2; 0, 1, 2 |
| `upTo 2`, fuel 9 | exhausted | 0, 1, 2 |
| `upTo 3`, fuel 2 | cut | 2, 3 |
| `upTo 5`, fuel 5 | exhausted | 0 to 5 |
| the pair of zeros yielded twice, fuel 0 and 1 | cut; exhausted | none; twice (0,0) |

The current order (2, 1, 0) is tested in `Search.Consumer`, and isn't part of the contract.

**What is emitted.** In the erased client `Searched` and `Answer` are each a Haskell `newtype` around the result alone. What runs is `Search.Programs.result`. No Cubical module and no module of `Univalence` but the interface is generated. The plain client contains none of the modules that prove the translation or make the certificate. `check.sh` tests these facts in the generated text, and not in what GHC makes of it.

**CU1's requirement**, which Tim added to this step: CA7's clients already chose one of two equivalences at run time, forwards. Now the input also chooses which inverse runs, as in `X0110`. Each returned side is printed with the branch that it picks by its own definition, and compared with a table written by hand, on both encodings. A round trip isn't used, since two paired errors would pass it. The erased client also proves that each inverse is transport backwards along its own path.

## 5. The controls

| Control | Result |
| --- | --- |
| **Multiplicity.** `two-zeros` yields one value twice | Two positions, and two different source occurrences (`two-occurrences`) |
| The two positions swapped | Same count, and `wrong-listing` refutes that it is the listing by position |
| **A cut.** Exactness of `upTo 2` at fuel 1 | Refused, `⊤ !=< ⊥`. Soundness for its answer 2 is accepted |
| Exactness at a fuel that isn't known, without a proof of exhaustion | Refused. With the proof as a premise it is accepted |
| 1 is missing after that cut, and has a source derivation | Proved for this run (`one-is-missing`). Nothing is claimed of cuts in general |
| **The agreement left out**, or taken from another fuel | The client is refused at its own obligation. The operation beside it is accepted |
| **Recursive collision** | See below |
| The older fault, in sibling arguments | Unchanged, and still found |

**The recursive collision.** In a copy, a call is given the supply of the whole clause, as if the generator had forgotten to split it. `RecursiveCollision.agda` is refused with the right generator and accepted with this one. It shows the tree of `upTo 2` with one identity at both choices, the exhausted list 2, 0, a source derivation of 1 by the independent meaning, and so that no translation exists. The first failure in the client with evidence is the step equation of `upToᵗ`, `s₁ != false ∷ (true ∷ []) ++ s₁`. The witnesses of `_+_`, `coin` and `double`, just before it in the same file, are accepted.

## 6. Costs

Medians of three runs, with the range in brackets; seven runs of each program. Four cores of an Intel Xeon at 2.10 GHz, one job at a time. Our interface files are absent at the start, and those of the Cubical library are present. Peak memory is that of the largest process. The script is `agda/scripts/measure.py`.

| | Plain | Certified, core | Erased interface |
| --- | --- | --- | --- |
| Checking from clean | 30.7 s (29.7 to 30.9) | 120.2 s (119.2 to 121.0) | 120.1 s (118.0 to 124.1) |
| Peak memory of checking | 1.5 GB | 2.0 GB | 2.1 GB |
| Generating Haskell | 1.9 s | 3.9 s | 7.2 s |
| GHC and linking | 6.9 s | 13.9 s | 17.1 s |
| Haskell modules | 39 | 55 | 63 |
| Haskell source | 1.11 MB | 1.96 MB | 2.01 MB |
| Program | 2.07 MB | 2.70 MB | 2.07 MB |
| `upTo 600`, fuel 600 | 0.35 s | 0.36 s | 0.36 s |
| `upTo 1500`, fuel 1500 | 5.1 s (4.8 to 5.3) | 5.5 s (5.2 to 5.8) | 5.4 s (5.3 to 6.0) |
| Peak resident memory of that run, as recorded then | 62 MB | 62 MB | 62 MB |

**Correction (step CA11I, [REPORT-CA11I](REPORT-CA11I.md)).** The way in which the script read memory was not safe. For a program started as the script does it, Linux never reports less than the script's own peak so far. The last row stands all the same. Measured again on 24 December 2026 from a launcher of 2 MiB, on an Intel Xeon at 2.30 GHz, medians of seven runs:

| `upTo 1500`, fuel 1500, measured again | Plain | Certified, core | Erased interface |
| --- | --- | --- | --- |
| Process: peak resident memory | 62.3 MiB | 62.4 MiB | 62.3 MiB |
| GHC's runtime: most memory held | 60.8 MB | 60.8 MB | 60.8 MB |
| Heap: allocated in all | 122.2 MB | 122.2 MB | 122.2 MB |
| Heap: most data live at once, in separate runs | 27.2 MB | 27.2 MB | 27.2 MB |

The older memory rows count in MiB (1024 × 1024 bytes), though they say MB. The peaks of checking and of `upTo 1500` are far above the script's own, which was about 16 MiB when we ran it again, so they are the programs'. What the script prints for `u 2 2` and `u 600 600` is its own peak. This report never used those two.

The core proof with its consumer is checked in 124.6 s, and the separate univalent proof in 123.9 s, each from clean and each including the core's proof. So the univalent part adds nothing that we can measure.

- **The cost is the proof's, not univalence's.** Checking the evidence takes four times as long as checking the program. Both clients that ask for it pay the same.
- **Erasure doesn't keep the proof out of the build.** All the core modules of the proof are generated and compiled in the erased client too, among them `Translated`, `Link.Correct` and `Link.Finds`. No code is generated for the full Cubical modules.
- **Erasure does keep it out of the program, by its size.** The erased client's program is as small as the plain one. The certified client's is 0.63 MB larger. We take the reason to be that its unused field still refers to those modules, and didn't inspect the programs.
- **Running costs the same**, within the variation, in time and in each of the four amounts of memory above.
- **The plain client isn't minimal either.** It already contains the generator and, through `Link.Read`, some modules of the source meaning. Moving the lifted types and observers into a module of their own might avoid the second. We haven't tried it.

## 7. Trust

**The core stands alone.** `expected/core-imports.txt` records the 49 modules that `Search.Consumer` reaches. Each of ours has exactly the options `--safe --cubical-compatible`. `check.sh` compares the list, and tests itself with two planted imports far below the proof: `Agda.Builtin.IO`, which Agda accepts and the list doesn't, and `Univalence.Bridge`, which Agda refuses (`InfectiveImport`). The route `cubical-compatible` checks the same files in a copy that has neither `src/Univalence` nor the Cubical library.

**The Cubical results are provisional**, and none of the core's depend on them. Agda issue 9032 gives an element of an empty type in both Cubical modes on our pin, and is refused in the core's. We didn't reproduce issues 9031, 6990 and 8974 in this step. The trace lists what each could affect. That our tests pass says nothing about them.

**What this means for the erased client.** CAF1, which runs beside this step, reports early that all four reproduce on our pin. Its case of issue 6990 matters most here: in `--safe --erased-cubical --erasure`, the mode of `SearchWithEvidence`, a small program has an erased proof that its Boolean is `false`, and prints `true` when compiled. So in that mode neither an erased proof nor agreement between proof and program can be taken for granted. The result about the client is narrower:

- **The certificate itself is proved in the core**, for the same `result` that the client runs. This doesn't rest on the mode.
- **That the client's type can't be satisfied without a real certificate** does rest on the mode. An erased contradiction would satisfy it.
- **The step at fault in issue 6990 is refused in our modules.** By CAF1's report Agda warns of it (`UnsupportedIndexedMatch`), and `check.sh` makes warnings errors. The client also generates no Cubical code, and our code that runs matches on no erased argument. This rules out the known case, and doesn't show that the mode is sound.

**Trusted, and not proved:** Agda's checker, its GHC backend, GHC, the one postulated input and output function, the parsing of requests in `Asking.agda`, and the shell comparison. The evidence is used when a program is checked. It leaves nothing that could be replayed after a run.

**What the certified client in the core doesn't show.** Its evidence is a field that nothing evaluates, and not one that the compiler is obliged to remove. Section 6 shows what it adds to the program. `--erasure` can be used without any Cubical mode and might remove it. We didn't try that, as the brief excludes new assumptions about erasure.

## 8. What this says to CA9 and its joint review

CA9A, CA9B, CA9C and CAF1 were assigned (PR 436) while this step was being finished. They don't depend on it.

1. **State the correspondence and its observation in the core first**, as here, and add a path only for a client that needs one.
2. **Try transport where there are several dependent clients of one relationship.** One client isn't a fair test of it, and this step had one.
3. **Ask for a listing or a lookup, and not a count.** The swap passes every count.
4. **Expect the proof's modules in any program whose types mention them**, with erasure or without.

## 9. Reproducing this

- Whole check: `agda/scripts/check.sh`, with Nix. It accepts 73 files, confirms 61 refusals, and took 641 seconds on four cores. It took 536 seconds before this step.
- Costs: `nix-shell agda/toolchain.nix --run 'python3 agda/scripts/measure.py'`.
- The tested revision and its CI run are named in the pull request, since a commit can't name itself.
- Versions: Agda 2.8.0.2, cubical 0.9, GHC 9.12.4, all from `agda/toolchain.nix`, which is unchanged.

## 10. Decision for Tim

**Shall the certificate in the core be the interface for certified search in this study, with univalence kept to separate proof modules?** We recommend yes. The erased interface works, and should come back when a client needs a dependent construction moved that explicit maps don't give. This can wait for the joint review of CA9. No change of pin, production host or foundation follows from this step.
