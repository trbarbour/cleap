# Report: step CAF2 (the evidence for each Agda root)

24 December 2026 · Claude for Timothy Barbour · Brief [TASK-CAF2](../TASK-CAF2.md) · Trace [`doc/trace/CAF2.md`](../trace/CAF2.md) · Base `e9da3fd` · Everything run is under [`agda/caf2/`](../../agda/caf2/)

## 1. Answer

**Every CA8 and CA9 core root that we audited is in the compatible core, by Agda's own account of what it imports and with which options.** So are all 81 modules under `src` and `clients` that ask for exactly the core's options. No current claim of the pilot is affected.

**One guard is weaker than CAF1 said.** `-W error` stops the unsound program of issue 6990, but one module can switch that warning off in its own first line. Agda then accepts the program under the pilot's own settings: `false` is proved and `true` is printed. No module of the pilot does this today, and the pilot's check wouldn't notice one that did. The new root checker does.

**Recommendation: add the root checker to CI as a sixth part of the Agda job** (section 6). Until then, a one-line search in `check.sh` closes the gap that we found.

## 2. The three programs on the pin

Each case ran in a directory of its own for each policy, with its own interfaces. *Strict* is the pilot's policy, `-W error` in the library file. *Diagnostic* is CAF1's, `--no-libraries -W noUnsupportedIndexedMatch`. The control `MainExplicit` replaces the univalent transport by an explicit map.

| Program, policy | Source accepted | Proof of the expected value | Program accepted | Compiled | Exit | Printed | Verdict |
| --- | --- | --- | --- | --- | --- | --- | --- |
| `MainI6990`, strict | **refused**: `UnsupportedIndexedMatch` at `ErasedMatch.agda:13` | not reached | not reached | not reached | | | barred by a warning |
| `MainI6990`, diagnostic | yes | `false` | yes | yes | 0 | **`true`** | reproduced |
| `MainI9032`, strict | yes | `false` | yes | yes | 0 | **`true`** | reproduced |
| `MainI9032`, diagnostic | yes | `false` | yes | yes | 0 | **`true`** | reproduced |
| `MainExplicit`, both | yes | `false` | yes | yes | 0 | `false` | control holds |

- **The proof is a stage of its own.** Each file in [`claims/`](../../agda/caf2/claims/) states the expected value in a separate module, so a printed value is never taken for a proof.
- **Options and modes** are read from the compiled interfaces, for every module of every case. They are the records `Modes` in [`recorded/evidence.tsv`](../../agda/caf2/recorded/evidence.tsv).
- **Nothing changed against CAF1.** Its [`observed.txt`](../../agda/caf1/recorded/observed.txt) gives the same outcome for all three programs, with the warning switched off. The strict row of 6990 is the only difference, and the policy explains it.

**A warning isn't a fix.** In the strict row the unsound rule is still there. The tool therefore has a separate verdict for it, and never counts it as excluded. Two observations show the difference:

- The strict policy also refuses `ErasedMatchInErased`, a valid control. The warning marks a kind of match, not the unsound ones.
- With `-WnoUnsupportedIndexedMatch` in the first line of `ErasedMatch`, everything is accepted, even with `-W error` in the library file and on the command line. Agda allows this for warnings that it calls benign, and this is one. It refuses to switch off the errors that `--safe` rests on. We tried postulates, termination, positivity and `primEraseEquality`.

We ran the same cases on two other compilers, already built for CAF1:

| Compiler | 6990 strict / diagnostic | 9032 | 9031 | 8974, both forms |
| --- | --- | --- | --- | --- |
| 2.8.0.2, the pin | barred / reproduced | reproduced | reproduced | reproduced |
| 2.9.0 | barred / reproduced | reproduced | reproduced | reproduced |
| Upstream with both proposed fixes | barred / reproduced | excluded | excluded | excluded |

## 3. The classifier

`agda/caf2/run.sh classify <evidence>` gives each compiler, policy and defect one verdict:

| Verdict | Meaning |
| --- | --- |
| reproduced | The false claim was accepted, and a program printed the other value |
| barred by a warning | Refused only because warnings are errors |
| excluded | Refused at the step at fault, with the error, file and line known from the fix |
| inconclusive | Anything else |

It exits with 0 only if all are excluded, 1 if a defect was seen or barred, and 2 if anything is undecided. A log with a case missing, repeated or unknown gets no verdict at all. A case whose list of modules isn't complete is inconclusive. Before any verdict, six positive controls must hold for that compiler and policy.

**An unknown fix is undecided, not clean.** No fix of 6990 exists, so there is no diagnostic to expect. When one appears, someone must look at it and add a line. Until then no compiler can be reported clean.

The self-test damages the recorded log of 222 records, in 27 ways. Each kind of damage is applied at every place that it fits, one at a time. It covers all that the brief names: a missing or repeated case, an unknown mode, another error, a crash, empty output, the other Boolean and a broken control. In each case the affected verdicts become inconclusive, or the log is refused, and the unaffected verdicts stay. Results: [`recorded/selftest.txt`](../../agda/caf2/recorded/selftest.txt).

## 4. The root checker

`agda/caf2/run.sh roots <root>...` takes any modules of the pilot, so future roots need no change to the tool. For each root:

1. Agda checks a fresh copy, writes its dependency graph and says which file each module came from. A line of either that isn't understood is a failure.
2. Every module must have exactly one source among all the places where Agda looks, and it must be the one used.
3. A small program linked with the pin's own Agda library reads each interface: options, imports, warnings, postulates, replacements in compiled code. The source must be the one that the interface was made from. The imports must agree with the graph.
4. Every project module must have **all** the options that an empty core module has. That module has its own library file, so weakening the pilot's file is noticed too.
5. Only the builtin modules in a written list may be imported, and no library module.

It exits with 0 if all roots are in the core, 1 if one isn't, and 2 if there is no verdict.

| Roots | Modules, builtins included |
| --- | --- |
| CA8: `Search.Consumer`, `SearchCertified`, `SearchPlain` | 49, 50, 34 |
| CA9A: `Naturals`, `Products`, `Labels`, `Canonical` | 12, 12, 13, 11 |
| CA9B: `Examples`, `Controls`, `ScriptProof` | 16, 17, 19 |
| CA9C: `Universal`, `Bridge`, `Partial`, `Cases`, `Observers` | 20, 51, 18, 56, 20 |

Machine-readable result: [`recorded/roots.tsv`](../../agda/caf2/recorded/roots.tsv). The self-test changes a module far below a root, on copies:

| Change in `Kics.Bag`, below `CA9A.Canonical` | Agda | Root checker |
| --- | --- | --- |
| Imports `Agda.Builtin.IO` | accepts | **fails**, names the module |
| Its twin, imports `Agda.Builtin.Char` | accepts | passes |
| Switches off `UnsupportedIndexedMatch` | accepts | **fails**, names the warning |
| Another termination depth | accepts | **fails**, names the option |
| Imports Glue, or the Cubical library, or uses `--erasure` | refuses | no verdict |
| Imports a module that doesn't exist | refuses | no verdict |

It also fails if a module exists in two places, or if the pilot's library file drops `-W error`.

**The trusted boundary**, which this evidence rests on and doesn't check:

- Agda's type checker for the compatible mode, and its reports: graph, trace and interfaces. The checker reads them with Agda's own code, so it isn't a second opinion on Agda.
- Fourteen of Agda's own modules, listed as `trusted` in the result with their postulates. These are the types `Char`, `Float`, `String`, `Word64` and `Level`, and the reflection interface.
- Agda's compiler, GHC and the runtime system, for any program that is run.
- Nix and the pinned downloads.

## 5. What remains unchecked

- **Truth of the statements.** The checker says what a root rests on, not that its theorem says the right thing.
- **Unknown defects.** The classifier knows five reported ones. Excluding them doesn't make a compiler sound.
- **Provisional roots.** Modules in the Cubical and erased modes are rightly outside the core. The tool says so and doesn't grade them.
- **The Haskell in the clients' drivers** (`clients/main`), which isn't in the core.
- **Other compilers.** We ran three of CAF1's eight. The rest take the same command.

## 6. Proposal for CI

Two changes, both to shared files, so neither is made here.

**Now, one line in `agda/scripts/check.sh`**, beside the search for primitive names. It costs nothing:

```sh
if grep -rnE '^\{-# OPTIONS[^#]*-W' src clients; then fail "a module changes its own warnings"; fi
```

This reads text, so it misses a pragma written over several lines. It guards against accident.

**Then a part `roots` of the Agda job** that runs `run.sh roots` on the list in [`core-roots.txt`](../../agda/caf2/core-roots.txt).

| | Cost measured here |
| --- | --- |
| `Search.Consumer` alone | 2 min 8 s |
| The 15 listed roots | about 3 min |
| All 81 modules with the core's options | 4 min 36 s |
| Self-test of both tools | 1 min 13 s |
| Extra download | about 2.0 GB unpacked, for Agda as a Haskell library. The present toolchain is 4.3 GB |

It would run on a machine of its own beside the other five parts, so it should add no waiting time if they stay slower. That is a guess until it is timed on GitHub's machines. It could then replace the comparison with `expected/core-imports.txt`, which reads options from the text. The self-test need only run when `agda/caf2/` changes. We don't propose the classifier for CI: it matters when the pin changes.

**Upkeep.** The reader uses Agda's internal interface format, so a new pin may need a few lines there. It compiled without change on 2.8.0.2, 2.9.0 and upstream's current code. A new builtin needs one line in `allowedBuiltins` and a reason.

## 7. Replay

```sh
agda/caf2/run.sh replay                                  # about 4 minutes; exits 0
agda/caf2/run.sh roots src/Search/Consumer.agda          # any roots
agda/caf2/run.sh matrix pin v290 allFixes > evidence     # allFixes is built from source at first
agda/caf2/run.sh classify evidence                       # exits 1: defects are there
```

`replay` runs the self-test, repeats the pin's 74 records and compares the verdicts, shows the warning switched off, and audits the listed roots.
