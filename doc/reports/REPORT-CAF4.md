# Report: step CAF4 (an example for Agda issue 6990)

24 December 2026 · Claude for Timothy Barbour · Brief [TASK-CAF4](../TASK-CAF4.md) · Trace [`doc/trace/CAF4.md`](../trace/CAF4.md) · Base `c524fd6` · Example and replay: [`agda/caf4/`](../../agda/caf4/README.md) · Drafts: [NOTE-AGDA-UPSTREAM](../NOTE-AGDA-UPSTREAM.md)

## 1. Answer

**Yes, there is a smaller example with a checked proof.** One Boolean is proved false under `--safe`, with only Agda's builtin modules, and the compiled program prints `true`. The only postulate in our files is the one for output. The result is the same on our pin, on Agda 2.9.0 and on upstream's `master`.

**`-W error` stops this program, and only by a warning.** One module can switch the warning off for itself, and the warning also refuses harmless code. It is a useful precaution and not a fix.

**Recommendation: send the comment on the issue, after a person has read the issue's comments on the live page.** It isn't urgent. The issue already explains the defect. We add a program without assumptions, and tests, of which upstream has none. Nothing has been sent.

**An independent replay confirmed the example** on all three versions (section 5). It also found faults in our texts, which are corrected.

## 2. What upstream has already

Read on 24 December 2026. `master` is at `153f16c7`, and the latest release is 2.9.0.

| Source | State | What it says |
| --- | --- | --- |
| [#6990](https://github.com/agda/agda/issues/6990) | Open since November 2023, last changed 4 March 2026, milestone "later" | The faulty clause, a program that prints `true`, the warning. Its author expects that every postulate but output can be removed. The comments favour rejecting the clause in the checker for left-hand sides, also under `--without-K`, and advise against relying on the warning |
| [#8758](https://github.com/agda/agda/issues/8758) | Open since September 2026 | Asks for a theory of matching under erasure. Cites #6990 as accepted wrongly |
| Tests at `153f16c7` | None names 6990, and we found none with this match | `Issue4784*` and `Erased-matches-*` are about related rules |

**No fix exists, and no equivalent test.** So the overlap is with the text of the issue. What is ours is small: the assumptions are gone, the program has 93 lines where the original has 164, and the tests are ready. Without blank lines and comments it is 67 lines against 103.

## 3. The example

| Module | Role | Assumptions |
| --- | --- | --- |
| `Unbox` | The clause that should be rejected, for two elements of any type. The issue's `bad` has two types | None. It is the defect |
| `Swap` | An erased path that swaps the Booleans, by `primGlue`, with a proof that `not` is an equivalence | None |
| `Flipped` | `flipped : Bool`, and the erased proof `flipped-is-false : Path flipped false` | `Unbox` |
| `Control` | The same claim, with the map `not` in place of the cast | None. It doesn't import `Unbox` |
| `Print`, `Main*` | Output and entry points, not `--safe` | The postulate `putStrLn` and its Haskell binding |

No proof module imports `Print`. The replay checks the proof modules in a directory where the others don't exist yet. What remains trusted: Agda, its builtin modules, GHC and its runtime.

**From the proof to the output.**

| Step | Text |
| --- | --- |
| Proved | `flipped-is-false : Path flipped false`, by `agrees swap true`. `agrees` holds for every path |
| Tied to the value | `answer = record { value = flipped ; proof = flipped-is-false }` |
| Printed | `print (False.value answer)` |
| Haskell for the value | `d_flipped_28 = coe MAlonzo.Code.Agda.Builtin.Bool.C_true_10` |
| Haskell for the output | `coe MAlonzo.Code.Print.d_print_4 (coe MAlonzo.Code.Flipped.d_flipped_28)` |

So the program prints the very definition that the proof is about, and the compiler has reduced it to the constant `true`. The proof is erased. **It is a proof, not a computation:** Agda doesn't evaluate `flipped` to either Boolean. It stops at `unbox` applied to a transported equation, so `flipped` equals neither `true` nor `false` by definition. That is what the warning announces.

## 4. The matrix

Four policies, on three compilers. All three give the same table, [`expected.tsv`](../../agda/caf4/expected.tsv). Versions and exit codes: [`recorded/runs.txt`](../../agda/caf4/recorded/runs.txt).

| Policy | The match | Proof of `false` | Program prints | Control prints | Literals |
| --- | --- | --- | --- | --- | --- |
| Default | accepted, with the warning | accepted | **`true`** | `false` | right |
| `-W error` for the project | **refused**: `UnsupportedIndexedMatch` at `Unbox.agda:13` | not reached, for the same reason | not compiled | `false` | right |
| The same, and `Unbox` switches the warning off | accepted | accepted | **`true`** | `false` | right |
| The warning switched off for all | accepted | accepted | **`true`** | `false` | right |

| Compiler | Source | GHC |
| --- | --- | --- |
| Agda 2.8.0.2, our pin | Hackage, by nixpkgs | 9.12.4 |
| Agda 2.9.0, the latest release | the same | 9.12.5 |
| Agda at `153f16c7`, which calls itself 2.10.0 | GitHub | 9.12.5 |

- **The override** is one option, `-WnoUnsupportedIndexedMatch`, in the first line of `Unbox`. The replay stores the diff.
- **Agreement with CAF2.** The rows for `-W error` and for the warning switched off give what [CAF2](REPORT-CAF2.md) recorded for its strict and diagnostic policies on the pin and on 2.9.0. The local override agrees with CAF2's separate run on the pin. CAF2 didn't run plain `master`. The files differ from CAF1's: there is one Cubical mode and not two, and a shorter proof of the equivalence.
- **Other settings, on the pin only:** `--ghc-strict` and `--ghc-strict-data` also give `true`. The JavaScript backend refuses the program on 2.9.0 (`CubicalCompilationNotSupported`, found by the reviewer).
- **The original program** of the issue still prints `true` on the pin and on 2.9.0.

**The replay can say no.** With a stand-in compiler that refuses `Unbox` for a new reason, it exits with 1 and names the reason. With one that refuses the control, it exits with 2.

## 5. Independent verification

**Confirmed, with corrections to the texts.**

| | |
| --- | --- |
| Reviewer | Claude (Opus 5.6) in another thread, in a fresh container, without the tools of CAF1 and CAF2. Not a person |
| Revision | `c3b6082`. The example, `replay.sh` and `expected.tsv` haven't changed since |
| Commands | The README by hand, `replay.sh`, and the draft's two files in an empty directory, on all three compilers |
| Results | `Main` prints `true` and `MainControl` prints `false`. All three tables are identical to `expected.tsv` |
| Proof to output | `False.value answer ≡ flipped` and, erased, `False.proof answer ≡ flipped-is-false` hold by `refl`. The Haskell is as in section 3 |
| Options | A postulate added to any proof module is refused, `SafeFlagPostulate`. `--safe` refuses `Print` and `Main` |
| Second source | The official binary of Agda 2.8.0 also gives `true`. The other compilers came from our `compilers.nix`, so their provenance is shared |

**Discrepancies, all in the texts and all corrected:** a wrong reason in the comment of `Issue6990-without-K`; no credit in the draft for what the issue's comments already say about the warning; no statement that both `Fail` tests fail today; the missing record for `test/Bugs`; and five smaller points of wording.

**Still open:** a reading by a person. The reviewer, like us, saw the issue's comments only in short quotes from a copy of 27 September. The exact text and its release are Tim's.

## 6. Tests for upstream

Three files in [`upstream-tests/`](../../agda/caf4/upstream-tests/), run with upstream's own `agda-tests` on a disposable copy of `153f16c7`:

| Test | Today | After a fix |
| --- | --- | --- |
| `Fail/Issue6990`: the clause under `--cubical-compatible` | fails, "unexpected success" | passes once its message is recorded |
| `Fail/Issue6990-without-K`: the clause under `--without-K` | fails, "unexpected success". There isn't even a warning | the same |
| `Succeed/Issue6990`: an erased result, and a constructor argument that isn't erased | passes, with the recorded warnings | should still pass. Its warnings may change |

Until there is a fix, the first two would break upstream's test run. As a record of a known bug they can go in `test/Bugs`. They pass there today, the first one with its warning recorded in `Bugs/Issue6990.warn`. We tried that too.

**The two clauses matter for different reasons.** Under `--cubical-compatible` the clause leads to the wrong Boolean. Under `--without-K` it can't, because a Cubical module may not import such a module. It should be refused there because `--without-K` is meant to accept only what `--cubical-compatible` can. The clause is also accepted without a warning under `--with-K`. One comment on the issue says that it shouldn't be, but we saw no decision, so there is no test for it.

**A type-checking test is enough for this clause.** It fails as soon as the clause is accepted again, in a fraction of a second and without GHC. It doesn't notice another route to the same wrong answer. That would need a program that runs and prints, but once the clause is refused, this program can no longer be compiled. So we don't propose one. We make no proposal about how the checker should refuse the clause.

## 7. Other advice

**Pull requests [9033](https://github.com/agda/agda/pull/9033) and [9034](https://github.com/agda/agda/pull/9034). Say nothing.**

- **9034, the fix of 9032,** was approved upstream today. It has the refused example and a second file with nine laws, among them stability when two variables are identified. We see no gap. The negated face inside `mkGComp` remains a question to which we have no example.
- **9033, the fix of 9031,** is under discussion: a reviewer prefers the larger of the two levels, and the author reports that this breaks a reduction. Its test covers the invalid type. The opposite order of levels, a small base under large types, has no test of its own. That matters only once the design is settled.
- **8974** already contains two complete contradictions. [CAF1](REPORT-CAF1.md), section 5, says that ours may be new. It isn't.

**Compiling transport ([#3753](https://github.com/agda/agda/issues/3753)). Withhold.** The outline in the [note](../NOTE-AGDA-UPSTREAM.md) is limited to transport along an equivalence that is written in the program. Our clients manage with explicit maps, so we have no need to show.

## 8. Limits

- GitHub's pages for issues 6990 and 3753 were read in stored copies of 27 September. The search interface gives the current state and dates: 6990 hasn't changed since March. Read the live page before sending anything.
- One operating system, x86_64 Linux, and GHC 9.12 only.
- The search for equivalent tests was by text: the number of the issue, and constructors with erased arguments.
- An example shows that the defect is there. It says nothing about what else may be wrong.

## 9. How to repeat it

```sh
cd agda/caf4
nix-shell --pure compilers.nix -A pin --run ./replay.sh       # or release, or master (built from source at first)
```

The pilot's own check, `agda/scripts/check.sh`, doesn't read `agda/caf4/`. CI runs it on this branch.
