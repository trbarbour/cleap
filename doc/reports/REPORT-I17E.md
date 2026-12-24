# Report: step I17E (what the recursion judge compares, and what a Lean upgrade changes in our statements)

24 December 2026 · Claude for Timothy Barbour · Brief [TASK-I17E](../TASK-I17E.md), after [the review of the Lean work](../REVIEW-LEAN-THROUGH-399.md), with what [the next one](../REVIEW-LEAN-THROUGH-413.md) asked · Trace [I17E](../trace/I17E.md) · Tools `scripts/nat-recursion/`

The pin stays on 4.36.0. L13, D29, the audit and CI are unchanged, and nobody outside the project was contacted.

## 1. The answer

**The three gaps are closed, and the result of step I17D stands**: the same declarations, budgets and residue on both versions.

**On Lean 4.37.1, every theorem of ours still says what it said on 4.36.0.** 631 of the definitions and types that our declarations reach have another text there. Each is now compared by Lean's kernel, and not only listed. No claim reaches one that may say something else. A claim here is a theorem that somebody wrote or that one of our commands made.

| | 4.37.1, frozen proofs |
| --- | --- |
| Definitions and types with another text | 631 |
| The kernel converts the old one to the new one | 137 |
| Proved equal, by one theorem (`List.utf8Encode`) | 1 |
| Different (90), or not comparable (403) | 493 |
| Statements that reach any of the 631 | 16,163 |
| Statements that reach one of the 493 | 2,199 |
| **Claims that reach one of the 493** | **0** |

The 2,199 are types of our metaprograms and what Lean adds to them. They mention Lean's own compiler structures (`Environment`, `MetavarContext`, the contexts of its monads), which change with every version.

**On 4.38.0-rc2, 727 theorems are left to look at**, over seven changes in Lean's library, most of which one short theorem each would settle (section 5).

## 2. What there is to judge (I17E.1)

`expected.py` reads the targets in the lakefile, the import lines and the files, and nothing compiled. 724 modules are expected. The builds on 4.36.0 and on 4.37.1, frozen and rebuilt, have exactly these. The fixtures of the audit are among them, and two that are only text are left out by name.

On 4.38.0-rc2, 707 are judged, three more than before: `AuditFixtures` had not been built there. The 17 that don't compile are listed in `evidence/next-absent.tsv`, each with its cause. There are three causes:

| Module | Why it doesn't compile on 4.38.0-rc2 |
| --- | --- |
| `Audit.Types` | It makes types by hand, without five fields that 4.38 wants |
| `Cleap.Bridge.V23Tests` | A message has another text |
| `AuditFixtures.Bad` | 4.38 refuses `native_decide` unless an option allows it. The fixture uses it on purpose |

## 3. Whether a changed definition says the same (I17E.2, I17E.3)

**The record.** The baseline writes each declaration down whole: type and body, and for a data type its parameters, indices, constructors in order, the types defined with it, and its recursor's rules. The candidate reads that back. "The same" now means that two declarations are equal, and fingerprints decide nothing.

**The comparison.** For a changed definition the baseline's text is declared beside the candidate's, in the candidate's kernel, and the kernel is asked to convert the one to the other. Where it doesn't, a theorem may say that they are equal. The judge gives it the baseline's own text for the left side, so it can't be about something else, and doesn't use a theorem that needs choice. What is left is reported with the change that it is laid to.

**The one theorem needed** is about `List.utf8Encode`: 4.36.0 builds the bytes of a string one by one, and 4.37.1 has them at once. Nearly every statement that mentions text reaches it, 2,243 claims among them. It uses `propext` and `Quot.sound`.

**A second change under a known name is refused.** `evidence/definitions.records.xz` has both versions of each changed definition, for both arms, and a run must reproduce it exactly. A claim over a definition that isn't the same would need a line with a reason in `evidence/reviewed.tsv`. That file is empty.

**Three numbers, kept apart:**

| Number | What it counts |
| --- | --- |
| 609 | Definitions with another text, as step I17D counted them, without data types and their parts. With those it is 631 |
| 16,163 | Our statements that reach one of them, changed in meaning or not |
| 183 | Those of the 609 that are declared in our own modules (the independent review's count) |

## 4. The review's tests

45 controls alter the judge's input, on both versions. Eleven pairs of source files (`pairs.py`) go through everything: the old file is compiled by 4.36.0, the new one by 4.37.1, and the theorem has the same text in both.

| Test | Now | The judge as it was |
| --- | --- | --- |
| T1: a module missing on one side or both, or with a reserved name | refused | Missing on both sides: not noticed. Reserved name: passed over in the version that landed first |
| T2: a second constructor for `Token` | `x = x` is marked | **Not marked.** The review was right |
| T3: constructors exchanged; another type in the group | marked | **Not marked** |
| T3: an index in place of a parameter; a field of another type | marked | Marked, by way of the constructor |
| T3: another rule of the recursor | marked | Not recorded |
| T4: an approved change, then another under the same name | refused | Landed version: the list wasn't compared at all |
| T5: two statements with one fingerprint | told apart | Taken for the same, since only fingerprints were compared |

More pairs: a predicate that says less is marked as saying something else. So is a predicate whose new text goes round what has changed. The same predicate in other words is marked as changed and found to be the same.

**What the review of this change found.** A definition was first taken for the same if its text was, though it could name something that had changed. Now it is the same only if all that it is made of is, too. And a type was compared without the constructors of the types defined together with it. Both have a test. The second review found the first of these by reading, too, and its example is one of the pairs: `p` was `middle`, which names `leaf`, and is `true` now that `leaf` has changed from `false` to `true`. `p = p` is marked. Where `leaf` stays `false` and `p` becomes `false`, it is found to be the same. With both faults repaired, 35 definitions fewer are found to be the same on 4.37.1, none of them under a claim, and the result stands.

**A fault of the older judge that this found.** Two modules of Lean's library can each hold a proof of the same lemma. Which one an environment shows depends on the imports, and the judge took one for a changed core. It now accepts any proof that the release itself has.

## 5. What 4.38.0-rc2 changes

**Three types of Lean's library have moved to another universe**: `PProd`, `PSigma` and `Quot`. `PProd α β` was in `Sort (max 1 u v)` and is now in `Sort (max u v)`, so that a pair of proofs can be a proof. Lean uses it for every definition by structural recursion, so by its name alone it puts about 29,500 of our claims in doubt.

**For nearly all of them it makes no difference, and the judge now shows that.** At most levels both formulas give the same sort, for instance wherever a component is data. The judge collects, for each statement, the levels at which it uses such a type, through all definitions, and compares the two sorts there. No claim uses `PProd`, `PSigma` or `Quot` itself where they differ.

**727 claims are left**, over seven changes (`evidence/next-open.tsv`; their names are in `evidence/next-claims.txt`):

| Change in 4.38.0-rc2 | Claims that reach it | What would settle it |
| --- | --- | --- |
| Six matchers of library functions on lists, orderings and texts, `List.get?Internal.match_1` (561) and `List.toString.match_1` (403) above all | most | Each is compiled in another way. The first, which I read, is the same function by cases. I expect one short theorem each, as for `List.utf8Encode`, and haven't written them |
| `Quotient`, which follows `Quot` | 50 | The same comparison of levels, for a definition |

This says nothing against the 727. It is the list that a port to 4.38 has to work through.

**Why 51 declarations gain `propext` there.** The review suggested a proof of our own that constructors differ, at the place that they share. **That place is inside Lean.** On 4.38, each `match` or `cases` that refutes `n + 1 = 0` uses `Nat.succ_ne_zero`, which core now proves by `simp`. A theorem of one line shows it:

    theorem a (n : Nat) (h : n + 1 = 0) : False := nomatch h     -- 4.38.0-rc2: depends on propext

So nothing at one place in our sources would help. In core one line does: with `fun _ h => Nat.noConfusion h` as the proof of `Nat.succ_ne_zero`, the kernel accepts all 103,221 declarations, and all 51 keep their old budget (`succ.patch` is that trial). What stays over its budget is then, name by name, the 61 of 4.37.1.

## 6. Runs

| Stage of `run.sh` | Time | Result |
| --- | --- | --- |
| `small` | 1 min | 45 controls on each version, 11 pairs, 28 cases of the final comparison, 12 of the expected modules |
| `judge` | 13 min | as before, with the comparison above |
| `next` | 7 min | as before, with three more modules, and the open claims of section 5 |

`evidence/counts.txt` has what each run printed. The final comparison checks it, and its totals against the tables. **Trusted:** Lean's kernel, the loader of compiled files, the walk over the graph of uses, and that an unwritten constant is recognised by having no place in the source.

**Two limits.** All of this is about the revision in `scripts/conservativity/revision`, and a port repeats it on its own sources. And the comparison is of statements and what they mean. It doesn't say that a definition runs as fast, or that a tactic behaves the same.

## 7. Not done, and proposals

Part 4 of the brief is done as far as the cause of the 51. Open: `userName` and `isGateConst` (a reader of private names of our own), the generated `congr_eq_1` in the registration check, the 22 message controls that the port switches off, and the reason of `V10Tests.mutDigit`. They belong to a port, and nothing on 4.36.0 depends on them.

- **P1. When a stable 4.38 is out, settle the seven changes first**, after the 17 modules build again. It is little work, and then the question for a port is the same as on 4.37.1: only the two lines in core.
- **P2. If you ever write to Lean's maintainers, there is a second small line**: a direct proof of `Nat.succ_ne_zero`. It is independent of the first.
