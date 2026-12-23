# Report: step I17C (Lean 4.38, and a demonstration that works without CLeaP)

23 December 2026 · Claude for Timothy Barbour · Brief `doc/TASK-I17C.md` · Trace `doc/trace/I17C.md` · Demonstration `scripts/constructive-replay/` · Unsent drafts `doc/DRAFT-I17C-UPSTREAM.md`

The production pin, the audit, the exception list and the CI requirements are unchanged. Nobody outside the project has been contacted.

## 1. The verdicts

| Question | Verdict |
| --- | --- |
| **I17B baseline.** Does it still replicate? | **Its example does.** `run.sh example` at main 3d1eaff2 passed again: 8 roots, 2,531 constants, none refused. The full run was not repeated. An independent review is under way in another thread, and the four findings of REPORT-I17B §5 are still open |
| **Cross-version replay.** Can a proof as Lean 4.38.0-rc2 elaborates it be checked over constructive recursion in the kernel of 4.37.1? | **Yes, for every example that should pass.** It takes two more translations than the brief foresaw, since 4.38 also changed quotients and pairs. One of the four outside programs that check the results objects to the replays that use a pair, `omega`'s among them (section 3) |
| **Same kernel.** Can Lean 4.38 itself justify the recursion within the budget? | **On `Nat`, yes. In general, open.** One changed definition in core, `Nat.strongRecOn`, frees the arithmetic examples of choice in 4.38's own kernel. I found no realisation of the general `WellFounded.fix`, and there is a reason to expect none (section 4) |
| **CLeaP sample.** | **8 of 8 declarations, by both routes**, among them hand-written theorems and generated proofs. CLeaP's libraries `KicsLean` and `Cleap` build on 4.38.0-rc2 with the port that I17B made for 4.37.1. This isn't coverage of the project |
| **Ready for external review?** | **Technically, yes:** 31 cases, all as expected, from a clean directory with fresh downloads. The drafts need Tim's review, and two public threads should be read first (section 7) |

**The finding that matters most.** Of the 16,640 declarations of ours that gain the axiom on 4.37.1, **16,581 (99.6 %) reach it only through `Nat.strongRecOn`**. Core already has a recursion on `Nat` that uses no axiom. So nearly the whole effect on CLeaP could go away by one small change in Lean, with no replay, no trusted translation and no exception to L13, and in the restricted kernel too. This count follows the graph of dependencies. The replacement was checked by a kernel only for the examples (section 4).

## 2. What changed in Lean

Toolchains: 4.36.0 (611c117b), 4.37.1 (6be762c4), 4.38.0-rc2 (f0762daa), from the release archives, whose SHA-256 are in `scripts/constructive-replay/pins.json`. On 23 December no stable 4.38 could be downloaded, so nothing here is about it. `scripts/replay-evidence/probes.lean` and its outputs hold what follows.

| | 4.36.0 | 4.37.1 | 4.38.0-rc2 |
| --- | --- | --- | --- |
| `WellFounded.fix`, `fixF` | no axiom | `Classical.choice` | `Classical.choice` |
| `fix_eq`, `fixF_eq` | no axiom | choice, `Quot.sound` | choice, `Quot.sound` |
| A small theorem by `omega` | `propext`, `Quot.sound` | also choice | also choice |
| `Acc.rec` | into any universe | into any universe | **into `Prop` only** |
| `Quot r`, for `α : Sort u` | `Sort u` | `Sort u` | **`Sort (max 1 u)`** |
| `PSigma`, `PProd` | `Sort (max 1 u v)` | the same | **`Sort (max u v)`**, with a recursor into any universe |

**The restriction is general.** In 4.38 no recursive proposition eliminates into data, `Acc` or our own copy of it, by any name. Propositions without recursion (`Eq`, `And`, a wrapper of an equation) still do. `ToData.lean` is the smallest term that is refused, "Type mismatch" at the motive, and `ToProp.lean` is its control. The reason that Lean's source gives is that the kernel then never has to reduce a proof.

**Where the old construction stops.** `fixF` by `Acc.rec` fails at its motive, so `fixGraph_fixF` and `fixF_eq` for it can't be stated. Uniqueness is unharmed: core proves it by induction into `Prop`, using `Quot.sound`. Only the existence of a value is lost. That this one construction fails doesn't show that every construction does.

**The path to choice**, as measured in the two arithmetic theorems: `Nat.div_le_self` or `Nat.gcd.induction`, then `Nat.strongRecOn`, `WellFounded.fix`, `fixF`, `Classical.choice`. `Acc.rec'`, the replacement that 4.38 offers, is built on `fixF`, and nothing in the examples reaches it.

## 3. Replay on 4.37.1

**Is 4.37.1 a legitimate target?** Yes: its `Acc.rec` still eliminates into data, and the realisation compiled there reports no axiom. The same tools with 4.37.1 as the source too were the first control.

**Method.** Lean's own `leanexport` writes the theorem with all its dependencies as text. `Translate.lean` interprets the declarations and sends each to the target kernel, from an empty environment. `judge.py`, which shares no code with it, compares the result with the original, constant by constant, and walks the axioms through types and bodies. Then five programs check the file. No `.olean` file crosses the versions.

**The interpretation** has four points, given in the README: the three bodies of the recursion; the recursors of recursive propositions, used at universe 0; quotients, defined over the older ones by boxing; and the recursor of pairs, defined by projections. Everything else is the same expression, universe names included. A theorem whose meaning reaches none of these keeps its meaning exactly.

**Results.** `expected.tsv` has every row with its axioms.

| | On 4.38.0-rc2 | Replayed |
| --- | --- | --- |
| `half_le` | choice, `propext` | `propext`; accepted by all five |
| `succ_le`, by `omega` | choice, `propext`, `Quot.sound` | `propext`, `Quot.sound`; accepted by four, `nanoda` objects |
| `countdown_succ`, which states the equation of a dependent recursion | choice, `Quot.sound` | none; read over the new `fixF` |
| `exists_length`, which uses the same recursion only in its proof | choice | none; statement unchanged |

**The objection.** `nanoda` 0.4.31 refuses to project from a structure that may live in `Sort 0`, and the translated recursor of pairs does that. A small structure without any replay shows the same (`MaybeProp.lean`), so it is about that rule and not about recursion. The kernels of 4.36.0 and 4.37.1, `con-leche` and `con-ron` accept it. I report it as an objection and don't count it away. `half_le`, also arithmetic, has none.

**Refused, each for its own reason:** a second use of choice in a retained term, with the path to it; a proof that unfolds the stock `fixF`; another conclusion, which all five checkers accept and only the judge catches; a proof turned into an axiom; a missing dependency; the theorem itself left out; the theorem under the one-component name `«Fixture.half_le»`, which the checkers also accept; another source revision; the stock proof offered as its own replay.

## 4. The restricted kernel by itself

**Recursion on `Nat` is justified there.** `WellFounded.Nat.fix` recurses on a counter and uses no axiom, and its equation needs only `Quot.sound`. In the arithmetic theorems `Nat.strongRecOn` is the one declaration that goes through the general operator. With

    Nat.strongRecOn n ind := WellFounded.Nat.fix (fun n => n) ind n

as its body, same type, nothing else changed, Lean 4.38.0-rc2 accepts `half_le` and `succ_le`, and they use `propext`, or `propext` and `Quot.sound`. Its checkers `con-leche` and `con-ron` agree, without the objection above.

| Declarations that need choice only through the recursion | All | Through `Nat.strongRecOn` alone |
| --- | --- | --- |
| Everything that the audit covers, on 4.37.1 | 16,640 | 16,581 |
| The libraries `KicsLean` and `Cleap`, on 4.38.0-rc2 | 1,356 | 1,327 |

The 59 that remain on 4.37.1 are mostly readers of JSON in our tools, and tests. Three declarations are in `KicsLean.Legal` and three in `Cleap.Bridge.Graph`, from two theorems there that recurse on another measure and could be rewritten. The lists are in `scripts/replay-evidence/`.

**The general operator is open.** `SameKernel.search`, checked in 4.38 without axioms, shows what any realisation would give: for every `p : Nat → Bool`, from the bare truth of `∃ n, p n`, a program that finds such an `n`. The truth is erased and gives no bound. The restricted theory has recursion on data only, and I would expect that its programs can't all be unbounded searches: by Kleene's normal form that would give it every total computable function. This is an argument for a conjecture. I have no proof, and a model that separates the two would need care with universes and quotients. The verdict stays "open".

**What this means for replay.** A replay on 4.37.1 is evidence relative to the older rule, which Lean has now dropped. The route through `Nat` needs no older foundation.

## 5. CLeaP on 4.38

A copy of main with I17B's port, unchanged, on 4.38.0-rc2: `KicsLean` built in 39 s, `Cleap` in 55 s. `CleapTests` stopped at `Audit.Types`, which builds inductive types by hand and lacks the five new fields. I didn't go further, since the brief asks for a sample.

`scripts/replay_sample.py` tried I17B's eight example declarations, each by both routes. Six are proofs that need choice on 4.38, including the generated `add.L.typed`, `add.G.typed` and `add.L.legal`. Two are generated programs without any axiom on the stock build, where a replay changes nothing. **16 of 16 attempts were certified** within the budgets of 4.36.0, with `nanoda`'s objection to the six proofs on the first route. An attempt took 1 to 12 s, and no program more than 1.9 GiB. `sample.tsv` has each.

## 6. Commands

| What | Command | Log |
| --- | --- | --- |
| The demonstration | `cd scripts/constructive-replay && ./setup.sh && ./verify.py` | `expected.tsv` |
| The probes | `lean scripts/replay-evidence/probes.lean`, on each version | `probes-*.txt` |
| I17B's example | `scripts/conservativity/run.sh example` | section 1 |
| The CLeaP sample | `scripts/replay_sample.py TREE scripts/conservativity/example/scope.tsv TOOLCHAINS OUT` | `sample.tsv` |
| Which declaration brings choice | `lake env lean --run scripts/choice_sources.lean OUT SCOPE MODULE ...` | `choice-*.tsv` |

`TREE` is made by `scripts/conservativity/candidate.py make`, with the toolchain file then set to 4.38.0-rc2, and `lake build Cleap`. The demonstration was copied to an empty directory outside the repository, with an empty environment and fresh downloads: setup 1 min 42 s, verification 1 min 6 s, all 29 cases as expected (Python 3.13). Two more controls came from the reviews, a theorem under a look-alike name and a theorem left out; all 31 pass in the working copy.

## 7. What is conjecture, and what is Tim's to decide

**What the independent review of I17B asks of this step** ([PR 375](https://github.com/trbarbour/cleap/pull/375)). It reran the whole reconstruction with the same result, confirmed that 4.38.0-rc2 refuses the reference, and found that I17B's judge believes the lists it is given. The judge here is another program and has no such list: it takes the theorem's name from the caller, reads the stock axioms and the statement from the stock export itself, and fails if the theorem is absent or altered. Each of these has a control. It doesn't compare 4.38's definitions with 4.36.0's, so "statement unchanged" means unchanged between 4.38 and its replay.

Not shown: that a statement means the same on 4.38 as on 4.36.0, since a definition in it may have changed; that no realisation of the general operator exists in 4.38; that all of CLeaP replays from 4.38; anything about later versions, stable 4.38 included.

**P1 (recommended).** If Tim wants to write to the maintainers, lead with `Nat.strongRecOn`: a small change with a measured effect that fits their restriction. The replay is the second topic, and needs no core change.

**P2.** Keep 4.36.0. If Lean takes that change, the next version that has it would need almost no replay, and L13 no amendment. That also bears on REPORT-I17B P1 to P4, and is a reason not to adopt 4.37.1 through replay now.

**P3.** Should we do the same on our side meanwhile: compile the candidate against a core with that one body replaced, and have the kernel check all 16,581? I17B's tools would do it with little change. It would turn the count into a certificate.

**Before anything is sent,** read two public threads that a web search showed and I haven't opened: Lean's own plan, "Meta issue: Lean Kernel Logic renovation" (lean4 issue 14977), and a project that seems to replay proofs from 4.37 constructively ("Certify independently on Lean 4.37 with constructive kernel replay", borjamoskv/axiom-0, PR 17). Either may answer a question or deserve credit.
