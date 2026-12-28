# Lean assignments after #1201

[Review](REVIEW-LEAN-AFTER-1201.md) · [Handover](HANDOVER-LEAN.md)

## Dispatch

**Twenty independent starts** from [main through #1257](https://github.com/trbarbour/cleap/tree/c0e7d49f9158c8249a417565d5e62a1fa2ca18a7). Reserve LU6 for usability. Prioritise M152, M153, M155, REP126–128 and REP131. Check local ownership first. Claude schedules and integrates. All start from landed code. No implementation depends on a pending decision or another new branch.

## Delivery

For each ID S use a separate owner, branch, worktree, writable store and build outputs. Own new `Cleap/Bridge/S*.lean`, `Cleap/Tests/S*.lean`, lowercase `scripts/s/`, `doc/reports/REPORT-S.md`, `doc/trace/S.md` and per-module registration and audit pins. Keep experimental patches as data in the task directory for disposable copies. No changes to shared generators, live CI, commands, defaults or other studies.

Follow [delivery](STREAMS.md#delivery-for-each-lean-assignment), [checks](CHECKS.md), Lean 4.36.0, L13 and D29. Pin dependencies with at most propext and Quot.sound for correctness, preserving stricter local limits. No choice, holes, native proof shortcuts or new exceptions. Supply an importing positive example, adverse controls, commands, precise observation and first unmet obligation. A checked counterexample or a well-isolated missing lemma is useful.

Freeze the baseline, scope, held-out inputs, budget and thresholds before measuring. Reserve exclusive timing slots. Report paired losses and gains, medians, tails, allocation, failures and replay. Distinguish compiled execution, command timing and proof checking. Keep every predeclared failure visible. Record the exact base. Use no pending imports in an independent start. Budget memory for REP62 and REP72 separately on small machines. Stagger clean builds and reserve a quiet machine for comparisons.

Keep the raw per-request records or a lossless compact version with a reader. Classify unsupported inputs and exceptions explicitly. Name every median loss above 100 ms. For message changes search waiting branches as well as main. Before independent integration check the existing inventory, name collisions and memory requirements. Stagger expensive builds. Keep formed batches intact.

Use private variants on the pinned base. M152 alone combines the proposed command changes. It takes the landed experiments as inputs, without waiting for other teams. Keep measurement slots separate from large proof builds.

## First use and commands

### LU6 — A tutorial someone can try today

Make the LU5 tutorial patch runnable on this base. Take a reader from a clean checkout to a plan, an impossible day, the grouping warning, and Ada's seven and nine using M143's explicit total guard. Show the difference between open, excluded and no result. Extract and check every example and expected outcome. Include one independent exercise with answers separately. Record any genuine first-reader run separately from rehearsals. Deliver the tested patch and a self-contained sample in the task directory even if no new reader is available.

### M152 — Combined command rehearsal

Port the landed M143 requested sums, M144 double stops, M145 equal caps and M146 pre-record name read into disposable copies. Compare baseline, each alone and all together on a small fixed interaction matrix. Include digits:9/14/17/22, thick:9/119, Ada, mixed inputs, a choice and a value with supplied evidence. Run the combined version against the old 299, 78 weeks and 77 hard cases. Alternate five quiet runs on changes and expensive misses. Preserve every settled answer at normal limits, original-query checking, fallback scope and cancellation. Explain any changed stage, cause, cut or witness. Identify the minimal interacting subset for every loss. No timing waiver.

### M153 — Kernel stop or rejection

Trace NegShow.confirms and its callers including the finder fallback. In isolation preserve typed failure until rendering. Exercise real rejection, heartbeat, depth, cancellation and ordinary exception at both mandatory and optional stages. Inject a memory failure safely where possible and label synthetic controls. Prove the pure classification and test unchanged completed replies. Separate any change of optional-error policy. Check that interruption escapes and the environment stays clean.

### M154 — Any result of a nested sum

Specialise M143's flattening proof to any-result queries with let-bound sums. Prove correctness on original inputs including shadowing and repeated variables. Exercise witnesses, no result, a choice, an undefined input and a sum with a non-sum component. Measure the net gain over fallback, including total reading and unsuccessful search time.

### M155 — When a wider sum displaces a useful fact

Try to reproduce M145's five-slot loss with the actual 60 slots and the existing step and divisor limits. Preserve the small counterexample. Derive a checkable sufficient condition for preservation beyond rounds_wider, or give a minimal checked loss. Classify the 19 old answers outside the theorem. Separate loss of direct success from loss after fallback. Explain digits:17 at the first differing round.

### M156 — Name order in real files

Repeat M146 under the original quiet protocol with settlement unchanged. Compare isolated calls and repeated commands sharing a file, including reversed order, digits:9 near its boundary, malformed names and simultaneous reply failure. Track per-thread kernel consumption and the first failing operation. Require identical completed bytes and no lost ordinary answer. Distinguish a later limit check removed from any work actually saved.

### M157 — Amounts from real derivations

Feed actual LU4 finder derivations into M148 for both LU3 budget examples. Prove the bound with its assumptions and original input position, including the coefficient-three change. Test cancellation, rescaling, integer tightening and a failed extraction. Supply a witness for attainability where possible. Suppress any unsupported amount. Record how often the finder generates suitable evidence without hand editing.

### M158 — Value-specific multiplier support

Extend M149 to M15's two value rows. Preserve guard positions under repeats and permutations. Check zero, one and both active equation rows and test a wrong value and a feasible neighbour. Prove when dropping the equation is justified. Otherwise retain value-only scope. Include an adverse case under a split and document the supported fragment.

### M159 — Internal packing in a command

Use M150 packed-raw under a private confirmation command with unchanged evidence syntax. Compare bakery, exams, short evidence, dense and progressively filling rows. Measure reading, checking, total elapsed time and peak memory separately. Preserve first errors, scope, wrong width and axiom pins. Apply M150 thresholds and report dense losses. If proposing a selection rule, freeze it before the held-out run.

### M160 — Replay after edits

Take M151 shared as baseline. Isolate the 343 unreplayable moments. Test keeping a checked compact proof only once requested versus retaining enough provenance to rebuild it. Prove validity through supported edits or invalidate explicitly. Track answer, support and replay separately. Repeat R0–R7 and N1–N3 with the original wording, memory over the stream, and the strengthening-only never-asked case.

## Seven fields

Read [the enumeration](REVIEW-LEAN-AFTER-1201.md#independent-cross-check). The counts are targets to challenge. A solver may suggest certificates. Require constructive kernel replay and a coverage argument for any exclusion. Report certificate bytes, time and peak memory. Keep large jobs staggered and give each owner separate modules. Every conditional result must expose its premises.

### REP126 — Four-letter cases

From REP117, REP118, REP119 and REP121, prove the complete reduction for the three shapes with both lengths four. Check exchange, reflected reversal and rank transport. Aim for 1, 1 and 9 representatives. Prove exclusion of the two singleton representatives first using checked certificates or a structural argument. Test a real six-field positive control and a truncated certificate.

### REP127 — Five-letter completeness

For the single absent word of length five on six fields, prove that the 14 words of REP121 exhaust the possibilities. Use its positive tables and check mirror transport. Partition the remaining search deterministically, test coverage, and reject a certificate for another word. If too costly, deliver a proved partition and the largest completed subfamily.

### REP128 — Six-letter completeness

Independently verify all 21 proposed positive tables for length six in Lean. Seek the converse by covering all permutations modulo justified symmetry. Benchmark a small certificate shard before scaling. Include an invalid table, a missed orbit and an altered step. Do not import REP127.

### REP129 — Join the two filters

Under explicit completeness hypotheses for the six-field lists, prove that lifting through exclusive omissions and imposing REP119 covers every normal pair. Reproduce the seven conditional counts totalling 220. Give independent checks of exchange and mirror fixed points. Test omission of one allowed word and an incorrect run endpoint. This task owns the general conditional reduction, leaving unconditional four-letter exclusions to REP126.

### REP130 — Weights for surviving patterns

Start from REP120's 47 ordered patterns. Condition on a fixed surplus pair and use the exact contribution of those two words in the balance equation. Try the middle five patterns first. Produce independently replayable integer certificates or concrete fractional obstructions. Compare with the old bound using identical patterns. Count proven exclusions separately from solver predictions.

### REP131 — Cost of the largest family

Independently reconstruct the candidate list for lengths 6 and 4 with three common fields using the printed REP121 lists and REP119. Take the pairs as explicit inputs. Prove at least one individual seven-field exclusion or exhibit a checked table. Pilot an independently checkable conflict trace on easy and hard members. Estimate the cost for 126, retain refusal controls, and make no completeness claim about the input list.

## Other proof lines

### REP132 — Five runs

Use REP113's search against REP122's five before attempting stronger weights. Seek a pair agreeing on nine tests but separated by the tenth. Replay any witness in Lean. Otherwise give exact finite bounds and attack the 64 remaining environments with a proved sufficient condition. Keep a failed weight search distinct from a counterexample.

### REP133 — Failure paths from text

Build a private structural checker for one REP107 fragment producing REP123 failing paths with proofs. Demonstrate hopeless at two fuels and a large world without enumerating assignments. Test a cut, a live branch and an indirect equality clash. Require disjointness where the mass theorem needs it.

### REP134 — Nested matches

Extend a private REP124 reader to a match on a let whose definition contains a match. Preserve binder scope and generated labels. Produce checked late agreement and compare typed counts for both external bits. Include shadowing, a branch-local draw, collision and unsupported syntax. Keep source% and agreement% unchanged.

### REP135 — One shared call argument

Prove REP125's substitution lemma for a one-input body applied to a caller tree using a shared let. Use an argument twice, ignore it, and place it beside a fresh callee draw. Separate repeated use from two independent calls by exact counts. Reject label collisions. If the lemma holds, demonstrate one private generated caller without changing the generator.
