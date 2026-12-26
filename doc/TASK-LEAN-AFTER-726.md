# Lean assignments after #726

[Review and evidence](REVIEW-LEAN-AFTER-726.md) · [Dispatch](STREAMS.md#lean-after-726) · [Handover](HANDOVER-LEAN.md)

## Dispatch

**Twelve independent starts.** After reading the briefs use [landed #746](https://github.com/trbarbour/cleap/tree/cf83846ae29528ce7e2e739ab03a8aba67974fe8) at `cf83846ae29528ce7e2e739ab03a8aba67974fe8` for M65–71 and REP46–50. Prioritise M65, M66, M69, REP46, REP48 and REP49. No pending import, expected result, benchmark baseline or sibling helper. The candidate in this review is an input to test. Claude chooses concurrency according to machine and review capacity.

Check ownership. Preserve outstanding work including M50, M56, M58 and M62. The [earlier conditional briefs](TASK-LEAN-AFTER-692.md#conditional-starts) for M63, REP44 and REP45 now have their landed inputs. Start them if unclaimed. M64 still needs M52 at this checkpoint. Keep REP45's restricted five-field lower-bound work with its owner. REP46 owns the wider sufficient criterion and REP47 the four-field necessity question. Share results through reports only this round.

**Four conditional starts.** M72–73 and REP51–52 wait only for their named prior studies. Confirm exact landed membership, recheck the final declarations and controls, then record one fixed main containing those inputs. Reconsider a brief if a premise changed. No new study requires another new study.

## Delivery

- One owner, branch, worktree, build output and writable store per ID. For S use fresh `Cleap/Bridge/S*.lean`, `Cleap/Tests/S*.lean`, optional lower-case `scripts/s/`, `doc/reports/REPORT-S.md` and `doc/trace/S.md`. Keep scratch changes to old code as data in the task directory. Do not change production, public syntax, defaults, shared scripts, live CI or policy.
- Follow [Lean delivery](STREAMS.md#delivery-for-each-lean-assignment) and [CHECKS](CHECKS.md). Keep Lean 4.36.0, L13 and D29. Pin headline profiles at most to `propext` and `Quot.sound`, preserving stricter limits. No choice dependency, holes, new axioms, unsafe library code, native proof shortcuts or audit exceptions. Keep per-module entries, registration and pins with the study. I43 generates lists during the build.
- State the observation, assumptions, trusted inputs, strongest checked result and first failure. Give a positive example and an adversarial control. A reduced obstruction is useful. Keep experimental estimates separate from proofs. Record commands, configurations, raw evidence and checks left to CI. Freeze inputs and limits before measurement. Use matched budgets, paired coverage, tails and failure counts. Reserve quiet timing slots across streams. Bound stress tests and avoid known crashes.
- Keep local proof work moving as CI drains. Release according to capacity. One integrator refreshes the selected landing under rule 5. Leave Agda, integration and existing study repairs with their owners.

## Immediate search and checking studies

### M65 — one equation without executable evaluation

Use the landed M19 confirmation and display code with M33 client inputs. Build a private Meta-only reader that reifies a complete record and confirms it by one equality to the original reply. Use ordinary kernel limits. No interpreter, new trust boundary or imports from M47. Separate semantic validity of a field from exact reproduction of the display.

Time the actual whole route against today's command on the same requests. Check exact messages, named witness, rule, explanation, alternatives and cuts. Mutate each field, especially a different true explanation. Record unreadable cases and paired regressions above 100 ms. Test rollback and retry if emitting declarations. Return a minimal change proposal only.

### M66 — bound arithmetic before constructing a fact

From landed M30 and M46, bound coefficient and constant growth in the weighted sum before division. Derive a computable bit estimate from operand lengths, summand count and signs without forming the large products. Include intermediate partial sums. Prove admitted computations agree with the original and a refusal proves no mathematical conclusion.

Exercise zero, cancellation, a large numerator divided to a small result, exact cutoff and a single huge multiplier. Compare estimated and observed maximum widths. Separate checks on fact construction from pivot work and divisor count. No M57 code or changes to M63.

### M67 — evidence for a bounded miss

Use M19 and M39 to identify the smallest data certifying that a particular finite list of eligible rules failed on one request. Start with two nontrivial rule families. Prove both the exact miss and the extent to which the evidence determines the reason shown. State any remaining replay explicitly.

Reject skipped eligible rules, duplicated failures, substituted requests and an early cutoff presented as complete. Compare proof size and kernel cost to replay. Do not turn a search miss into an exclusion or assume a supplied proof changes table behaviour.

### M68 — when can a failed elimination order be reused?

Using M35 and M43 only, prove or refute monotonicity of exhaustive failure under adding rows for fixed columns, order universe and row limit. Trace the projection sublist relationship and separate coefficient refusal from row exhaustion. Account for duplicates and row permutations.

Produce a small test where changing the limit invalidates reuse. Check the same implication separately after M42 thinning. Exhibit a counterexample if stronger rows remove an obstruction. No cache implementation or import of M59. Report precise safe key and policy restrictions.

### M69 — choose an elimination by its remaining conditions

Use landed M53 to score first links by residual condition count, maximum coefficient bits and retained dimension. Focus on systems where no complete row-only order exists. Compare the ranking with exhaustive orders on small inputs and the M44 hard set. Preserve residual conditions, column identities and witness recovery.

Assess whether a score predicts the cost of answering a downstream visible-value query using landed M45 where applicable. Count unsupported residuals explicitly. Include a small row set with a large modulus. This task owns the residual query cost, leaving complete-chain order optimisation with M64.

### M70 — a contradiction before projection

Use M23, M25 and M44 on original rows. Try a bounded search for a nonnegative combination proving contradiction before choosing a hidden unknown. Return a checked proof of emptiness on the original term. Record the exact logical difference between that result and a completed chain.

Replay satisfiable neighbours, altered signs, a constant false row, a case requiring rounding and examples where projection stalls. Measure net saving including every failed preliminary search. Compare against the original finder with the same total allowance. No row-deletion machinery.

### M71 — preserve a witness across representations

For M53, construct a client that takes one visible assignment and consumes a reconstructed full witness. Prove independence of the chosen successful chain for predicates that factor through visible coordinates. Give a separating example for a predicate that reads hidden coordinates. Distinguish least values at individual links from a globally ordered tuple.

Test two successful orders, a stopped chain with fewer eliminated columns and a wrong coordinate permutation. Specify the weakest observation under which replacing one representation is sound. Do not impose a new canonical enumeration order.

## Immediate representation studies

### REP46 — check the 226-test construction from first principles

Use [the candidate and algorithm](REVIEW-LEAN-AFTER-726.md#a-candidate-that-can-be-checked-independently) as untrusted data. From landed REP29, REP32 and REP38 define the deletion and membership checks privately. Prove sufficiency using the known-field argument, or isolate the exact missing lemma. No import of REP43. Check the candidate for three, four and five fields. Recompute all cardinalities and test deleting one required tail, duplicating a word and mishandling the singleton.

Prove the counting lower bound **for this sufficient criterion** by fixing a prefix and projecting tails away from one remaining field. Include empty tails and the singleton membership case. Separate the Boolean certificate, the theorem about clients and the restricted minimality claim. If exhaustive kernel reduction is costly, use structural certificates. Compare kernel cost and axiom profiles. Do not claim unrestricted minimality.

### REP47 — does each four-field deletion requirement have a witness?

Use REP38's landed witness model and source correspondence. Enumerate all canonical prefixes with every distinct-letter tail, including complete ones. For a fixed omitted field and nonempty target tail seek a common environment and source pair differing exactly on the associated deletion group. Start with one representative of each size and transport only by proved symmetries.

Recover a known REP38 control and check the enlarged universe independently. Report which groups force a test, any smaller deciding family and proved bounds. Absence of a witness is inconclusive. Keep adaptive clients and the five-field restricted problem outside this task.

### REP48 — normalise equality constraints into finite patterns

From REP37 construct a finite source-level normaliser for equalities between active bit positions and literal tests. Return contradiction or an explicit pattern with one name per free class. Prove satisfaction in both directions and uniqueness of the free assignment on used names.

Exercise transitive aliases, an unused position, a forbidden child below a nullary tag, an inconsistent cycle of tests and a shared class fixed by a literal. Compare counts with explicit enumeration. State the scoping and inhabitation assumptions. No REP41 runtime bridge or pending code.

### REP49 — different environments under repeated use

Start from REP18 and REP21 on landed C6. Permit different closed environments of the same type on the two sides. Ask whether agreement for every shared-result client still implies agreement for clients using a piece twice. Begin with one bit and two uses. Either construct a separating pair or prove the strongest generalisation supported by the state relation.

Keep both environments visible to clients. Test a constant field, a shared coin and independent coins. A difference between use modes on one program does not separate equivalences. Check the converse by a client sharing the first execution. Do not assume REP42.

### REP50 — certified count intervals when the node budget runs out

Use REP31, REP35 and REP36 for settled bit results. At one fixed positive fuel derive lower and upper bounds on each source count from a budget-limited traversal. Credit only completed occurrences and use the mass of unexplored disjoint regions to bound the rest. Identify what the public reply forgets. If necessary provide a private traversal with a proved projection to the existing reply.

Check zero budget, a cut between two children, aliasing, a refused guard and a fully explored tree. Establish tightening as the budget increases or isolate the first obstruction. Require exact counts when the sufficient bound is met. Do not sum repeated rounds or duplicate REP39's completed-run treatment of unread results.

## Conditional starts

### M72 — can the reader fail safely?

**Wait for M47.** In an isolated scripts-only experiment compare an external disposable evaluator with the existing reader. Specify input size limits, resource enforcement, timeout, no-code fallback and checked decoding. Exercise malformed, stale and truncated replies and a simulated worker failure. Never provoke a stack overflow in the editor. Confirm only against original declarations with normal kernel limits. Measure startup and total latency. Show that failure leaves the parent usable, or document the blocker. No library exception or integration change.

### M73 — choose a partial residue branch without an oracle

**Wait for M60 and M61.** Use a checked non-liftable point as a hint only. Compare column ranking and child ordering separately under one cap, charging unsuccessful trials. Retain canonical coverage for exclusion and check positive points on original terms. Freeze a fresh cohort and compare with original finder, fixed order and exhaustive best-column figures. Include a misleading hint, a missing child and the earlier missed point. Separate tree acceptance from solver soundness.

### REP51 — finite runtime worlds and nested patterns

**Wait for REP41.** Link REP37 paths to REP41 patterns on the existing fragment first. Then allow one nested optional child. Show agreement of the runtime share and the pattern count under explicit well-scoping and inhabitation assumptions. Test a shared name, an inactive child, a contradictory guard and an empty type. Keep assignment and draw-history counts distinct. No dependency on REP48.

### REP52 — do two rerun tests suffice?

**Wait for REP42.** For one bit and a common closed environment, settle the conjecture about rerun together with the order asking for the result then the field. Try the finite weighted method from REP32 and keep the conditioning on decisions explicit. Recover the existing incomparability witnesses first. Test unequal branch depths and private versus shared choices. Give a checked separating pair or a proof of the implication. Treat the triple-run question separately if time permits.
