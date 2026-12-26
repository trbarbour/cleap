# Lean assignments after #928

[Review](REVIEW-LEAN-AFTER-928.md) · [Handover](HANDOVER-LEAN.md) · [Earlier assignments](https://github.com/trbarbour/cleap/pull/928)

## Dispatch

**Fourteen independent starts** from [main at #920](https://github.com/trbarbour/cleap/tree/aa683e364f5bcb4fb99c9f21cb377e7c0590e88b). Prioritise M106, M107, M109, REP81, REP82 and REP85. M108, M110–112, REP83–84 and REP86–87 can proceed alongside them. Eight combinations wait for prior PRs. No assignment needs another new assignment. Preserve M97, M100, M104 and REP78, including local work, plus the owners of command patches and CI. Claude chooses concurrency and merges.

## Delivery

For each ID S use a separate owner, branch, worktree, writable store and build outputs. Own new `Cleap/Bridge/S*.lean`, `Cleap/Tests/S*.lean`, lowercase `scripts/s/`, `doc/reports/REPORT-S.md`, `doc/trace/S.md` and per-module registration and audit pins. Keep experimental patches as data in the task directory for disposable copies. No changes to shared generators, live CI, commands, defaults or other studies.

Follow [delivery](STREAMS.md#delivery-for-each-lean-assignment), [checks](CHECKS.md), Lean 4.36.0, L13 and D29. Pin dependencies with at most propext and Quot.sound for correctness, preserving stricter local limits. No choice, holes, native proof shortcuts or new exceptions. Supply an importing positive example, adverse controls, commands, precise observation and first unmet obligation. A checked counterexample or a well-isolated missing lemma is useful.

Freeze the baseline, scope, held-out inputs, budget and thresholds before measuring. Reserve exclusive timing slots. Report paired losses and gains, medians, tails, allocation, failures and replay. Distinguish compiled execution, command timing and proof checking. Keep every predeclared failure visible. The [new note](NOTE-TWO-SURPLUS-WORDS.md) gives mathematical suggestions and untrusted controls. Copy examples privately and use no pending code in an independent start.

## Independent arithmetic and command studies

### M106

**One large divisor before the linear scan.** On M46 and M56 compare trying the gcd of a row first, normalising the input first and the existing order, under identical charged limits. Use the family k ≤ d(t−a−b) ≤ d−1 for k = 0, 1, d and d+1, then a held-out set including primitive rows. Deduplicate attempted divisors. Replay on original rows. Exhibit a displaced useful divisor if prioritisation loses an answer.

### M107

**Refusal diagnostics under normal limits.** On the landed confirmation command construct a small accepted and a malformed derivation over the same large public numeral. Identify which phase loses the first wrong line. Compare a scoped depth adjustment, a bounded structural renderer and a fallback retaining the line index. Test k = 2001, unseen larger inputs, a disabled rule, borrowed evidence, rollback and retry. Prove or check identical acceptance. Keep scripted copies outside the command tree.

### M108

**Explain a contradiction with source positions.** Use M23 and M48. Compute a set of guard indices supporting the terminal contradiction. Prove replay after replacing all unnamed guards, with stable indexing and unchanged scope. Separate the value equation from ordinary guards. Check duplicate equal rows, a zero multiplier, an irrelevant false guard and a nonminimal support. Do not promise minimality, change messages or implement a stream cache.

### M109

**Mixed-coefficient provenance.** On M53 and M88 trace parents of a terminal impossible row through mixed links. Prove the selected premises suffice on the original system. Exercise a unit link, a link needing exact integer bound tightening, negative coefficients, a changed unused guard and deletion of a needed parent. Compare support size and cost against the complete M53 system on fixed orders. No M105 imports or incremental driver.

### M110

**A cost contract for the first over-limit pivot.** On M57 and M87 determine whether a good d-bit table can have an outgoing pivot that actually needs 2d+1 bits. Distinguish arbitrary well-shaped, good and reachable tables. Prove a sharper bound for one class or give an executable witness. Include a copied row, sign reversal and cancellation. Focus on the first overshoot, with no exact-gate implementation or M96 dependency.

### M111

**Separate kernel and compiled sharing.** Build a minimal standalone reproduction with a pure search returning a record and a consumer reading two projections. Compare one binding, two source calls and an explicit continuation. Hold definitional results fixed, vary reducibility and whether inputs are definitionally or only propositionally equal. Measure kernel reduction, Meta and compiled calls separately. Check an unused projection and a failing branch. Do not patch M82 or M84 or extrapolate from syntax.

### M112

**A cheaper standalone certificate check.** On M23 and M88 compare checking successive lines by lookup in the original prefix with a private indexed store. Prove exact equality of the first refusal, including references out of range. Test a shared diamond, an unused malformed line, a forward reference and a wrong end. Charge construction and kernel replay on short ordinary and long synthetic certificates. This is independent of pruning.

## Independent representation studies

### REP81

**Compatible pairs from two extras.** Using REP46 and REP53, define the two leftover words in each deletion multiset after cancelling one copy of each required word. Prove a count equation and two-deletion compatibility on any alphabet large enough, with no hypothesis that the extra words are distinct. Check a tight table plus two copies, different extras that coincide after deletion, and a family short of one demand. Supply an executable extraction. Stop at compatibility.

### REP82

**Gluing unordered pairs.** Prove the seven-letter lemma in the [note](NOTE-TWO-SURPLUS-WORDS.md) directly from abstract compatible pairs. State uniqueness up to swapping, give a constructive algorithm and check agreement at anchor deletions separately. Include equal entries, a distinguishing order feature with equal supports and a collision after one deletion. Avoid any table enumeration or reliance on REP81.

### REP83

**The six-letter obstruction.** Check the note's opposite-orientation example in Lean. Prove overlap and exclude even a single global candidate. Then ask whether such pairs can be the two extras of a six-letter covering table of size 328. Use exact multiplicities and the empty demand. A finite impossibility result should produce a checkable certificate or an explicit residual premise. Do not infer realisability from overlap alone.

### REP84

**Restrictions of a two-word surplus.** Assume a deletion multiset consisting of all requirements plus deletions of p and q. Restrict by keeping whole words on a subset. Prove the new surplus counts according to which supports survive. Check identical, disjoint, nested and overlapping supports, including empty. Derive which six-letter faces must be tight and when removing a present word preserves membership. Do not assume that p or q occurs or that one-extra impossibility is available.

### REP85

**Move draw labels without moving choices.** Build a private translation of REP35's closed bit fragment that numbers operands before the operator and false before true. Construct an explicit label bijection to the old order and prove transport of the world and occurrence shares. Test both branches drawing, a nested equality, an alias and an unused draw. Give a counterexample to literal trace equality if labels are observed. No REP76 dependency.

### REP86

**Known environment and two last fields.** On REP66 investigate the following for four fields. If a and b each show both values after all other fields are known, can one of the two orders asking that field last be omitted? Start with the uniform per-state premise, then test the weaker union over states. Include a field that shows one value in one state and both elsewhere. Keep actual tree observations and client branching on field values. No REP75 import or fixed hash equality.

### REP87

**Mutual settling for two fields.** Start from REP70 and the nine candidates 1, 2, 12, 21y, 1y, 1y2, 2y1, y12, yy. In a common environment where each field initially needs a choice and either settles the other, try to derive y and 2y. First cover two aliases of one coin, then distinct functions of a shared draw. Test hidden choices with constant returned values and private tosses around each read. Produce actual terms for any separation. No pending lemma is a premise.

## Conditional combinations

Require each named PR on main, including via batches. Check final declarations, CI and controls against the [review table](REVIEW-LEAN-AFTER-928.md#evidence-and-status). Record one fresh landed SHA per ID. No conditional task imports a new sibling.

### M113

**After M95 and M96 (#940, #963).** Compare a fresh sparse bound per round with per-operation checks and a hybrid. Separate stored-entry and all-intermediate contracts. Give a fast path only when the proof covers its actual allocations including products and the first rejected transition. Test expensive row sums, a new objective and a restart. Benchmark with identical semantics and report any weakened contract as a separate arm.

### M114

**After M99, M101 and M105 (#956, #949, #969).** Compare the cost of keeping a transported certificate, a compact certificate and parents alone in a changing M52 stream. Include fresh M53 plus final-row inspection as a baseline. Preserve original rejection before pruning. Exercise changing a named bound, weakening an unused row and dropping an ancestor. Report both coverage and time per edit.

### M115

**After M103 (#960).** Check whether the numeral proof path composes across a public tuple with some nonliteral coordinates. Isolate a typed partial proof that still tests every unproved component. Carry equality to the original request. Test a hidden unknown among literals, reducible aliases, both command scopes and an unused huge coordinate. Preserve the existing fallback. This study does not resolve the prelanding timing decision.

### REP88

**After REP62 (#884).** Count minimum six-field families of tidy orders as sets. Use REP61 to normalise pairs and recover the unique ordering. For k ≥ 2 remaining letters, check whether the number of labeled tight tables is k! times the normalized count. Handle zero and one separately. Prove or refute independence across prefixes before taking the product. Distinguish equal sets from lists in different orders and from families with repetitions. Test the four-field count and a nontrivial renaming.

### REP89

**After REP62, REP71, REP72 and REP74 (#884, #932, #950, #967).** Join the full 6,398 lower bound independently in one private module. Discharge Complete six 6 by explicitly translating the REP62 enumeration into the REP74 predicate on the actual six tables. Eliminate duplicates, the tight case, present extras, the empty surplus and absent nonempty extras. Combine the strict empty-prefix contribution with the other 4,439 orders and REP68 tidying. Include a control outside the stated client class. Test a missing table and a wrong permutation.

### REP90

**After REP79 (#964).** Use the 1,999 table as a verified baseline, then try a different symmetry for a fresh start. Precommit a CPU budget and stopping rule. Check a full candidate independently and use the local theorem only with the actual unchanged exterior. Include a lost unique demand, a doubled tail and a rejected boundary. Distinguish a shorter table from a local failure to find one.

### REP91

**After REP76 and REP77 (#933, #937).** Identify a shared generated fragment. Connect the source agreement proof to the typed world and its count at one explicit round. Prove the correspondence of worlds or expose the first incompatible name, fuel or reader assumption. Test a partial path, a wrong world and a changed final demand. No new command or extension of either production language.


### REP92

**After REP75 (#942).** Try to force an eighteenth probe with a third environment whose second revealing field stays indistinguishable on the first shared transcript. Start with the actual 41-component construction. Check whether an order exposing both fields together defeats this strategy. Supply either a kernel-checked stronger bound or a checked limitation on these witnesses with a concrete adaptive strategy. Distinguish a limit of this family from a universal upper bound. Leave the two-valued upper-bound study REP86 independent.
