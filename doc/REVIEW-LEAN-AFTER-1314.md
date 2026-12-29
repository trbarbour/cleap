# Independent Lean review after #1314

28 December 2026 · [Main at #1375](https://github.com/trbarbour/cleap/tree/5a3df3da925f27308e7ec899c02aec2e32423e3e) · [Assignments](TASK-LEAN-AFTER-1314.md) · [Handover](HANDOVER-LEAN.md)

All 21 assignments have reports. The main commit includes #1376 and #1377, which landed before #1375. I reviewed the reports and selected code, checked the new order family independently and ran the finite calculations below. I did not rerun Lean or the timing suites. The public decisions in #1372–1377 are already on main. This review grants no new timing exception or public change.

## What a user can try

[LU7](reports/REPORT-LU7.md) · [M167](reports/REPORT-M167.md) · [M167A](reports/REPORT-M167A.md) · [M168](reports/REPORT-M168.md)

Start with the [first session](GETTING-STARTED.md), then the [second desk exercise](../scripts/lu7/TRY.md) and its [answers](../scripts/lu7/ANSWERS.md). The [tutorial](TUTORIAL.md#ask-how-much-is-missing) now includes the opt-in question from #1373. For the budget example in M167A, `#logic_neg_find (changing := budget) short7.plan` proves that 59 works and that every smaller increase from 52 fails. It says nothing about 60. Keep the advice opt-in and distinguish an exact repair, a necessary bound, no possible change and an undecided direction.

M167's 8,002 directional trials yielded 965 nearest plans and 7,037 impossibilities. A plan at the bound matters. In 177 of the previous 238 lower-bound cases no change of that input helped. M167A §4 lists 410 exact, 236 impossible and 86 unchanged. Its headline 646 covers the first two categories. Keep the 86 successes separate. Test the interaction with named sums before extending advice. Currently the command correctly declines when the open-input reader lacks the whole query.

LU7's [shell](../scripts/lu7/shell.nix) pins x86_64 Linux and changes the interpreter of Lean and Lake. The isolated Ubuntu/Nix rehearsal covered the first version. Native NixOS and a first reader of the revised exercise remain unverified. Test the pinned build in a disposable NixOS guest before treating it as a tested NixOS installation route.

## Command choices

[M161](reports/REPORT-M161.md) · [M162](reports/REPORT-M162.md) · [M163](reports/REPORT-M163.md) · [M163A](reports/REPORT-M163A.md) · [M164](reports/REPORT-M164.md) · [M165](reports/REPORT-M165.md) · [M166](reports/REPORT-M166.md) · [M166A](reports/REPORT-M166A.md)

- **Keep final-only widening.** Tim chose 1,024/128/1,024 for table, rounds and final sum in #1372. The [M161 records](../scripts/m161/recorded.txt) reconcile the nine changed routes in M163A with only two newly settled requests. Direct answers increased from 756 to 765 and table answers fell from 108 to 101, giving 864 to 866 of 941. The M145 uniform-cap exception was unused. M162 guarantees that a whole corner reached without eviction satisfies the guards. It does not guarantee room for the division that would reach one.
- **Use the coefficient reader next for values.** #1376 added 32 positive and 25 negative answers on 93 any-result requests. Total time fell from 31.4 to 20.5 seconds. Nine misses still cost 158–270 ms extra. Keep them in the comparison. M164's substitution reader answers 98 new value questions but exceeds its 5% limit at 7%. Ada's two large questions cost 317 and 103 ms more. Reject that replacement. Compare M163 coefficients with the current reader and a fallback-only version. Prioritise the case where a displayed result cannot be confirmed by asking for that same value. Check names independently of numeric proofs.
- **Stay with #1374's direct sparse rows.** M165's selector missed the first exams-9 target and can cost a heartbeat at the boundary. The adopted M166A needs no uncounted selector. Its five long ordinary-limit cases took 0.74–0.78 of the old times. Keep the eight small heartbeat increases of up to 3.7%, the opaque-error text change and the two initial stopped-check timing misses visible. Verdict equivalence cannot guarantee completion at every user limit. Measure compact elaboration privately before changing evidence syntax.
- **Keep M168 private.** A split proving opposite half-lines excludes their intersection. For twice a natural number, excluding one leaves zero and two available. Generalise to deeper trees only with a producer or adapter for real evidence. Preserve exact integer bound tightening and the distinction between excluding a value and excluding every result.

## Search after edits

[M169](reports/REPORT-M169.md)

Accept P1 and P2 for experiments. Use `kept` when every retained contradiction must replay, and M160's one-shot evidence wherever the private M53 run needs a derivation. The spare fallback reaches 1.27 times the baseline on one set against a 1.02 target. Do not make it routine.

Prioritise P3 with P4's qualification. Of 50,449 infeasible edit moments, a fresh run missed 23,150. Of these, 21,577 stopped at a remainder condition and 21,008 of those were classified infeasible even over fractions. That last count is an estimated opportunity of 90.7% of misses. It is not a measured gain. Continue past a remainder only in a separate **refutation** path. Dropping it weakens the problem, so a contradiction transfers back. A feasible point need not transfer. Preserve the exact relation for all other uses. Compare with both M30 and the current bounded finder, including the cost on satisfiable inputs. Eliminating the first unknown alone recovered only about 7% at up to 22% extra time.

## Seven fields

[REP136](reports/REPORT-REP136.md) · [REP137](reports/REPORT-REP137.md) · [REP138](reports/REPORT-REP138.md) · [REP139](reports/REPORT-REP139.md) · [REP140](reports/REPORT-REP140.md) · [REP138B](reports/REPORT-REP138B.md) · [REP141](reports/REPORT-REP141.md) · [REP142](reports/REPORT-REP142.md)

**The fixed-order interval is 6,399–6,427.** I decoded [REP142Best](../Cleap/Tests/REP142Best.lean) independently, split its digit blocks at zero, restored the empty tail and counted every pair of deleted field and remaining word. There are 1,988 distinct valid tails, 13,699 demands, 13,499 served once and face sizes 327, 327, 326, 326, 326, 331, 331. The seven times 1,957 possible demands are all present. With the earlier 4,439 orders this gives 6,427. Try multiple tight starts before spending another budget on local moves within this family.

REP136 verifies the counterexample to unrestricted gluing. REP137–140 and REP138B establish gluing for actual covers. The next lower bound needs to exclude REP140's two kinds, including the empty surplus case. REP141's solver observations about six-field faces remain leads for certificates.

### A shorter route to eliminating three length patterns

This is a proposed proof. In the all-absent case, let c count fields common to all three lists. Total length is at most 14 + c. REP141 gives c ≤ 4. If the length is 18 there must be four common fields, with every other field appearing exactly twice.

Apply REP94 to the four tight faces. In its early template the common fields are 1,2,3,4. In [REP112Four.no_table](../Cleap/Tests/REP112Four.lean) the bound on surplus length is used to bound **the number surviving restriction** to `noFive`. Replace just that premise by `(keep ys rs).length ≤ 2`. The existing pruning proof then excludes any surplus with at most two survivors. Consequently all three lists must omit 5. The reflected template similarly omits 1. This contradicts total 18. In fact with four common fields the total is at most 16, since only two other fields remain and neither can occur three times.

This would remove (7,7,4), (7,6,5) and (6,6,6) from the 23 all-absent sizes. It does not exclude 1,960 tails. The proof only needs the existing strict inequality in REP112, independent of the enumeration below.

### A finite cross-check for four common fields

I decoded the 1,957 signed weights from [REP112Data](../Cleap/Tests/REP112Data.lean) in alphabetical word order on 012346. Charge a word the negative of the sum of the six demand weights it serves. The 984 words containing 1234 as a set have charges 0 to 2,020. With REP112's reported gap of 4,242 the three charges must total at least 4,242, so each is at least 202. Here is my enumeration recipe for the early template. The late case follows by reflection.

1. Keep the 321 words meeting that individual bound. Enumerate unordered triples **with replacement** meeting the total bound. I get 268,729.
2. For each of 0 and 6, retain the words omitting it. Reject an empty restriction (a fifth common field). For a singleton, delete that rank from the alphabet and compare the surviving word in induced order with the 38 possibilities in REP121 §3, complete by REP127–128. Use REP118's common pair order when justifying this test.
3. I get 13,269 candidate triples. Counts by ascending lengths are 444 → 7, 445 → 94, 446 → 435, 455 → 455, 456 → 3,799, 466 → 8,401 and 555 → 78. These are necessary tests. No candidate is asserted realisable. Check the exact gap and rank transport before using these numbers in a proof.

## Remaining directions

[REP143](reports/REPORT-REP143.md) · [REP144](reports/REPORT-REP144.md) · [REP145](reports/REPORT-REP145.md) · [REP146](reports/REPORT-REP146.md)

Keep nine tests under Most and ten elsewhere. REP143 proves 6,771 of 7,014 environments. For 85 of the remaining 243 try positive integer numerators and denominators with cleared products, keeping the existing axiom budget. For the other 158 investigate positional information, since equal weights cannot distinguish the two trees in `trees`. A bounded solver run cannot settle arbitrary pieces.

REP144 covers nested finite types at the text level. Connect one generated pair query to it before expanding the fragment. #1375 already strips editor annotations at the reader boundary. REP146 covers arbitrary finite argument lists and the two-fuel lemma. Focus on agreement for calls and a single recursive definition indexed by fuel. Keep the generator unchanged.

[Merge log §3.27](integration/merge-log.md) records 38 changes in ten shared groups and a 47-minute median wait. Follow #1371's active-time rule for the stop conditions. Keep wall time visible for users and reserve exclusive timing slots.
