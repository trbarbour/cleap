# Lean after #726 — what a client can observe

[Inspected main at #746](https://github.com/trbarbour/cleap/tree/cf83846ae29528ce7e2e739ab03a8aba67974fe8) · [Previous review](REVIEW-LEAN-AFTER-692.md) · [Next briefs](TASK-LEAN-AFTER-726.md) · [Handover](HANDOVER-LEAN.md)

**Give priority to exact confirmation of replies, controlled resource use and the wider family of client tests.** Keep the production reader unchanged. M47's executable route can terminate the editor process. REP43 suggests a substantial reduction in tests even with fixed orders. Below I give a reproducible 226-test candidate for five fields and explain precisely what its lower bound covers.

## Evidence and status

At the review cut, #739 had landed REP37, M55, M53 and REP38, and #746 had landed REP36, REP35, M46 and M51. All eight report texts match the versions reviewed in #726. M63, REP44 and REP45 now have their originally named inputs. Check local owners before starting anything. **M64 still needs M52.** Keep M50, M56, M58 and M62 with their owners. M48, M49 and M52 remained open with unchanged reports. The M48 head changed, but its proposed extension patch is identical.

These new reports were open. Links pin the evidence I inspected. Check the final changes before relying on them.

| Report | PR | Inspected tree |
| --- | --- | --- |
| [M47](https://github.com/trbarbour/cleap/blob/ce08d415cd7e3052cb8462c66f279468f5d4b91b/doc/reports/REPORT-M47.md) | [#733](https://github.com/trbarbour/cleap/pull/733) | [`ce08d415cd`](https://github.com/trbarbour/cleap/tree/ce08d415cd7e3052cb8462c66f279468f5d4b91b) |
| [M54](https://github.com/trbarbour/cleap/blob/a8cd2feea6f9f535eed83cf34487a514eeedce96/doc/reports/REPORT-M54.md) | [#727](https://github.com/trbarbour/cleap/pull/727) | [`a8cd2feea6`](https://github.com/trbarbour/cleap/tree/a8cd2feea6f9f535eed83cf34487a514eeedce96) |
| [M57](https://github.com/trbarbour/cleap/blob/cf0ed7ec1c01f5259fc820689c362f8d7ee0e725/doc/reports/REPORT-M57.md) | [#750](https://github.com/trbarbour/cleap/pull/750) | [`cf0ed7ec1c`](https://github.com/trbarbour/cleap/tree/cf0ed7ec1c01f5259fc820689c362f8d7ee0e725) |
| [M59](https://github.com/trbarbour/cleap/blob/f767364da94ad6fed5766538b98d5511f6214ffc/doc/reports/REPORT-M59.md) | [#740](https://github.com/trbarbour/cleap/pull/740) | [`f767364da9`](https://github.com/trbarbour/cleap/tree/f767364da94ad6fed5766538b98d5511f6214ffc) |
| [M60](https://github.com/trbarbour/cleap/blob/677df260ef4d7c7df345287e2cdb6bafb90badb9/doc/reports/REPORT-M60.md) | [#734](https://github.com/trbarbour/cleap/pull/734) | [`677df260ef`](https://github.com/trbarbour/cleap/tree/677df260ef4d7c7df345287e2cdb6bafb90badb9) |
| [M61](https://github.com/trbarbour/cleap/blob/86d280ab2e77b4e034f48cfd2f79d1fb42d5255d/doc/reports/REPORT-M61.md) | [#747](https://github.com/trbarbour/cleap/pull/747) | [`86d280ab2e`](https://github.com/trbarbour/cleap/tree/86d280ab2e77b4e034f48cfd2f79d1fb42d5255d) |
| [REP39](https://github.com/trbarbour/cleap/blob/96744b72b228b67786d6bc343d02081ec5ee07c2/doc/reports/REPORT-REP39.md) | [#730](https://github.com/trbarbour/cleap/pull/730) | [`96744b72b2`](https://github.com/trbarbour/cleap/tree/96744b72b228b67786d6bc343d02081ec5ee07c2) |
| [REP40](https://github.com/trbarbour/cleap/blob/a53bea6811df1e102558d09fe581ef2d49bcda9c/doc/reports/REPORT-REP40.md) | [#737](https://github.com/trbarbour/cleap/pull/737) | [`a53bea6811`](https://github.com/trbarbour/cleap/tree/a53bea6811df1e102558d09fe581ef2d49bcda9c) |
| [REP41](https://github.com/trbarbour/cleap/blob/bf0de065fb74ab0625685cc3e23fe5e1bf8d2ca7/doc/reports/REPORT-REP41.md) | [#735](https://github.com/trbarbour/cleap/pull/735) | [`bf0de065fb`](https://github.com/trbarbour/cleap/tree/bf0de065fb74ab0625685cc3e23fe5e1bf8d2ca7) |
| [REP42](https://github.com/trbarbour/cleap/blob/a9f018d3c3ddb55203a39e0378d784729e413531/doc/reports/REPORT-REP42.md) | [#749](https://github.com/trbarbour/cleap/pull/749) | [`a9f018d3c3`](https://github.com/trbarbour/cleap/tree/a9f018d3c3ddb55203a39e0378d784729e413531) |
| [REP43](https://github.com/trbarbour/cleap/blob/786138bcf9c00718c23272f7db7cac275d8ea005/doc/reports/REPORT-REP43.md) | [#742](https://github.com/trbarbour/cleap/pull/742) | [`786138bcf9`](https://github.com/trbarbour/cleap/tree/786138bcf9c00718c23272f7db7cac275d8ea005) |

I compared the reports with selected definitions, theorem statements and controls, checked prior report versions and independently tested the order criterion below. I did not run Lean, the performance harnesses or the pending PRs' CI. Reported timings and coverage remain experimental.

## Replies and resource bounds

**M47 P1 first.** Measure a real end-to-end Meta reader with a single equation against the original answer. The equation refused all 1,120 modified records. Separate field checks admitted five altered explanations and four altered left-out-rule fields. They still satisfied the weaker claims. Exact equality is the appropriate contract if the user expects the same diagnostic. Preserve the status, source, witness, cuts, reason, alternatives and omitted rules, including on a miss.

The measured executable route reduced the median from 259 to 178 ms and total time from 179.5 to 92.9 s on 216 requests. The 184 ms median for Meta plus one equation is **simulated**. Its estimated total is 156.2 s. Most of the median gain and most of the aggregate gain have different explanations. Three simulated regressions of 0.1–0.5 s deserve investigation.

**Defer P2.** The study's fallback condition also fails. A stack overflow at one million terminated Lean, so a slow-request threshold cannot ensure fallback. Interpreter work escaped normal heartbeat accounting, the harness lifted the kernel limit, and the library forbids the unsafe evaluation route. The 19 additional generated successes show potential. They do not justify relaxing any of those safeguards. Retain normal limits and test process isolation privately. **P3** requires a precise statement of what a miss means. A certificate of impossibility and a proof that a bounded algorithm returned a particular diagnostic answer different questions. Never replace the latter silently.

**M57.** Test 128 **binary** digits alongside a divisor allowance. No loss on 15,807 generated requests is encouraging. At 64 digits the larger cohort lost 99 answers. The two-bit tightness result concerns a nonzero pivot estimate on a well-shaped table with the pivot row present. The check does not cover earlier fact sums, candidate enumeration or input size. A later round noticing an oversized sum is too late to prevent its allocation. Extend coverage to the sum before claiming an end-to-end limit. Leave M63 independent of the pending head. Defer a Hadamard proof until a client needs an advance guarantee of completion under that limit.

**M48 remains Tim's decision.** I still recommend supplied rounding derivations under existing guard and value roots if those roots authorise claims. Keep totality for value exclusions, reject disabled roots and test the M33 programs outside the build. This broadens permitted evidence. No automatic rule, reader, solver default, audit exemption or toolchain change is authorised here.

## Projection and search

- **M54.** Try the cheap contradiction check before elimination. Its certificate settles emptiness, which must remain distinct from successfully producing a projection. Try division first, then certified exact deletion on refusal, retaining pointwise as a fallback. Sequential support prevents circular deletion. Exact and rounded certificates complete 9 and 11 of 45 respectively. The extra two concern one system. Defer rounded search. The combined 15 and 17 figures are exploratory Python results. Require Lean replay before using them as baselines.
- **M59.** Use permutation-insensitive comparisons only on the long-search arm initially. The large suite drops from 238,619 to 18,942 links, but smaller searches slow by 1–23%. Test a switch based on actual links. The `Same` relation deliberately imposes no equality when the baseline exhausts its link budget. Never cache such a stop as failure. Restrict the proposed superset optimisation to a proved monotone driver. Adding a contradictory row can let a different driver stop immediately and a stronger row can cause an obstructing row to be deleted.
- **M60.** Take the exact gap test into a private chain after landing. Keep the natural lower-bound premise. A width of at least d − 1 suffices, yet at a = 0 the interval in `a ≤ 2t ≤ 3a` has width zero and contains zero. On small systems 821 of 1,910 conditions disappear, leaving only rows in 242 of 834 columns. The remaining 1,089 include 1,053 demonstrated necessities and 36 unresolved. A counterexample to dropping a condition is useful for branch selection. It does not refute the whole system. Test division before the gap finder and recheck each result against the original coordinates.
- **M61.** Try partial classes for points after the original finder. It already excluded every one of the 2,868 excluded columns. On 198 stalled systems some choice of column always yielded a point. That is an oracle comparison until a policy selects columns within a shared budget. Rank columns and children separately. Preserve complete ordered coverage for negative certificates regardless of visitation order. Of 1,916 shared positive columns, 340 took more classes than exhaustive cases. One point was missed and a rule was added after inspecting totals. Freeze a fresh holdout. Prove emitted-tree acceptance separately from checker soundness.

## Counting and sharing

**REP39.** A final match is suitable where a client needs concrete bits. It preserves the source outcomes, order and draw labels. It changes open search occurrences. For an uncut traversal each open answer becomes two with half the share and costs two more nodes. When only the count matters, split the shares after the run under the link and scope premises. Never assume the same budget completes both runs. This is a useful extension to REP44 after both studies land.

**REP40.** Keep invocation identity separate from definition-local labels. Expansion preserves the search term for the one closed nonrecursive definition in the experiment. Literal reuse of a label inside a definition still aliases. The next boundary is a shared argument with private choices freshly allocated per call. Recursive invocation would require a dynamic supply. Static sites alone cannot distinguish repeated calls.

**REP41.** Use named patterns for linking to runtime paths. Addition over disjoint constructors is safe. Multiplication over fields needs independence. The proof of `independent_iff` assumes positive sizes throughout the context and `count_pat` requires the indicated filling premise. Include an empty-type control before extending either claim. Count shared names once. Neither a normaliser from runtime equalities nor a general runtime correspondence has yet been proved.

**REP42.** Accept `uses_iff` within C6 for the same closed environment, arbitrary environment and result types and quantification over all clients. One shared observation and one rerun observation are incomparable. Equality of the two contextual equivalences does not make the programs “share once” and “run twice” interchangeable. Keep the two-test and three-run reductions as conjectures. The finite search does not settle them.

## REP43 and the five-field opportunity

Use the proposed 18 fixed tests for hand proofs once checked. Leave the executable procedure alone. The previous 23 were least within 26. The enlarged family has 38 orders, including complete tails. The new adaptive lower bound concerns plans that ask each bit at most once, expose the padded answer path and observe choice behaviour, without fresh client choices or reruns. Replacement inside a deciding family need not preserve a client's behaviour on arbitrary inputs. [REP38](reports/REPORT-REP38.md) likewise remains correct about 84 within 108. REP43's 57 use a wider universe. **Extend REP45's comparison without discarding its original restricted question.**

### A candidate that can be checked independently

I transcribed `Adaptive.enough` from [REP43Full](https://github.com/trbarbour/cleap/blob/786138bcf9c00718c23272f7db7cac275d8ea005/Cleap/Bridge/REP43Full.lean). For each canonical subset g read before y, name the remaining k fields a, b, … in their inherited order. Always include the empty tail. Add the following words as tails after y. The first four nonempty rows follow the study's `few`. I found the last by exact cover.

| k | Additional tails |
| --- | --- |
| 0 | none |
| 1 | a |
| 2 | ab |
| 3 | cba ab ac bc |
| 4 | ba bd ca cb cd da abc adb adc dbc bacd bdca cabd cdba dacb |
| 5 | ab abcde abedc ac acbd acbe ad adbc adbe adce adecb ae aebc aebd aecd baced bc bcad bcae bd bdac bdae bdce bdeca be beac bead becd caedb cba cbade cbeda cd cdab cdae cdbe cdeba ce ceab cead cebd daceb dba dbaec dbcea dca dcabe dcb de deab deac debc eacdb eba ebadc ebcda eca ecabd ecb eda edabc edb edc edcba |

For each REP29 tail t and each remaining field m, check that some selected word becomes t with m removed when m is also removed from that word. If m occurs in t, also require a selected word containing m. I enumerated distinct-letter tails and checked both conditions for every prefix. The 3-, 4- and 5-field runs checked 54, 328 and 2,220 such pairs with zero failures, giving 18, 57 and **226** tests respectively. For five fields that is 32 empty tails plus 5 + 10 + 40 + 75 + 64. This is a computational check against a proposed sufficient criterion. It still needs Lean replay.

**Why this is tight for that criterion.** Fix g and k ≥ 2. For each m every nonempty word on the other k − 1 letters must occur on deleting m. Each chosen nonempty tail contributes at most one such word per m. Thus at least the number of nonempty partial permutations on k − 1 letters is required, namely 1, 4, 15 or 64 for k = 2, 3, 4 or 5. For k = 1 the membership clause forces the singleton. The construction attains all these bounds. This argument does **not** show that every deciding family must meet the criterion for four or five fields. A separating-witness theorem or a different smaller deciding family would resolve that gap.

## Integration

Two four-member Lean batches have landed with the new build-generated lists. This establishes feasibility for these changes. It does not estimate steady-state throughput. Keep one integrator and [rule 5](CHECKS.md). Preserve individual audit inputs, regenerate in the build and avoid edits to live integration scripts. The [briefs](TASK-LEAN-AFTER-726.md) keep independent work available while the pending studies finish.
