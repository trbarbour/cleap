# Lean after #452 · review through #474

24 December 2026 · [Reviewed revision ab013d4](https://github.com/trbarbour/cleap/tree/ab013d4dd334487fdc1eb677dcc18005db481cc9) · [Brief](TASK-LEAN-AFTER-451.md) · [Previous review](REVIEW-LEAN-THROUGH-451.md)

**Keep the current G3 checks. Take bounded elimination and requested-value sums to a combined Lean trial. Adopt REP5's four observations for its precise source language.** These are the most consequential results of the nine completed assignments. No production change, new assignment or transfer of decision authority follows from this review.

| Priority | Recommendation to Tim | What would settle the next decision |
| --- | --- | --- |
| 1 | Correct the G3 trust account immediately. Retain the filter-only exception and all current checks. | Direct obligations and fixed elaboration scope tested together against coercions and replacement instances. |
| 2 | Prefer a second pass after the existing table, with guard sums first and requested sums second. Keep both experimental for now. | Replay the combined checker with the proposed limits, revised exactness and the existing command's full reply contract. |
| 3 | Connect the written-source reader and the single-match proof. | One source-linked example for each projection, independently checked places and a refusal for each unsupported shape. |
| 4 | Reduce repeated evidence construction and the cost of proving site flatness. | Separate before/after measurements. Keep the registration policy unchanged during both trials. |

I checked the reports against definitions, tests and measurement code, and verified merged status and successful GitHub CI including `all green` on the nine Lean PR heads. I independently checked M15's frozen data and ran the arithmetic experiment below. I did not rebuild Lean, repeat the timings or rerun the full table search. Lean stays at [4.36.0](../lean-toolchain) under [L13 and D29](DESIGN.md). The distinction in [ARCHITECTURE](ARCHITECTURE.md) between a proposed object and an independently fixed specification matters in all four areas.

## 1. G3 still depends on the class checks

[V30 · #459](reports/REPORT-V30.md) changes my assessment in §3 of the previous review. I treated the old arm checks as diagnostic for the compared shapes. **They still enforce instance identity.** The trust table in V29, the broad claim above `G3Policy` in [PairTarget](../Cleap/Meta/PairTarget.lean), and any reading of Q25 that assumes the writer alone determines execution need this qualification. Use V30 §6 as the current trust account.

Two failures have the same underlying cause. Agreement of two expressions elaborated in one ambient scope can reflect the same unintended interpretation twice.

- A coercion can make the obligation concern a projection out of a box. A projection that reads the box twice can run the lower level twice. The kernel checks the statement it receives. The present type check matters.
- A later instance of `NonDet (List.L α)` can run a choice alternative twice. The candidate and the late writer can agree. The old equations captured the class's instance earlier and catch this change. Keep the matcher check and the checks for choice, guard and hole.

[The harness](../Cleap/Bridge/V30Tests.lean) includes a generated unit under the later instance. The existing class refuses it. This is evidence against removing checks, with no demonstrated production acceptance of either mutant. [accepts_of_alike](../Cleap/Bridge/V30Runs.lean) proves a statement about a model of the walk. Agreement with the metaprogram on the eight arms of each of four admitted units is finite evidence. The depth bound of 200, types and instances are premises. The fuel comparison follows under those premises.

**Next decision.** Support a trial of both repairs together, alongside existing checks. Require the obligation to mention the actual level, fuel and matcher constants applied directly to the intended type and instance. Elaborate templates in the class module and substitute only the intended names. Test later macros, notation, instances, coercions, harmless aliases, imports and stale records. A check that looks for names anywhere inside a coerced term would miss the issue. Preserve V30's two mutants as controls. Correct the source comment when touching the validator. No second class or retirement of checks on this evidence.

## 2. What clients can observe

### REP4 · store conversions

[REP4 · #464](reports/REPORT-REP4.md) supports the simulation approach. [run_agree](../Cleap/Bridge/REP4Store.lean) needs preservation by operations. Lookup determines the table pointwise. Enumeration enters when expanding back to a list. Completeness gives recovery, while distinct keys matter for the shape of the representative. Reversing enumeration can change the representative without affecting a client.

For [real decision maps](../Cleap/Tests/REP4Map.lean), `addBinds_nodup` removes the motivation for a shadow-cleaning pass on reachable maps. On duplicate-free maps matching raw lookups gives a permutation. Raw equality can still distinguish opposite orientations of one alias. Conversely, matching each unknown's possible values loses correlation. A later binding can expose that loss. `SameModels.addBinds` is the useful result under the scoping hypotheses. A branch also has a constraint log.

Accept the local relation. Defer normalisation and a common store interface. For a real replacement, compare joint visible models of map and log, specify hiding and renaming of private unknowns, and relate successor branches, including cuts. Add order or node counts only for clients that observe them. A fast lookup benchmark cannot discharge these obligations.

### REP5 · a finite basis with a sharp boundary

[REP5 · #465](reports/REPORT-REP5.md) is the main architectural result. For a closed pair of bits bound first in C6, [bits_iff](../Cleap/Bridge/REP5Basis.lean) gives necessary and sufficient tests for every body using a shared value or rerunning its code.

| Consumer | Adequate observations |
| --- | --- |
| Single use in the stated grammar | Whole pair, first projection, second projection |
| Single use with constructor demand | Also demand the constructor and discard both fields |
| Shared or repeated C6 use | Whole pair, both projections, and a shared read of the second field before the first |
| Sharing plus constructor demand | Open. Neither theorem supplies this combination. |

Agreement compares every list of offered alternatives. Success records value, ordered events with places and alternatives, and unused input. Waiting records the next place. Identities, scheduler order and fuel are outside this observation. The reverse test matters because the second field may settle a coin used by the first. Two coins at the same place can exchange their roles invisibly on an isolated read. All four tests have separating examples. Do not drop a test on the strength of bounded enumeration with unique labels.

The [general basis](../Cleap/Bridge/REP5Basis.lean) lists nonempty orders of distinct bit positions. For n leaves its size is the sum of n!/(n−k)! for k from 1 through n. That gives 4, 15 and 64 tests at two, three and four leaves. Finiteness of the family still leaves universal quantification over alternative lists. Use a proved termination bound for a finite comparison. Avoid making exhaustive basis generation the default for large products.

REP3's constructor observer separates the diagonal examples that agree in all C6 clients. REP5 therefore proves a genuine expressivity boundary. Keep the stronger exposure relation as a sufficient implementation invariant. For a subsequent theory study, allow a sequence to demand a constructor without a field, **then continue** on the same shared value. Test constructor before projection and after projection. Prove the evaluator simulation and both directions for that grammar before claiming a new basis. Arbitrary placement under binders, recursion, failure and generated search remain separate questions.

### REP6 and REP7 · joining the evidence

[REP6 · #457](reports/REPORT-REP6.md) joins structural relatedness to exposure and proves [one actual matcher](../Cleap/Bridge/REP6Follows.lean) satisfies the five `Reads` equations at every level. The resulting `Follows` concerns a supplied closed term at the root. A plain request needs no helper. `fstOut_in` is a true comparison that the shape method misses. Preserve the distinction between refusal, inconclusive search and a proved difference.

[REP7 · #466](reports/REPORT-REP7.md) obtains a candidate from a small written block. [Block.candidate_iff](../Cleap/Bridge/REP7Text.lean) pins it relative to the text representation given duplicate-free origins. [readBlock and declaredAs](../Cleap/Bridge/REP7Read.lean) bridge syntax and declaration by tested programs. Parser, these readings and hand-fixed origins still matter. Exchanged labels can survive a lift comparison and fail the independent place test. Retain Q16's redex, shared let and intentional repeated calls outside the reader where unsupported. Run registration fixtures through the Lake build with repository options.

I favour extending the reader first to a single known-pair pattern returning a field. Record binder positions and the actual matcher occurrence before translating to a projection. Test shadowing, a swapped field and a label mutation separately. Then try two matches returning different fields. Two occurrences returning the same field need an occurrence-to-matcher association. Keep captures, ignored fields in a constant arm, unknown pairs at zero, nested matches and conditionals outside the claim until separately justified. Consolidate the two proof commands only after identical behaviour on old inputs, registration, failure and rollback. A whole-result proof alone does not transport REP5's contextual result to the lift.

## 3. Solver decisions and independent cross-check

### M14 · use the existing table first

[M14 · #469](reports/REPORT-M14.md) validates the concern about insertion order. With `freeN` first, inserting the improved finder inside the rule replaced 288 existing any-result certificates on A–C. A second pass preserved them. The gain was 194 new guard refutations on A–C and 329 on E with `elimSharp` at 500. The 101 E cases previously lost by limited elimination alone are retained. Correct my earlier example and brief. E:197 generated 10,771,002 proposals and finished. E:338 was harmless. E:341 is the next large stress case. The exact input that exhausted memory was not established by the old line count.

**P1.** Prefer [afterTable](../Cleap/Bridge/M14Find.lean) with the proposed limit of 500 rows, 500 cumulative combinations and magnitude at most 10⁹ for retained numbers. Measure a production-shaped trial before switching. The last pivot keeps the strongest opposing bounds. Its theorem relates completed runs to the original proposer. It does not prove completeness of elimination for all sums. A stopped search is inconclusive. Magnitude is checked after a step, and the original pair pass is uncapped. This is no memory or latency guarantee.

Two details deserve additional tests.

1. `retry_check` and `retry_absent` preserve existing successes. But `retry.listExact` is the old flag conjoined with success of the old check. On an exact miss this loses the flag even though `exactAt` stays true. The [table interface](../Cleap/Bridge/NegTable.lean) distinguishes these claims. An empty table with the root-search checker is a simple test of the difference. Establish which status fields actually reach command users. Compare full listings, gaps, hints, disabled rules and custom checkers. Avoid promising identity of every observable reply on the strength of two theorems about certificates.
2. The second pass repeats pair search. Removing it needs evidence that the relevant pair pass really ran and failed on those rows. Keep the support-two result and the old path when that evidence is unavailable. Profile the whole command including misses.

**P2.** Expose limit, pivot, work used and the next required amount as diagnostics. Distinguish stopping from a completed unsuccessful proposal and from proved impossibility. Prefer an optional trace first. Preserve proof-relevant replies and avoid promising that this next increment will finish the job.

**P3.** Prioritise checking a supplied successful certificate. M14 reports 22–40 ms to check a sum where rerunning the finder can take seconds. Reconstruct the request, enabled root, dimensions, signs and scope independently. Preserve any promise about first certificate, completeness or failure with separate evidence. A sound vector alone proves none of those. Keep registration, dependency audit and rollback. This trial can proceed independently of the rule changes.

### M15 · change exactness with the certificate language

[M15 · #462](reports/REPORT-M15.md) corrects M13 and my previous review. A one-node refutation could be a cycle or climb. On 100,000 requests, 1,763 were open before guard sums, 720 closed by pairs and 143 more by guard elimination. The remaining 900 requests concern 627 systems. At zero, pairs alone found **22**, and limited elimination found **839**, in place of the earlier 120 and 840. The residual file records two case proofs, eleven witnesses, one cycle and 47 open entries besides the sums. Thus 48 lack a sum, case proof or witness in that classification. Three supplied vectors check, including the cycle entry. Do not count them twice.

**Independent result.** I regenerated A–C from the seeds, checked all 839 recorded sums and three supplied sums by integer arithmetic, and verified all eleven witnesses against every row. Each recorded sum fails when its equation rows are discarded. I then ran a separate implementation of M14's last-pivot strategy on the M15 systems **with both rows of the equation**, without hints or a pair prepass.

| Rows and cumulative combinations | Checked sums found | Finished without a sum | Stopped | Of the three supplied cases found |
| --- | ---: | ---: | ---: | ---: |
| 200 | 829 | 52 | 19 | 0 |
| 500 | **842** | 58 | 0 | **3** |

This supports trying 500 for both uses. The gains at 500 include A:12374 at 0 and A:18771 at 0 and 3. A smaller global budget can outperform M15's 5,000-per-pivot search because the last pivot avoids the cross product. The appendix checks vectors against the original rows. It neither certifies the new search in Lean nor proves that any of the 58 lacks a sum. The sample is conditional on M15's previous table results. Replay the actual combined table and compare request IDs before forecasting end-to-end coverage.

**Recommendation.** Support the proposed value-specific certificate under `valueClash`, subject to this design test. Reuse the [one-node checker](../Cleap/Bridge/M15Sum.lean), require a readable equation and `Total v` for exclusion, and bind the result to the exact environment, term and value. Keep the guards-only pass first. Adding equation rows caused twenty guard successes to be missed in M15's separate search. A requested-value exclusion never establishes absence of all results.

**Do not compose the two wrappers mechanically.** M14 correctly skips a miss known exact for the existing certificate language. In M15, 196 of 203 previously exact open requests have sums under the enlarged language. The old exactness test would suppress them. `chased_exact` is the mandatory regression. Retain a successful old certificate first, retry eligible guard misses, then try the new value rule on remaining eligible requests, including old exact misses. Recompute exactness for the enlarged language even on successful replies that list all applicable roots. For the new rule require the old settled condition plus either no readable equation or evidence ruling out sums, such as `noSum_exact`. A budget stop supplies no such evidence. Test both table orders, all listing modes, the inventory and certificate text round trip.

Defer a separate cycle or climb constructor. Sums covered 80 of the 81 old dropped leaves, and the independent trial also covers the exceptional cycle. Keep a regression for that control flow. Study broader linear result equations such as `a + b` separately. The measured workload requested only a single unknown.

### M16 · keep rounding experimental

[M16 · #460](reports/REPORT-M16.md) separates a stronger checker from a better proposer. Across A–C and E, 21 systems gained at the raised root, including 20 on E. Two E cases previously counted as trees admit one sum. Six have checked fractional witnesses precluding a zero-bound sum. The other fifteen have checked zero-bound vectors missed by the limited proposer. Those fifteen must be matched by ID against M14 before adding any gains.

Accept P1. Of 138 open repository examples in the scan, zero-bound sums already closed 136 and raising helped neither remaining case. For P2, [rootOk_of_zero](../Cleap/Bridge/M16Root.lean) preserves existing vectors. Four rounds are a reasonable experimental choice, with bounds recomputed by the checker. This changes what the rule accepts and says nothing about which vector search returns first. For P3, keep pairs above bounds as a cheap comparison if a real rounding client appears. Defer both the production rule and a broader case language.

## 4. Proof generation, cross-host lessons and delivery

[I24 · #472](reports/REPORT-I24.md) revises the performance priority. On twelve shared bindings the reported lift takes 31–38 seconds before the proof command begins. In the profiled portion, 29.3 of 29.4 seconds go to evidence proofs. On the many-site example, site flatness takes 13.3 of 13.9 seconds of typing. The separate registration comparison takes about 11 seconds in Meta and 0.04 in the kernel. These profiles identify work to remove. They are not additive timings of one run.

1. Prove a shared value once at its binding. If caching proof goals instead, include the local context, supply, type and evidence premises. Reuse of a proof must never identify independent source calls. Retest the Q16 and REP7 controls.
2. Prove `ctx_flat` from a kernel-checked decision on the list, with equivalent statement and negative duplicate-site tests. Measure proof size, kernel time and diagnostics across the three benchmark families. This can be developed separately from the binding work.
3. Defer global kernel-first registration. [I24Registration](../Cleap/Tests/I24Registration.lean) demonstrates different acceptance for irreducible definitions and heartbeat limits. Kernel validity remains necessary, while a second check and a transparency diagnostic disappear. Consider a scoped trial for `#logic_follows` only if the remaining cost warrants it. Require synchronous rejection, no orphan matchers or unresolved variables, clean rollback even on a kernel error, registration after success, unchanged audit profiles and explicit review of newly accepted inputs.

[CA10J](reports/REPORT-CA10J.md) strengthens the case for specifying client observations separately from provider evidence. Equal completed bags across schedulers, the same outcome including cuts for a store change, and time to first answer under delayed joining are three different tests. Support the provider/client split in the pilot. Keep the list as reference for trie and delayed-join experiments. Require Lean-specific evidence before importing either optimisation. The Agda root checker and its import policy belong to the Agda decision.

[Integration round 3.17 · #473](integration/merge-log.md) recorded 64.3 minutes median from first readiness, 44.4 from latest readiness and 31.8 waiting for the front. Only eight of twenty met 45 minutes from first readiness. Trial merges at readiness can detect genuine inventory conflicts early. The estimate correction and #471's Agda split are sensible. Only one of seventeen packages would have saved a rerun by reusing a verdict. Keep the single integrator and current verdict rule.

**Recommend a bounded mixed Lean/Agda trial for Tim's approval**, beginning with a dry run. Require reviewed, disjoint changes with no shared policy, workflow, toolchain or integration edits. Bind both heads and the base to one candidate, force both full suites and verify the exact combined tree. Land atomically or fall back to separate runs. Two ordinary sequential merges would expose an untested intermediate tree. Invalidate on movement or failure. Compare queue time, runner minutes, retries and attribution of failures with the serial baseline. No batching rule changes here.

## Appendix · reproducing the arithmetic cross-check

Run this JavaScript with Node.js from the reviewed repository root. It reads [residual.tsv](../scripts/m15/residual.tsv) and [supplied.tsv](../scripts/m15/supplied.tsv). It follows the [draw order](../scripts/m15/Measure.lean) and [elimination equations](../Cleap/Bridge/AbsPropose.lean). All inputs here fit the initial budget. The tighter assertion of 100,000 on intermediate entries passed throughout, keeping products and differences within exact integer range for JavaScript numbers. The printed last count is the overlap with the supplied cases.

```js
// Node.js, run from the repository root
const fs = require('node:fs')
function read(name) {
  return fs.readFileSync('scripts/m15/' + name + '.tsv', 'utf8').trim()
    .split('\n').map(line => line.split('\t'))
}
function check(ok) { if (!ok) throw Error('check failed') }
function draw(seed, lo, hi, k, count) {
  let a = seed + 1, b = 1
  function random(l, h) {
    a = 40014 * a % 2147483563
    b = 40692 * b % 2147483399
    return l + (a - b + (a <= b ? 2147483562 : 0) - 1) % (h - l + 1)
  }
  return Array.from({length: count}, () => {
    const n = random(2, 4), m = random(1, 5)
    return Array.from({length: m}, () =>
      [...Array.from({length: n}, () => random(lo, hi)).reverse(), random(-k, k)]
    ).reverse()
  })
}
const sets = {A: draw(7,-3,2,9,20000), B: draw(11,-1,1,9,20000),
              C: draw(13,-2,2,120,10000)}
const unit = (n,i) => Array.from({length:n}, (_,j) => +(i === j))
function proves(rows, weights) {
  check(rows.length === weights.length && weights.every(x => x >= 0))
  const total = rows[0].map((_,i) =>
    rows.reduce((s,r,j) => s + r[i]*weights[j], 0))
  return total.every(x => x >= 0) && total.at(-1) > 0
}
function search(rows, n, cap) {
  const m = rows.length
  let work = 0
  let rs = rows.map((r,i) => r.concat(unit(m,i)))
  for (let i=0; i<n; i++) rs.push(unit(n+1+m,i).map(x => -x))
  check(rs.length <= cap)
  for (let i=0; i<n; i++) {
    function cut(xs) {
      if (i+1 < n || !xs.length) return xs
      return [xs.reduce((a,b) =>
        a[n]*Math.abs(b[i]) >= b[n]*Math.abs(a[i]) ? a : b)]
    }
    const p = cut(rs.filter(r => r[i]>0)), q = cut(rs.filter(r => r[i]<0))
    const next = rs.filter(r => !r[i]), cost = p.length*q.length
    work += cost
    if (work > cap || next.length+cost > cap) return 'stop'
    for (const a of p) for (const b of q)
      next.push(a.map((x,j) => a[i]*b[j] - b[i]*x))
    check(next.every(r => r.every(x => Math.abs(x) <= 100000)))
    rs = next
  }
  const hit = rs.find(r => r[n]>0)
  if (!hit) return 'miss'
  check(proves(rows, hit.slice(n+1)))
  return 'hit'
}
const data = read('residual'), supplied = read('supplied')
const key = r => r.slice(0,2).join('/')
check(data.length === 900 && new Set(data.map(key)).size === 900)
for (const cap of [200,500]) {
  const counts = {}, hits = new Set()
  for (const row of [...data, ...supplied]) {
    const [id,v,kind,payload] = row
    const g = sets[id[0]][+id.slice(2)], n = g[0].length-1
    const e = [...unit(n,0), -v], rows = [...g,e,e.map(x => -x)]
    if (kind === 'sum') {
      const w = JSON.parse(payload)
      check(proves(rows,w) && !proves(g,w.slice(0,-2)))
    }
    if (kind === 'result') {
      const x = JSON.parse(payload)
      check(x.length === n && x.every(y => y>=0))
      check(rows.every(r => r.reduce((s,c,j) => s+c*(x[j] ?? 1),0)<=0))
    }
    if (supplied.includes(row)) continue
    const status = search(rows,n,cap)
    if (status === 'hit') hits.add(key(row))
    counts[status] = (counts[status] || 0)+1
  }
  console.log(cap, counts, supplied.filter(r => hits.has(key(r))).length)
}
```
