# Lean review during the #501 round

24 December 2026 · [Inspected main](https://github.com/trbarbour/cleap/tree/fc3044219e04c35b14e88c5f5226a5a1c39301d9) · [Previous assessment](REVIEW-LEAN-DURING-478.md) · [Next independent investigations](TASK-LEAN-PARALLEL-501.md)

**Prioritise the G3 repair already in #524. Keep the new solver and generator work experimental.** The strongest new solver lead comes from looking at the negative and positive results together. In a separate arithmetic experiment, integer rounding closes the ten value requests left after combining 842 exclusions with 48 witnesses. The 48 remaining after rounding are exactly the 48 with checked points. This is a result on a fixed sample. It needs a Lean certificate and an independent replay.

## What has landed

On the inspected revision, REP8, REP9, REP10, M17, M18, V31, I26 and I27 have landed. REP11 (#494) and M19 (#497) were still open. The four-way split of the self-tests in #504 has landed. I25 has now surfaced as #525. The ten #501 assignments all have PRs. Keep CI repairs and final integration with those owners. No new task needs an open head.

At the first inspection all twelve PRs below were open. I25 turned green during review. On rechecking the refreshed heads of REP12, REP14 and REP15, their reports and task-specific Lean files matched the cited revisions. Green records a successful CI workflow with `all green` for the cited head. It does not establish compatibility with subsequently merged work. Report links are pinned to the evidence reviewed.

| Report | PR | Revision | CI snapshot |
| --- | --- | --- | --- |
| [REP13](https://github.com/trbarbour/cleap/blob/d885f16d68a0626fc3d6e6239bb5a2ab1ed7ce65/doc/reports/REPORT-REP13.md) | [#506](https://github.com/trbarbour/cleap/pull/506) | `d885f16d68` | Green |
| [I29](https://github.com/trbarbour/cleap/blob/139b99eed196c7b8b9b6bc40ca69cd197109a2fb/doc/reports/REPORT-I29.md) | [#507](https://github.com/trbarbour/cleap/pull/507) | `139b99eed1` | Green |
| [M20](https://github.com/trbarbour/cleap/blob/c046e9af8e04e63069a501ddd04528058b7a5426/doc/reports/REPORT-M20.md) | [#510](https://github.com/trbarbour/cleap/pull/510) | `c046e9af8e` | Green |
| [V32](https://github.com/trbarbour/cleap/blob/a273e10f790c241f961dad032a415c3438d11f3c/doc/reports/REPORT-V32.md) | [#512](https://github.com/trbarbour/cleap/pull/512) | `a273e10f79` | Green |
| [REP15](https://github.com/trbarbour/cleap/blob/953e74bab40d458e9294aaa2f61f33e285acd88a/doc/reports/REPORT-REP15.md) | [#513](https://github.com/trbarbour/cleap/pull/513) | `953e74bab4` | Green |
| [REP14](https://github.com/trbarbour/cleap/blob/526d96e087b658edfd2c66aa339bfafcd81764aa/doc/reports/REPORT-REP14.md) | [#514](https://github.com/trbarbour/cleap/pull/514) | `526d96e087` | Green |
| [M22](https://github.com/trbarbour/cleap/blob/fbb6e7bd6a5f303c13df441aeb0a9fe7c50f8176/doc/reports/REPORT-M22.md) | [#517](https://github.com/trbarbour/cleap/pull/517) | `fbb6e7bd6a` | Green |
| [M21](https://github.com/trbarbour/cleap/blob/b50d0842afa79de219b3d7433ac6ffc902f26954/doc/reports/REPORT-M21.md) | [#518](https://github.com/trbarbour/cleap/pull/518) | `b50d0842af` | Green |
| [I28](https://github.com/trbarbour/cleap/blob/4d0b54969a6352b67f29ae9bdd87b927e4971aea/doc/reports/REPORT-I28.md) | [#521](https://github.com/trbarbour/cleap/pull/521) | `4d0b54969a` | Green |
| [REP12](https://github.com/trbarbour/cleap/blob/e55012ac78d094f98172f08e6af547b20faa330f/doc/reports/REPORT-REP12.md) | [#522](https://github.com/trbarbour/cleap/pull/522) | `e55012ac78` | Green |
| [V33](https://github.com/trbarbour/cleap/blob/6e4038f69c37e8e80872b7a4e8079a01f4b006cd/doc/reports/REPORT-V33.md) | [#524](https://github.com/trbarbour/cleap/pull/524) | `6e4038f69c` | Green |
| [I25](https://github.com/trbarbour/cleap/blob/6373a96ffc9e5f3bbb2fac47607b63bae8e690af/doc/reports/REPORT-I25.md) | [#525](https://github.com/trbarbour/cleap/pull/525) | `6373a96ffc` | Green |

I inspected reports, selected sources, controls and CI, including the production path proposed in #524. I reran the numerical comparisons below using independently implemented arithmetic. I did not compile the Lean branches, rerun the timings or inspect every generated proof. Recheck changed heads before relying on them. Keep [Lean 4.36.0](../lean-toolchain), L13, D29 and existing registration and audit gates.

## 1. G3 and the evidence a validator needs

**V32 and V33 support the same repair from different directions.** V32's independent statement reader can establish which five constants a theorem names. It cannot establish what their bodies execute. A previously checked type can survive replacement of a body in a deliberately stale import. The test bypasses normal rebuilding, so it demonstrates a boundary of statement inspection. Keep fresh builds and validation of actual bodies. Occurrence of a name somewhere in a term is a useful diagnostic only.

In [#524's matcher check](https://github.com/trbarbour/cleap/blob/6e4038f69c37e8e80872b7a4e8079a01f4b006cd/Cleap/Bridge/V21Read.lean), both comparisons now receive the intended list instance explicitly. The level comparison catches the alternative run twice. For the fuel function the instance only affects a cut compared by conversion in these controls. The independently compared written arm still matters. Preserve both checks.

[The proposed statement check](https://github.com/trbarbour/cleap/blob/6e4038f69c37e8e80872b7a4e8079a01f4b006cd/Cleap/Bridge/V33Statement.lean) compares the whole statement after limited syntactic cleanup, then checks that the term and table definitions contain the actual data handed over. The dispatcher invokes it and the class writes from fixed templates. This addresses both directions of the ambient-scope problem. An honest unit must continue to pass after a local declaration, and a wrong obligation must fail even if the local interpretation would accept it.

**Support landing #524 through its existing owner and queue after the combined checks.** The PR records Tim's approval. Keep the four admitted units, late instance, wrong theorem, alias, eta-expansion, boxed result and twice-running matcher as mandatory controls. Retain the existing class, type, instance, occurrence and body checks. Templates, substitution, environment readers, unfolding and conversion remain trusted. The finite controls cover neither arbitrary reducibility changes nor unification hints. After landing, update [Q25](DESIGN.md) as proposed in V33 §6, including these limits and the observed conservative syntax refusals. Leave [the G3 boundary](BOUNDARY-G3.md) with #524. Do not open a competing repair or extend the class.

## 2. Arithmetic evidence

### M20 and M21 must agree on what was read

M20's separate linear reader covers repeated operands, known inputs and local names. It avoids feeding richer equations to the difference-based cycle checker. Accept that separation. In particular, a missing public number cannot silently supply zero. Preserve the restriction to leading guards and the distinction between an unsupported body, an inconsistent equation and a failed search.

The implication from a derivation to row satisfaction is enough for exclusion. The converse needs more. M21's `derives_iff_rows` uses its own `Readable` and totality premises. M20's `request_iff` concerns a different reader. The term with two zero-bounded unknowns asked for their sum 3 is a useful cross-check. Omitting the equation admits the zero assignment. Reading the equation rejects it. **Use one named row interpretation per claim.** Reprove the exactness condition against that interpretation before adopting the new reader. An old unread-equation proof can cease to apply. Test `pinnedSum`, the repeated variable at an odd value, missing input and a guard behind a let. No workload benefit for general sums can be inferred from A–C, whose requested result is one unknown.

For M21, keep the bounded search outside the kernel and check each point on the original term. A miss up to 255 is a statement about a box. Spent work proves even less. I favour a supplied positive witness experiment first. Trial 250 and 1,000 work units on real clients before changing the default finder. The reported 33 and 43 hits are out of the 48 successes in this sample. A finite box can justify a global exclusion only with certified bounds on every coordinate and a complete proof that the box was cleared. In M21 P2, 82 should be understood as a count of candidate integer points where applicable. A bounded rational region need not have finitely many rational points.

### Reconciliation by request

I joined [M17 outcomes](../scripts/m17/outcomes.tsv) to [M21 points](https://github.com/trbarbour/cleap/blob/b50d0842afa79de219b3d7433ac6ffc902f26954/scripts/m21/points.tsv) by system **and requested value**. I regenerated the rows using the [original recipes](../scripts/m15/Measure.lean), checked nonnegative integral coordinates, dimensions, the recorded upper bound, every guard and the requested first coordinate. All 48 distinct found points pass and belong to M17's 58 unresolved requests. M21's eleven earlier witnesses are included in the 48.

| Partition of the 900 | Count | Evidence |
| --- | ---: | --- |
| Excluded by the existing root sum experiment | 842 | M17, including the three supplied cases among M21's misses |
| Positive point | 48 | 11 previously recorded and 37 newly found by M21 |
| Left over | 10 | Eight M21 fraction controls and the two M15 case proofs, A:645 and A:1895 at 3 |

This resolves the different denominators. M21 searched 59 requests, including three M17 already excluded, and omitted the two case proofs. It would be wrong to add eleven misses to 842 and 48. The ten residuals are a better test of a new integer rule than another run on all the previously easy cases.

### M22 and the next experiment

Prefer the fewest-resulting-rows pivot for a bounded trial, after the existing pair pass. Score retained rows and cross products, break ties by original order, and keep final-variable sharpening. At 500 combinations it finds 392 of 562 E requests, up from 329. One old completed miss becomes a stop at E:926. A:19033 illustrates why a cheap next step need not be cheap overall. A different valid vector also changes recorded evidence. Preserve any previously promised first certificate. Avoid a second attempt by default. Keep 500 for an external proposer and compare 200 if search is still replayed in the kernel.

I reproduced 381 and 392 hits at 200 and 500 respectively on E and 842 at either limit on the 900 value requests using the two equation rows. The following **additional experiment** substitutes the requested value directly before eliminating the remaining unknowns. For integer solutions, if the variable coefficients of a row have positive gcd d, then

```text
a · x + k ≤ 0    iff    (a/d) · x + ceil(k/d) ≤ 0.
```

The divided dot product is integral. Leave a constant row alone. A:10830 at 0 gives the simple obstruction that twice a sum must equal 7. Rounding both bounds forces that sum to be at least 4 and at most 3. Rounding a derived row can expose an obstruction invisible in every input row.

| When rows are tightened | A–C value exclusions, original order | E guard exclusions, fewest rows | E stops |
| --- | ---: | ---: | ---: |
| Never | 842 | 392 | 15 |
| Input only | 849 | 406 | 15 |
| Input and after each combination | **852** | **418** | 15 |

The three value requests that needed derived-row rounding were A:645 at 3, A:13958 at 0 and C:4679 at 3. All numbers in the table use final-stage detection, no witness hints, a cap of 500 rows and cumulative combinations, and exact integer arithmetic. The appendix checks row coefficients and constants, without tracking proof sizes or multiplier growth. The gains justify an isolated checker trial. They do not add an inference rule to the existing multiplier checker. A proof must explain each rounded row and its parents. Retain M16's raised lower bounds as a separate experiment.

**A cheaper independent improvement** is to notice a positive constant contradiction before the next pivot. Without any rounding this recovers E:690 and E:3288 before the budget stop. I separately checked these vectors against the original ordered guards.

| System | Nonnegative multipliers | Combinations to first observed contradiction |
| --- | --- | ---: |
| E:690 | `[0,2,4,0,0,4,0]` | 137 |
| E:3288 | `[0,0,0,2,0,6,4]` | 87 |

The earlier exit gives 394 E exclusions without rounding, 420 with repeated rounding, and 13 stops in both cases. Try this first as it can use the existing certificate. Check the whole vector, not merely the positive constant. Neither early exit nor pivot order justifies a stronger claim of exactness. Keep M18's distinction between a miss, absence of an applicable rule, and a complete listing. Keep M19's confirmation of one exclusion distinct from the table's actual selection.

## 3. Representation and clients

| Report | What the result buys | Decision |
| --- | --- | --- |
| REP12 | A fixed correspondence across all reached runs can account for choice-free calls shifting numbers. Literal following is a special case. | Support a separate, visibly labelled fallback with a printed correspondence. Try the stronger literal statement first. |
| REP13 | A bijection of roots transports a number search when the whole state, including the waiting term and typing context, moves with it. | Accept the proof pattern for reasoning about names. Keep the runtime representation. |
| REP14 | The original C6 basis can test replacement of a **closed piece** at any depth in the specified language. | Extend the documented context claim after landing. Keep the open-piece problem separate. |
| REP15 | Conditional demand can be proved at the map where the condition selects an arm. | Use this rule for an isolated conditional command trial after landing, with the name checks. |

**REP12.** The distinction between a fixed injection, order preservation and literal identity is important. Exchanging two live sites may preserve a bijection while losing order. Two mutually exclusive choices collapsed to one site may admit a pairing for each run and no single pairing for the program. Keep the fork, joined and split mutants. `follows_skipping` concerns the two model numberings. The link to actual lifted code is checked on eight examples. Require each future command to prove that link and preserve separate origin evidence. Do not relabel observed traces retrospectively.

**REP13.** A fixed client can reuse the result only with its own roots and typing context fixed. The sufficient condition over all alternatives may be too strong on unreachable code. Weakening it needs a reachability proof. Bijectively transporting the whole state differs from REP12's partial correspondence. Neither proves that a bounded solver classifies permuted columns identically. Do not infer representation independence for a complete solver pipeline from equality of search flags and node counts.

**REP14.** Substitution of named code reproduces a computation on each use. It does not justify replacing those uses by a single shared choice. The counterexample comparing the variable with a new coin under an enclosing shared binding explains why a piece with a free variable needs joint tests with its environment. Also keep the two changes of language distinct. REP14 extends the positions in REP5's original grammar. Landed REP9 extends the observers to include constructor demand. A theorem combining the two still needs a new proof. Neither result alone supplies a generated-context theorem.

**REP15.** A lifted arm may contain a literal while the source rereads an already decided shared value. Structural equality then asks for too much. At the selecting map both observations can agree without demanding the other arm. Require proof of the real equations at zero and successor, a comparison at every level and a separate check tying the theorem to the exact occurrence. The kernel can accept an interchangeable function where a source record must reject the wrong name. Leave nested conditionals and a pair match beside the conditional out of the first command.

## 4. Generation and the queue

**I25.** Preserving a binding and proving its properties once has the strongest measured performance case. The reported 38.7 s to 1.2 s on twelve shared bindings concerns a particular family. The full build was roughly unchanged. It also changes proof coverage. Four definitions gained 24 proofs, 61 key attempts still needed expansion, and the full-copy experiment used the old tactics in two test modules. Passing that copy is insufficient for adoption.

Proceed to a controlled integration comparison after landing. Require a full build with the candidate enabled everywhere. In P24Tests keep a fixture that reaches the fallback failure point and separately inject failure on the new successful path. In V26Keys inspect the bound origin to show two independent calls remain distinct. Review the two pin changes declaration by declaration. Include maximum heartbeat consumption when a refusal tries both paths. Keep registration unchanged. Compare against landed I26 on the same machine and revision before estimating joint gains.

**I28.** Prefer the closed-table argument to splitting a recursive function. Calls consume a path component, which supplies the induction measure even for self-reference. A Boolean data root witnesses flatness without `NatOnly`. The trial's 1,142 positive and 221 negative proofs cover 1,363 contexts. The 47 additional recursive positives establish one premise only. Distinguish proof, a counterexample path, unsupported shape and resource failure in both PairGen and GraphGen. Only a negative proof warrants a semantic rejection. Require matching statements, registration and rollback at both entry points. Measure the no-call kernel regression (211 vs 135 ms at 64 sites) before adding reusable declarations to every definition.

**I29.** Support an advisory integrator-owned text comparison at readiness against main and the queued predecessors. Comparing only with main missed every one of the six historical conflicts. The trial also explains why a local union merge can silently misorder a list which a GitHub-style merge flags. Keep existing author checks and regeneration after local merges. Run a text-only pilot on recorded inputs first. Never execute a candidate's own scripts in the coordinator's live checkout. A missing test import, a baseline fault and two incompatible but textually disjoint edits are outside this check. No live queue change or mixed landing is authorised here.

## 5. Dispatch and decisions

The [new briefs](TASK-LEAN-PARALLEL-501.md) use the inspected main and independent examples. Leave #524, #525 and all earlier CI repairs with their current owners. Avoid a second implementation of an in-flight command. Highest priorities are proof of the rounding rule, early contradiction detection, the constructor-demand bridge, and finding tests omitted from the aggregate build. Coordinate submissions and heavy measurements across streams.

Tim's later decisions include changing which solver replies are returned, admitting a new certificate language, changing proof generation and adopting a queue preflight. No new decision is needed for isolated experiments. Reconcile each report against the actual merged revision before changing shared design text or public guarantees.

## Appendix · reproduce the arithmetic comparison

Run the following with Node.js at the inspected main. It uses the landed M17 file only. For A–C it fixes the requested first unknown, adds nonnegativity for remaining unknowns and uses their original order. For E it scores the next row count, retaining the old order on ties. At the last pivot it keeps the sharpest upper and lower bounds. Modes 0, 1 and 2 respectively disable tightening, tighten inputs, or also tighten every combination. A contradiction requires a positive constant with every variable gone. The early option checks this after each completed pivot. This script computes outcomes, not proof objects. Its output includes the 48 residual keys for comparison with M21.

```js
// Run with Node.js from the repository root. Only the landed M17 file is needed.
const fs = require('node:fs')
function draw(seed, lo, hi, k, count,E=false) {
  let a = seed + 1, b = 1
  function random(l, h) {
    a = 40014 * a % 2147483563
    b = 40692 * b % 2147483399
    return l + (a - b + (a <= b ? 2147483562 : 0) - 1) % (h - l + 1)
  }
  return Array.from({length: count}, () => {
    const n = E?random(3,5):random(2,4), m = E?random(4,7):random(1,5)
    return Array.from({length: m}, () =>
      [...Array.from({length: n}, () => random(lo, hi)).reverse(), random(-k, k)]
    ).reverse()
  })
}
const sets = {E:draw(17,-2,2,3,10000,true),A: draw(7,-3,2,9,20000), B: draw(11,-1,1,9,20000),
              C: draw(13,-2,2,120,10000)}
const unit = (n,i) => Array.from({length:n}, (_,j) => +(i === j))
function rounded(gs, value, mode, fewest, cap, early) {
  const n = gs[0].length - (value === null ? 1 : 2)
  let rows = gs.map(r => (value === null ? r :
    [...r.slice(1,-1), r.at(-1) + value * r[0]]).map(BigInt))
  for (let i=0; i<n; i++) rows.push(unit(n+1,i).map(x => -BigInt(x)))
  function gcd(a,b) { return b ? gcd(b,a%b) : a }
  function tighten(r) {
    const d = r.slice(0,-1).reduce((a,b)=>gcd(a,b<0n ? -b : b),0n) || 1n
    const c = r.at(-1)
    return [...r.slice(0,-1).map(x=>x/d), c>0n ? (c+d-1n)/d : c/d]
  }
  if (mode) rows = rows.map(tighten)
  let work=0, left=Array.from({length:n},(_,i)=>i)
  while (left.length) {
    const score = j => {
      const p=rows.filter(r=>r[j]>0n).length, q=rows.filter(r=>r[j]<0n).length
      return rows.length-p-q+p*q
    }
    const j = fewest ? left.reduce((a,b)=>score(a)<=score(b)?a:b) : left[0]
    left=left.filter(i=>i!==j)
    const p=rows.filter(r=>r[j]>0n), q=rows.filter(r=>r[j]<0n)
    if(!left.length){
      for (const side of [p,q]) if(side.length) {
        const abs = x => x<0n ? -x : x
        const best = side.reduce((a,b)=>a[n]*abs(b[j])>=b[n]*abs(a[j]) ? a:b)
        side.splice(0,side.length,best)
      }
    }
    const z=rows.filter(r=>!r[j])
    work += p.length*q.length
    if (work>cap || z.length+p.length*q.length>cap) return 'stop'
    for (const a of p) for (const b of q) {
      const r=a.map((x,i)=>a[j]*b[i]-b[j]*x)
      z.push(mode===2 ? tighten(r) : r)
    }
    rows=z
    if(rows.some(r=>r.some(x=>x>1000000000n || x< -1000000000n))) return 'size'
    if ((early || !left.length) && rows.some(r=>r.at(-1)>0n && r.slice(0,-1).every(x=>!x))) return 'closed'
  }
  return 'unknown'
}
const input=fs.readFileSync('scripts/m17/outcomes.tsv','utf8').trim()
  .split('\n').map(s=>s.split('\t'))
for (const E of [false,true]) {
  const sample=input.filter(([id,v,t])=>E ? id[0]==='E' :
    v!=='any' && t!=='no result')
  for (const early of [false,true]) for (const mode of [0,1,2]) {
    const counts={}, open=[]
    for (const [id,v] of sample) {
      const gs=sets[id[0]][+id.slice(2)]
      const result=rounded(gs,E?null:+v,mode,E,500,early)
      counts[result]=(counts[result]||0)+1
      if(result==='unknown') open.push(id+'/'+v)
      if(early && mode===0 && result==='closed' &&
         rounded(gs,E?null:+v,mode,E,500,false)==='stop') console.log('early',id)
    }
    console.log(E?'E':'ABC',early,mode,counts)
    if(!E && !early && mode===2) console.log(open.join(' '))
  }
}
```
