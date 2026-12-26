# Report: step CA21K (CA19F's quick report, made once)

26 December 2026 · Claude for Timothy Barbour · Brief [CA21K](../TASK-AGDA-CA21.md#ca21k) · Builds on [CA19F](REPORT-CA19F.md) and [CA20H](REPORT-CA20H.md) · Trace [`doc/trace/CA21K.md`](../trace/CA21K.md) · Base `c48309a1`, with CA15E as it was before CA20H · Sources [`agda/clients/CA21K/`](../../agda/clients/CA21K), [`agda/test/refused/CA21K/`](../../agda/test/refused/CA21K), [`agda/ca21k/`](../../agda/ca21k)

## 1. Answer

**CA19F's quick report can be made once, whatever is asked of it, and no result changes.** `quick` gives the answers and what is known of the status. It names its pruned search in both parts, so the compiled program searches again if both are used. `quick-once` gives the search to a function that takes the result apart once. For every offer, both parts are equal to CA19F's, by computation.

**The gain needs CA20H's repair too.** With the older CA15E, one report still searches once for each of its own parts. With the repair, a payment's answers and status together take one search instead of two, and 207 ms instead of 271.

**One match isn't enough on the ordinary route.** There the match alone still searched twice: Agda wrote the call out, with the search in both parts again. A helper around the function keeps the call whole, as in CA20H. I found this by counting. No proof can see it.

**I recommend this repair for CA19F** (section 5). It is tried on a copy, where CA19F's theorems and closed cases still pass. CA19F itself is unchanged here.

## 2. What is proved

For every offer, supply, environment, budget and fuel:

| Statement | Name |
| --- | --- |
| The result on each route is CA19F's | `Right.same-quick`, by `refl` |
| Both parts together, and what is told of the status | `same-ask`, `same-told` |
| So the answers are the reference's, in order | `answers-once` |
| And a status that is named is the reference's | `told-once` |

The control that makes two reports, `quick-twice`, is equal as well (`same-twice`). So Agda's proofs can't tell a good version from a bad one here, and only the counts do.

Two wrong versions are refused, each beside an accepted twin. `SkippedForgotten` takes the report apart once and doesn't ask whether the skipped subtrees had enough fuel. `FallbackForgotten` drops the status on the ordinary route.

## 3. Counts

GHC's counters (`-fhpc`), with a process for each request. The three versions are built on copies: CA15E before CA20H, with CA20H's repair, and with the proposed change of CA19F as well.

**Reports**, or on the ordinary route the calls of the search. This is demanded, and is the same in all three versions:

| Asked for | One report | Two reports (control) |
| --- | ---: | ---: |
| Answers, or status | 1 | 1 |
| Both, in either order | **1** | 2 |
| Ordinary route, answers, or status | 59,902 | 59,902 |
| Ordinary route, both, in either order | **59,902** | 119,804 |

The first two lines hold for five requests: a payment, one that is cut, one refuted at the root, a dependent draw and one with an unknown status.

**Calls of the search inside**, for answers, status and both. These are observed and not demanded:

| Request | Version | CA19F's `quick` | One report | One report, without the helper |
| --- | --- | ---: | ---: | ---: |
| Payment | before CA20H | 2,629, 5,256, 7,885 | 2,629, 5,256, 7,883 | the same |
| | with CA20H | 2,629, 2,629, 5,258 | 2,629, 2,629, **2,629** | the same |
| | with the proposal | 2,629, 2,629, **2,629** | 2,629, 2,629, 2,629 | the same |
| Ordinary route | before, or with CA20H | 59,902, 59,902, 119,804 | 59,902, 59,902, **59,902** | 59,902, 59,902, **119,804** |
| | with the proposal | 59,902, 59,902, **59,902** | 59,902, 59,902, 59,902 | 59,902, 59,902, 119,804 |

- **Before CA20H the replacement saves almost nothing on the hinted route**: one search refers to the report's root, and all the others remain. A test of the total alone would have called it useless.
- **The complete route** (`whole`, with the status settled) names its report once already. It needs only CA20H: 2,629 calls for both, instead of 7,883.

## 4. Times

An Intel Xeon at 2.30 GHz, nothing else running, normal optimisation, one warm-up and seven interleaved rounds. Each output was compared, and no run was stopped. The numbers are median milliseconds, with the range, for the whole process. Live memory is the largest that a frequent collector found, from one run of its own.

| Request, answers and status together | Before CA20H, `quick` | One report | With CA20H, `quick` | One report |
| --- | ---: | ---: | ---: | ---: |
| Payment | 299 (296 to 303) | 290 (287 to 330) | 271 (268 to 273) | **207** (205 to 209) |
| Payment, cut | 88 (85 to 88) | 80 (78 to 81) | 105 (102 to 106) | **55** (55 to 59) |
| Dependent draw | 51 (49 to 66) | 42 (40 to 54) | 47 (45 to 49) | **29** (29 to 31) |
| Status not known | 40 (39 to 44) | 37 (35 to 37) | 46 (44 to 46) | **25** (24 to 35) |
| Refuted at the root | 6.8 (6.6 to 8.3) | 5.5 (5.1 to 5.7) | 6.9 (6.6 to 7.3) | 5.6 (5.1 to 6.1) |
| Ordinary route | 226 (221 to 232) | **64** (63 to 65) | 223 (212 to 228) | **65** (63 to 66) |

- **Asked for one part alone, the two are equally fast** within the spread.
- **On the ordinary route the memory matters more.** With two searches the tree is kept for the second: 97.9 MB live, against 0.10. Collecting it again and again is the likely reason why two searches take more than three times as long as one.
- **CA20H's repair has a price that its report doesn't mention, because it only counted.** For the answers alone it saves no search, and the kept report holds more: 72 ms instead of 61 for the payment, and 5.0 MB live instead of 0.15. This is so for CA19F's `quick` and for the replacement. When the status is asked for too, the repair and the replacement together win by a third.

## 5. The smallest repair of CA19F

Only the two clauses of `Package.quick` change, and one import is added:

```agda
quick (hints-for n P) T = from-report (size (keys-of P)) (key (keys-of P)) (report-at n P)
  where
  from-report : (u : Nat) (key : Unknown u → ID) → Report u (Nat × Nat) → List (Nat × Nat) × Told
  from-report u key (report xs w us _ _) = xs , tells w (all-ample u key k us)
quick plain        T = once from-outcome (search m [] T)
  where
  from-outcome : Outcome (Nat × Nat) → List (Nat × Nat) × Told
  from-outcome (outcome xs s) = xs , it-is s
  once : (Outcome (Nat × Nat) → List (Nat × Nat) × Told) → Outcome (Nat × Nat) → List (Nat × Nat) × Told
  once f o = f o
```

With it CA19F's `quick` makes one report in every case above. `CA19F.Right` and `CA19F.Controls` are accepted without a change, and all 63,300 requests give the same outputs. The hinted route needs no helper with this Agda. If the change is made, I would put `once` around both, because the rule by which Agda writes such calls out isn't known.

## 6. What was checked

- **Outputs before counts.** 2,532 queries, 63,300 requests, in each of the three versions, with five ways and five demands. They are compared with CA18B's account in Python, which has its own search and solver. The queries are written in the runner once more. Of the hinted ones, 719 are exhausted, 926 cut and 239 unknown. Another 648 take the ordinary route.
- **The control fails as it must.** The runner demands two reports from `quick-twice`.
- **The check doesn't need the old defect.** It makes each version from whichever text the tree has.

## 7. Limits

- **CA19F's shape of query only.**
- **The counts belong to this Agda.** Repeat them after an upgrade.
- **The counted programs are built with `-fhpc`,** which may keep GHC from sharing work that it would share otherwise. The times and the memory are of programs built without it, and agree with the counts.
- **CA20F isn't in the base,** so the solver has CA19F's longer list of keys.

## 8. Reproducing this

- `nix-shell agda/toolchain.nix --run 'python3 agda/ca21k/run.py check'`, about six minutes, most of it for three builds.
- `nix-shell agda/toolchain.nix --run 'python3 agda/ca21k/run.py measure 7 <raw.csv>'`, on an idle machine. The samples are in `agda/ca21k/raw.csv`, the summary in `measured.txt`.
- `agda/caf2/run.sh roots $(cat agda/ca21k/roots.txt)`: exit 0.
- `python3 agda/caf3/gate.py inventory --base c48309a1`: passed.
- **Rechecked on main at `718ec4e7`**, which has CA20H's repair: `run.py check` passes there, and every count above is the same, also the observed ones. In that tree the version `after` is the landed text, and `before` is made by undoing the repair. The times are of versions made from `c48309a1`.
- `agda/scripts/check.sh`, all eight parts, runs in CI and is what this step lands on. I didn't run the whole of it here.
- Agda 2.8.0.2 from `agda/toolchain.nix`, unchanged. Trusted: Agda, GHC, its counters, and the runner's account in Python.
