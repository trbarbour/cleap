# CA39K — Read a single queue on final publication

[Trace](../trace/CA39K.md) · [Code](../../agda/clients/CA39K) · [Experiments](../../agda/ca39k)

Base `ab819a023895d5cc5451345a831ba019b23b910b` from #1761.
The change is private. A final read helped at low credit even with
the cap, but often added no information. Keep it optional.

## Guarantee

Run CA38L unchanged, including the initial look, all intermediate
intersections and the last ordinary look. Only if the published
interval is still open and there is exactly one queue, intersect it
with CA38L's current sum-limits. The latter already incorporates
the client's best limits. Empty and multiple queues take the old
publication. No extra solves or changes to the continuation are needed.

Final.finish computes the extra display. Right.within and safe use
CA37S's intersection lemmas. End.result returns the original carrying
state by construction. For every state the displayed interval refines
the ordinary publication, hence every interval that enclosed it.
End.around takes the two enclosures at the same state as explicit
premises. For a run from proved zeros, instantiate x with
`grants gs (begin-carrying how pace zs b)` and u with the union size.
The first premise is CA38L.Blocks.published-around projected by
Holds.it-is. The second is CA38L.Simpler.Around.sum-right projected
by Around-it.its, with the same zeros and their soundness proof.
Those results require lawful forcing and a listing of the union.
They cover arbitrary grants, look choices, pacing, probe budget and
supported policy parameters. The substitution here is on paper.
A direct application to the expanded run was still checking after ten
minutes locally. The checked pointwise theorem avoids expanding any run.
There is no claim that a
queue by itself remembers every earlier intersection.

With three equal blocks on zero positions and one credit, [1,3]
becomes [1,2]. Capping at one removes the gain. Unchanged.agda
rejects equality of the upper bounds. On CA38L's five blocks, grants
of two then one leave the latest reading at [7,8] but the intersection
stays [8,8]. This is the passing neighbour.

## Same work and different final intervals

The two private modes 1 and 5 use carried glances and the same pace.
The generated CA39K.Program publication calls CA39K.Final only on
true and the empty remaining grant list. The sum is a lazy argument.
Full replies expose every own reading, publication, probe count,
credit left, final queues and ordered paid list. The comparison checks
all earlier replies, final own reading and work for equality. It
reconstructs the ordinary intersections and the extra one from the
queue endpoints separately. For looks after each solve it also uses
CA38L's independent account. The cap in the comparison clips both
upper bounds to the number of visible valuations after publication.
It does not change the search or pay for another read.

[work.csv](../../agda/ca39k/work.csv) uses CA38L's 6,638 representatives
of five blocks on three bits, 8,197 other families and 1,500 two-sided
families. Each representative counts once per configuration. Keep the
same draw order and seeds, with ample credit and probes or random
credit below that allowance and 1–8 probes. Poll every solve, every
fourth or only at the end. F and S combine the client with rotation
and smallest first respectively. A and B run the corresponding regions
alone. These are paired runs, so repeated schedules count separately.

| Credit and engine | Pairs | Open with one queue | Improved | Improved with cap | Total capped width before → after |
| --- | ---: | ---: | ---: | ---: | ---: |
| Ample, all | 196,020 | 8,382 | 0 | 0 | 24,375 → 24,375 |
| Cut, F | 49,005 | 12,300 | 6,525 | 4,284 | 62,436 → 51,621 |
| Cut, S | 49,005 | 12,300 | 6,525 | 4,284 | 62,436 → 51,621 |
| Cut, A | 49,005 | 24,093 | 0 | 0 | 149,631 → 149,631 |
| Cut, B | 49,005 | 24,093 | 0 | 0 | 150,165 → 150,165 |

Thus 13,050 of 392,040 comparisons improved and 8,568 still improved
under the cap. Open single queues count opportunities, not evaluated
thunks. In the two policies with a client, 5,775 of 12,300 such
opportunities per policy gave no improvement at cut credit.

[large.csv](../../agda/ca39k/large.csv) covers the forty planes with
one region, rotation and ample probes. Both polling schedules enclose
the known union 4,078 throughout. At 16 paid solves [3328,10240]
becomes [3376,9984], reducing capped width from 768 to 720. At
320 solves [3376,7520] becomes [3376,7408]. Both then have capped
width 720. Among these eight credit levels only 16 gains after clipping.

## Checks and reproduction

The core checked with fatal warnings and no Agda.Builtin.Strict.
Only CA38L.Program imported it in the support graph. Unchanged passed
the five-block case and failed on the three-block one with UnequalTerms,
2 != 3 of type Nat. Breaking improved in a copy failed the same way.
Inventory and trace passed. The Nix wrappers need a CI verdict.

From the root with out set to an absolute scratch directory, Agda
2.8.0.2, Cubical 0.9 and GHC 9.12.4.

```sh
base=ab819a023895d5cc5451345a831ba019b23b910b
(cd agda && agda -W error clients/CA39K/Controls.agda)
(cd agda && agda -W error test/refused/CA39K/Unchanged.agda)
(cd agda/ca39k && agda --compile --compile-dir="$out" --ghc-flag=-O --ghc-flag=-rtsopts Main.agda)
python3 agda/ca39k/run.py "$out/Main" > "$out/work.csv"
python3 agda/ca39k/large.py "$out/Main" work > "$out/large.csv"
python3 agda/ca39k/large.py "$out/Main" time > "$out/raw.csv"
python3 agda/caf3/gate.py inventory --base "$base"
scripts/check-trace.sh
agda/caf2/run.sh roots $(cat agda/ca39k/roots.txt)
CLEAP_AGDA_BASE=$base agda/scripts/check.sh
```

## Cost of publication

[Raw samples](../../agda/ca39k/raw.csv) · [Summary](../../agda/ca39k/summary.csv)

Time one forty-plane request in a fresh optimised process, with just
the short reply demanded in each mode. Printing the full queues in
both cases would force the very information the first mode avoids.
After warm-up, alternate which runs first over seven rounds. Empty
startup took 2.10 ms (1.85–3.78) and allocated 72,520 bytes. The
separate live run uses `-G1 -A64k -F0.1 -S`. The largest full-collection
sample is below. Each request ended at 44,816 live bytes. No process
reached the 10 s ordinary or 60 s live limit.

| Credit | Poll | Final read | Median ms (range) | Allocated MB | Peak live bytes |
| ---: | --- | --- | ---: | ---: | ---: |
| 16 | 16 | no | 10.5 (9.2–14.0) | 8.40 | 378,160 |
| 16 | 16 | yes | 48.1 (45.8–61.5) | 12.07 | 747,928 |
| 80 | 16 | no | 27.3 (19.3–46.0) | 17.16 | 488,592 |
| 80 | 16 | yes | 74.9 (57.6–144.4) | 21.06 | 830,784 |
| 320 | 16 | no | 85.3 (62.9–93.4) | 52.19 | 608,928 |
| 320 | 16 | yes | 121.5 (97.7–164.6) | 57.37 | 941,928 |
| 320 | Last | no | 75.8 (65.7–86.9) | 52.03 | 512,392 |
| 320 | Last | yes | 113.6 (103.6–466.3) | 57.21 | 871,912 |

CA37S.Queues.sum-of needs just one addition for a singleton. Its
argument is lazy. Asking for the endpoints can force computation the
ordinary publication leaves unevaluated. No additional intersection
credit is charged. The display still costs 3.67–5.18 MB more allocation
and 36–48 ms extra at the median. With the cap available and only
upper-bound improvement expected, omit this read.
