# CA39D — Reusing a solved pair

[Brief #1762](https://github.com/trbarbour/cleap/pull/1762) · [Trace](../trace/CA39D.md) · [Sources](../../agda/clients/CA39D/)

## What can be carried across the handoff

For one fixed family, keep the **original two occurrences**, the packed block
and its count. An entry includes the equation that CA37G.meet-blocks produced
that answer for those occurrences. A ledger number alone cannot be used to
construct such an entry. Entries do not survive a change of family.

A one-bit example explains the distinction. A block shows both values and
has a second, hidden, unconstrained bit. Pairing it with the block for zero
or with the block for one gives one visible row either way. Intersect again
with the block for zero. The first packed result gives one and the second
gives nothing. A second occurrence of the block for zero does not hit the
entry for the first. Reversing the original two occurrences does hit.

[Store](../../agda/clients/CA39D/Store.agda) compares both orders. The
positive entries are kept newest first. Policy N disables retention and
uses the original client solve. B keeps the last eight positive pairs and
U keeps them all. Empty pairs and triples never enter the cache. These
policies keep the same logical credit charge on a hit so the comparison
changes only how an intersection is obtained. No saved work is spent on
later intersections.

[Ordinary](../../agda/clients/CA39D/Ordinary.agda) follows the waiting
and done clauses of CA35S with no probes. It uses the CA38R choice,
initial hints and steps. Theorem learned proves the same ledger update
for every question and all three policies. For a paid pair the number and
the entry come from the same solve. Other questions call learn unchanged.

[Direct](../../agda/clients/CA39D/Direct.agda) instantiates CA37G.Walk.
A single member carries its original position and evidence of its initial
packing. This remains true when regions change order. Intersections lose
their keys, even when they have the same image as an original member.
The private adaptation of CA37R.Parts uses region positions before
conversion to local blocks. It keeps the original order and budget.

[Right](../../agda/clients/CA39D/Right.agda) uses CA37G.as-shown,
CA27F.joint-exact and a common listing of visible tuples. For a reversed
hit it exchanges the two witnesses, which need not have the same hidden
names. Packed.correct-find compares the result with the joint of the
two **packed** single members. Supplies.more and how-many give the
same visible tuples and count after joining with any next block.
The comparison is extensional. No equality of internal names or
of the packed representations is required. The local proof covers the
reuse operation. The whole run and its cost are checked by experiment.

## Work at ample credit

For the 3,000 held-out families, the ordinary phase costs 84,209 solves
in every row. The table gives totals across requests, including entries
that are never read. The last two columns count actual repeated solves
of choices paid for in the first phase.

| Cap | Policy | Entries made | Evictions | Hits | New direct solves | Repeated pairs | Repeated triples |
| --- | --- | ---: | ---: | ---: | ---: | ---: | ---: |
| no | N | 0 | 0 | 0 | 72,058 | 27,879 | 17,357 |
| no | B | 49,908 | 26,125 | 10,044 | 62,014 | 17,835 | 17,357 |
| no | U | 49,908 | 0 | 24,646 | 47,412 | 3,233 | 17,357 |
| yes | N | 0 | 0 | 0 | 68,077 | 26,339 | 16,347 |
| yes | B | 49,908 | 26,125 | 9,528 | 58,549 | 16,811 | 16,347 |
| yes | U | 49,908 | 0 | 23,249 | 44,828 | 3,090 | 16,347 |

With U and no cap, 3,233 of the 27,879 repeated pairs remain. These are
empty and cannot produce a positive entry. None of the 17,357 repeated
triples is saved. U brings the total to 131,621, still above CA38R's
121,711 for direct counting at once. With containment, U makes 5,167
entries for 300 families and the walk does no work at all. For repeated
images it makes 6,833 entries and gets only 98 hits.

### Checking the compiled calls

In the generated Ordinary module, update passes one meet-blocks result
to save. In the positive case the same variable supplies both the
ledger number and the cached pair. In Direct, use calls meet-blocks on
a miss and returns the saved result on the other two branches.

A first driver with separate projections for the endpoints and step
count traversed the walk three times under coverage. The no-cache run
without a cap recorded 90,087 misses. Run.answer now destructures the
result in present. A separate coverage build recorded 30,029 misses and
42,029 deeper joins, matching the 72,058 steps exactly. With U, 23,364
forward and 1,282 reversed hits replace 24,646 of those misses. With
the cap the corresponding figures are 22,014 and 1,235. The sum of
all four branch counts matches the step count in each of the six runs.
See [hits.csv](../../agda/ca39d/hits.csv).

## Full workload

All 153,300 policy replies matched the model for the final endpoints,
ordinary and direct charges, insertions and evictions. The
[work table](../../agda/ca39d/work.csv) covers the 3,000 families,
seven further classes of 300 and ten individual loads. Each was checked
at credits 10, 20, 40, 80 and one million, with and without a cap,
under all three retention policies. Each sampled family counts once
per setting, including repeated images and empty blocks.

Across the 5,100 families with ample credit and no cap, all policies
pay for 304,287 ordinary choices. Of 98,772 direct steps, B saves
12,814 and U saves 33,089. B evicts 54,900 of 94,426 entries.
With the cap, 94,022 direct steps remain before reuse and the savings
are 12,214 and 31,435. For fifteen blocks with a shared image,
U saves all 105 pairs but leaves 32,647 direct solves, including 455
repeated triples. Empty intersections and deeper joins would require
different reuse rules.

## How to reproduce the work counts

Developed on #1761 (`ab819a023895d5cc5451345a831ba019b23b910b`).
Use Agda 2.8.0.2, cubical v0.9, GHC 9.12.4 and Python 3.12.
The driver uses CA38R's request format. A prints its original full
client-first reply. N, B and U print low, high, ordinary payments,
direct logical payments, insertions and evictions, in that order.
All four force the ordinary client to account for the same payments.

```sh
base=ab819a023895d5cc5451345a831ba019b23b910b
python3 agda/caf3/gate.py inventory --base "$base"
scripts/check-trace.sh
agda/caf2/run.sh roots $(cat agda/ca39d/roots.txt)
CLEAP_AGDA_BASE=$base agda/scripts/check.sh
cd agda
for root in $(cat ca39d/roots.txt); do agda -W error "$root" || exit 1; done
agda -W error test/refused/CA39D/Key.agda
cd ca39d
out=$(mktemp -d)
agda --compile --ghc-dont-call-ghc --compile-dir="$out" Main.agda
(cd "$out" && ghc -O -rtsopts -Werror -i. -main-is MAlonzo.Code.Main --make MAlonzo/Code/Main.hs -o Main)
python3 run.py "$out/Main" > "$out/work.csv"
python3 measure.py "$out/Main" > "$out/raw.csv"
cov=$(mktemp -d)
cp -a "$out/." "$cov/"
sed -i '1i{-# OPTIONS_GHC -fhpc #-}' "$cov/MAlonzo/Code/CA39D/Direct.hs"
(cd "$cov" && ghc -O -rtsopts -Werror -i. -main-is MAlonzo.Code.Main --make MAlonzo/Code/Main.hs -o Covered)
python3 hits.py "$cov/Covered" > "$cov/hits.csv"
```

For each family the account reads the paid choices in chronological
order from A, checks the result against the row model and starts
CA37G's independent walk at the handoff. Its list of direct choices
identifies cross-phase repeats. Intersecting these with the retained
positive occurrences gives the modelled hits in work.csv. The table
counts cache entries constructed, not forced nodes of a lazy block.
The coverage run checks demand separately on the 3,000 families.
The executable comparison relies on the reader, compiler and model.

The core roots and driver checked. The dependency graphs did not
import Agda.Builtin.Strict. A wrong occurrence key failed with
`nothing != just 1 of type Maybe Nat` after its neighbour passed.
Changing the continuation count in a disposable copy from 1 to 2 gave
UnequalTerms. Inventory and trace passed. The roots wrapper and full
check require Nix, unavailable here. CI must supply those verdicts.

## Whole-process results

[Raw samples](../../agda/ca39d/raw.csv) · [All medians, ranges and live samples](../../agda/ca39d/summary.csv)

For timing, CA38R's batches take the first 100 requests per class at
credit 40 and one million, plus five repetitions per individual load at
one million. Normal GHC optimisation, one warm-up per policy and seven
rotating rounds in fresh processes. This includes reading, setup,
ordinary counting and printing all six fields. Every completed process
was checked on the common four fields against another policy where
available. A separate eighth round with `-G1 -A64k -S` samples live data
at frequent full collections, recording the largest and last sample.
The limits are 10 seconds ordinarily and 60 for live data. A timeout
ends that policy's series for the batch. No other local study was timed
or built concurrently. Empty startup took 3.55 ms (2.56–5.49), allocating
72,520 bytes.

| First 100 requests at ample credit | Cap | Policy | Median ms (range) | Allocated MB | Peak live bytes |
| --- | --- | --- | ---: | ---: | ---: |
| Held out | off | N | 233 (180–310) | 317.01 | 338,376 |
| Held out | off | B | 265 (232–316) | 299.86 | 345,856 |
| Held out | off | U | 226 (198–243) | 266.43 | 358,168 |
| Held out | on | N | 264 (195–396) | 314.23 | 339,672 |
| Held out | on | B | 243 (184–337) | 297.28 | 356,248 |
| Held out | on | U | 197 (149–279) | 264.88 | 360,088 |
| Visible regions | on | N | 3,096 (2,856–4,027) | 2,297.99 | 1,889,344 |
| Visible regions | on | B | 3,562 (2,963–3,970) | 2,297.44 | 1,889,960 |
| Visible regions | on | U | 3,370 (3,138–3,974) | 2,285.99 | 1,889,472 |
| Hidden regions | on | N | 4,230 (3,496–4,528) | 8,247.64 | 1,219,776 |
| Hidden regions | on | B | 4,712 (3,926–5,193) | 8,234.92 | 1,397,200 |
| Hidden regions | on | U | 4,980 (3,824–6,231) | 8,225.41 | 1,397,200 |

All displayed batches ended with 44,816 bytes live. On the capped
held-out batch U saves about 49 MB of allocation and costs about 20 kB
of peak live data. In both regional classes it saves under 1% of
allocation and the median time increases. The timing ranges overlap.
Retain the option for measurements on workloads with substantial
pair replay. These samples do not support a general default.

Twelve series hit the 10 s limit on warm-up. These were the 100
separate regions behind hidden names at credit 40 and the five
15-block requests at ample credit, each with all three policies and
both cap settings. There is no timing or peak-live comparison for
these cells. The independent correctness run includes them. For
five capped eleven-block requests the peaks were 11.49, 11.73 and
11.82 MB for N, B and U respectively. The final sample for each was
44,816 bytes.
