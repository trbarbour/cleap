# CA39H — Retaining observations inside a direct turn

[Brief #1762](https://github.com/trbarbour/cleap/pull/1762) · [Trace](../trace/CA39H.md) · [Sources](../../agda/clients/CA39H/)

## Result

**Every subdivision of a turn preserves or improves both endpoints and
pays for at most as many intersections.** The total grants are equal.
The result holds for the actual CA37G block walk with any valid starting
interval, including an upper bound already cut to the size of the universe.
It concerns a single direct count. It makes no comparison between different
total grants or between regions competing for unused credit.

[Plan](../../agda/clients/CA39H/Plan.agda) records nonempty lists of grants.
A fixed schedule reads after each stride, a geometric one after grants of
1, 2, 4, 8 and so on. The final grant is truncated. Right.same-credit proves
the credit identity. A measured read is a call to look at the end of a
grant. The shared opening read is excluded. A closed state needs no further
read. An open state with zero credit has one final read, like turn 0.

## Why a subdivision works

Compare.split compares two successive grants with one grant of their sum.
CA37G.Turns.in-parts proves equality of the work and of the counts when
neither turn stops early. The final look intersects the bounds from that
same work with the previous limits. The first look has already tightened
those limits. If it closed them, the second turn does nothing, whereas the
single turn could have paid for more solves.

Compare.chain composes the two cases of CA38D.Fewer.Ahead. Induction on
the grants in divided now gives either the same work with tighter limits
and equal payment, or a closed state with no greater payment. The latter
alone says nothing about the endpoints of an arbitrary solver.
Right.better uses CA37G.OfBlocks.around on both executions with the same
listing of the union. Since a closed safe interval contains exactly its
true count, it lies in the interval from the single turn. Compare.observed
allows the implementation to stop examining the schedule at closure.

## Four blocks

On CA38R.Controls.worse-later, a single turn reads 5–7 after eight solves
and 4–6 after nine. These are separate runs. In one run with nine credits,
an intermediate observation can retain the lower bound of five.

| Schedule | Interval | Solves | Empty | Reads |
| --- | --- | ---: | ---: | ---: |
| Boundary only | 4–6 | 9 | 2 | 1 |
| Every solve | 5–6 | 9 | 2 | 9 |
| Doubling | 5–6 | 9 | 2 | 4 |
| Stride four | 5–6 | 9 | 2 | 3 |
| Stride sixteen | 4–6 | 9 | 2 | 1 |

The doubling schedule reads at 1, 3, 7 and 9. It need not read at exactly
eight. With eleven credits, reading after each solve closes at six on the
tenth solve.

## Comparison with the row model

The compiled executable matched CA37G's independent stack model in
350,000 comparisons. The [table](../../agda/ca39h/work.csv) records
8,000 small families, 1,500 held-out families and 500 with repeated
images and an empty block. The seven credits are 0, 1, 8, 9, 16, 40 and
100,000. Each class uses all five schedules. The check compares both
endpoints, payments, empty intersections and reads, checks the independently
computed union, and checks interval inclusion and payment against the
boundary schedule. The new sample uses CA37G's generators. The draws for
the repeated blocks start with their own seed 3701.

| Credit | Schedule | Reads | Solves | Tighter families | Families paying less |
| ---: | --- | ---: | ---: | ---: | ---: |
| 9 | Boundary | 9,941 | 60,223 | 0 | 0 |
| 9 | Every solve | 60,150 | 60,150 | 21 | 70 |
| 9 | Doubling | 30,776 | 60,185 | 21 | 36 |
| 9 | Stride four | 19,563 | 60,196 | 21 | 27 |
| 9 | Stride sixteen | 9,941 | 60,223 | 0 | 0 |
| 40 | Boundary | 9,941 | 107,210 | 0 | 0 |
| 40 | Every solve | 107,125 | 107,125 | 16 | 82 |
| 40 | Doubling | 33,830 | 107,172 | 15 | 36 |
| 40 | Stride four | 29,962 | 107,183 | 15 | 27 |
| 40 | Stride sixteen | 12,915 | 107,210 | 15 | 0 |

With ample credit all schedules return the exact number. Every-solve
monitoring saved 89 solves across 85 families out of 132,691 baseline
solves, while the number of reads rose from 9,941 to 132,602. The
generated Plan module branches on closure before the grant and calls
the original Walk.go once per executed grant. The recursive branch passes
that single result into observe. Program.result deconstructs the returned
state and read count together.

## Reproduction

Base #1761, `ab819a023895d5cc5451345a831ba019b23b910b`. Use Agda
2.8.0.2 with the project libraries, GHC 9.12.4 and Python 3.12.
After the letter T (boundary), F (fixed) or G (doubling), give the
initial stride less one, credit, and CA30R's family encoding.
T ignores the stride. The output gives low, high, paid, empty and reads.

```sh
base=ab819a023895d5cc5451345a831ba019b23b910b
python3 agda/caf3/gate.py inventory --base "$base"
scripts/check-trace.sh
agda/caf2/run.sh roots $(cat agda/ca39h/roots.txt)
CLEAP_AGDA_BASE=$base agda/scripts/check.sh
cd agda
for f in $(cat ca39h/roots.txt); do agda -W error "$f" || exit 1; done
agda -W error test/refused/CA39H/Same.agda
cd ca39h
out=$(mktemp -d)
agda --compile --ghc-dont-call-ghc --compile-dir="$out" Main.agda
(cd "$out" && ghc -O -rtsopts -Werror -i. -main-is MAlonzo.Code.Main --make MAlonzo/Code/Main.hs -o Main)
python3 run.py "$out/Main" > "$out/work.csv"
python3 measure.py "$out/Main" > "$out/raw.csv"
```

The four roots and driver checked. Their inspected graphs had no
Agda.Builtin.Strict. The negative control passed at eight and failed
with `4 != 5 of type Nat` at nine. Replacing the monitored lower bound
of five by four in a disposable control also failed with UnequalTerms.
Inventory and trace passed. The roots wrapper and full audit require
Nix and are left to CI. The experiments trust the parser, compiler
and Python stack model.

## Whole-process measurements

[All runs](../../agda/ca39h/raw.csv) · [Medians, ranges and live samples](../../agda/ca39h/summary.csv)

An empty process took 8.12 ms (3.01–19.83), allocating 72,520 bytes.
The following are complete batches, including startup, input and
output, at normal optimisation. Each batch has one warm-up per policy
and seven rounds with rotated order. A separate eighth round uses
`-G1 -A64k -F0.1 -S` for frequent full collections, taking the largest
and the last live samples. No process hit the 10 s ordinary or 60 s
live-data limit. No other local study ran during these measurements.

| Batch | Policy | Solves | Reads | Median ms (range) | Allocated MB | Peak live MB |
| --- | --- | ---: | ---: | ---: | ---: | ---: |
| 100 held out, credit 40 | Boundary | 3,125 | 100 | 49 (44–67) | 114.30 | 0.144 |
| Same | Each | 3,125 | 3,125 | 51 (39–83) | 116.40 | 0.126 |
| Same | Doubling | 3,125 | 550 | 50 (44–177) | 114.62 | 0.133 |
| 5 × twelve rings | Boundary | 5,940 | 5 | 129 (111–230) | 325.99 | 0.458 |
| Same | Stride 16 | 5,940 | 375 | 123 (88–388) | 326.53 | 0.233 |
| 5 × eleven overlapping blocks | Boundary | 10,180 | 5 | 1,381 (1,030–1,707) | 2,627.39 | 11.706 |
| Same | Doubling | 10,180 | 55 | 1,187 (829–1,500) | 2,627.46 | 6.202 |
| Same | Stride 16 | 10,180 | 640 | 863 (803–1,244) | 2,628.33 | 0.467 |
| Same | Stride 4 | 10,180 | 2,545 | 845 (651–1,302) | 2,631.17 | 0.410 |
| Same | Each | 10,180 | 10,180 | 864 (736–1,137) | 2,642.85 | 0.407 |

On the overlapping family the change in live data repeats at seven
and nine blocks. For nine the boundary peak was 2.22 MB, versus
0.27 MB at stride 16. All five eleven-block runs ended at 44,816
live bytes. This is consistent with observations forcing a pending
computation earlier. It does not identify which closures survive.
The extra reads add allocation and can reduce peak residency even
when they save no solves. For a long overlapping count with memory
pressure I would try stride 16. The broad timing ranges give little
reason to choose a universal fastest stride.
