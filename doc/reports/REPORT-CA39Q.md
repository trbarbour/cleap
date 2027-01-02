# CA39Q — Refuse by the minimum, keep the selected route

[Brief](../TASK-AGDA-CA39.md#after-landing) · [Trace](../trace/CA39Q.md) · [Core](../../agda/clients/CA39Q/) · [Measurements](../../agda/ca39q/)

## Decision

Use CA37Q.wide first. It can preserve a written guard even when another
guard describes the same answers. Only after it returns no-route do
we ask CA39B.early. On a miss, inspect the first three cells of the
deletion list of CA39A.minimum. If a third exists, refuse. Otherwise
use CA38B.quick-two unchanged. The minimum supplies a threshold test.
Its own deletion order and names never choose the search.

In Caller.fits a successful Double gives a Guarded-by-two via
CA38B.Rows.both-guard. CA39A.Two.necessary bounds the minimum by two.
Thus a third deletion contradicts any success of find-two. The
quick-two-is equation transports this to the actual fast selector.
Caller.same-counted proves equality even on conditions for which
the earlier priority stage would succeed. Caller.same uses
CA39B.Caller.same to keep the cheaper sufficient rejection in front.

Caller.preferred identifies the result with the first element of
CA39C.Order.routes including both pairs and the full list of names.
At bound two the two tied routes in CA39C.Controls.needs-two start
with (1,1) and end with (2,0) or (2,1). The latter fails the equality
test even though it is a valid route. At bound three, y = 1 needs
five guards. The early test misses this case and the threshold refuses.

Caller.preserved lifts the equality through the actual CA38Q picker,
for all requests, bounds, targets, fuels, budgets, assignments and
supplies. On a names or one-guard route the old continuation is
used directly. On the remaining branch congruence replaces the
selector argument. This gives equality of the whole reply, including
refusal, order, multiplicity and cut status. It requires no
assumption that two different routes have equal finite-fuel replies.

## Executable comparison

The generated caller invokes wide, early, the guards projection of
minimum and quick-two. The pattern match in too-many inspects up to
three list constructors. Producing even the first constructor can
require scanning a large part of the triangle. This is no constant
bound on work.

[Counts](../../agda/ca39q/work.csv) come from running seven commands
for each request. Lowercase g, r, s are the original CA38Q program's
route and two full replies (by target, by length). Uppercase G, R, S
do the same with the new caller. T prints the standalone threshold.
The six caller commands share budget and fuel for each input, with
all-on and the empty supply for the executable. Both route strings
must match and the four replies must agree exactly.

| Sample | Names | One guard | Two | Early refusals | Further refusals | Exhausted | Cut |
| --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| 3,000 small | 1,724 | 1,001 | 162 | 9 | 104 | 1,454 | 1,433 |
| 180 CA38Q | 13 | 11 | 120 | 10 | 26 | 130 | 14 |
| 42 additional | 8 | 8 | 14 | 4 | 8 | 25 | 5 |

All 22,554 replies passed. Sample one uses seed 39017 and bounds
zero through four. Sample two includes the entire landed comparison.
Sample three uses the nine CA39B cases at each of 10, 20, 30 and 40
and six fuel levels for the same two-guard request at bound 12.
Refusal counts classify by the Python model of early, independently
of the timing runs.

The Python account in study.py enumerates the first forced yes of
the second draw, including no forced yes. For each such choice it keeps
every required positive stop before it and the terminal answer of
each active row. It discards candidates missing a wanted point and
takes the least number of extras. Empty demand costs one. Through
bound four the result also agrees with exhaustive enumeration of
nameable masks and CA38B's independent route calculation. The
triples model checks exact rows on exhaustion and ordered inclusion
on cuts. The stronger comparison for cuts is against the actual
original reply, with the general equality proved above.

## Full cost

[Raw measurements](../../agda/ca39q/raw.csv) · [Summary and live samples](../../agda/ca39q/summary.csv).
Both columns time complete replies with the by-target rule, including
selection, any search and printing. Each run reads one batch. Times are
median ms with ranges, allocation in decimal MB. Startup alone took
3.96 ms (2.40–6.29) and allocated 72,520 bytes. No timeout occurred.

| Batch | Original r | New R | MB r / R |
| --- | ---: | ---: | ---: |
| y = 1, b = 40 | 3,859 (3,272–5,176) | 22 (17–39) | 8,605.62 / 20.09 |
| Also exclude x = 1 | 4,796 (4,103–4,963) | 29 (15–41) | 8,801.23 / 20.73 |
| Two early pairs, b = 40 | 177 (154–214) | 185 (169–265) | 226.28 / 252.79 |
| Two late pairs, b = 40 | 253 (197–304) | 248 (182–340) | 228.24 / 254.63 |
| Six fuel levels, b = 12 | 14 (9–25) | 10 (9–30) | 12.22 / 14.43 |
| CA38Q earlier, 15 | 559 (394–1,723) | 573 (424–1,309) | 1,411.51 / 1,411.51 |
| CA38Q little fuel, 15 | 879 (729–1,069) | 973 (836–1,123) | 1,708.74 / 1,717.78 |
| CA38Q y conditions, 15 | 2,327 (2,040–2,590) | 40 (34–86) | 5,421.58 / 45.61 |
| CA38Q three pairs, 15 | 16 (12–41) | 38 (34–64) | 10.42 / 44.91 |

The first slow failure triggers CA39B. Excluding x = 1 removes its
depth-zero witness. The second therefore isolates a win requiring
the minimum test. Sampled peak live data there went from 101,336 to
101,496 bytes despite the much lower allocation. Both little-fuel
batches peaked at 1,655,408 bytes. The last sample in every nonempty
batch was 44,816 bytes.

Checking the minimum helps when many unwanted pairs make rejection
expensive. It adds work on two-guard success and can cost more than
trying the few unwanted pairs directly. Even a refusal can lose,
as in the three-pair batch. Keep this as an option for slow failures.
No default changes.

## Reproduce and check

Developed from #1803 with Agda 2.8.0.2, Cubical 0.9, GHC 9.12.4 and
Python 3.12. Run the refusal separately and expect UnequalTerms.

```sh
base=fcce0ec7208645f6bdae7265abb31bf7f355acda
python3 agda/caf3/gate.py inventory --base "$base"
scripts/check-trace.sh
agda/caf2/run.sh roots $(cat agda/ca39q/roots.txt)
CLEAP_AGDA_BASE=$base agda/scripts/check.sh
cd agda
for root in $(cat ca39q/roots.txt); do agda -W error "$root" || exit 1; done
agda -W error test/refused/CA39Q/Later.agda
cd ca39q
out=$(mktemp -d)
agda --compile --ghc-dont-call-ghc --compile-dir="$out" Main.agda
(cd "$out" && ghc -O -rtsopts -Werror -i. -main-is MAlonzo.Code.Main --make MAlonzo/Code/Main.hs -o Main)
python3 run.py "$out/Main" > "$out/work.csv"
python3 measure.py "$out/Main" > "$out/raw.csv"
```

I checked the inventory proposal and Agda dependency graphs. The safe
core roots and support checked with fatal warnings. The isolated
driver supplies only the I/O binding. The inventory and trace checks
passed locally. The roots wrapper and full check both need Nix, absent
on this host. Their verdicts are left to CI.

For each batch measure.py starts a fresh process per mode, rotating
their order. In raw.csv round 0 warms up and rounds 1–7 use ordinary
RTS settings with `-s`. Summary values in summary.csv are medians of
those completed runs with minimum and maximum elapsed time. Allocation
uses the RTS total. Round 8 separately samples bytes live after frequent
full collections with `-G1 -A64k -F0.1 -S`, taking the largest and last
samples. A sampled maximum can miss a transient peak. The limits are
10 seconds normally and 60 seconds for profiling. A timeout ends that
series. Times include startup, input, output and statistics.

The refusal first accepts the preferred pair and then fails on the
later pair with `0 != 1 of type Nat`. Reversing the expected threshold
on a disposable copy of Controls failed with `true != false`.
Neither core nor support imported Agda.Builtin.Strict transitively.
