# CA39E — Known zeros inside regions

[Brief #1762](https://github.com/trbarbour/cleap/pull/1762) · [Trace](../trace/CA39E.md) · [Core](../../agda/clients/CA39E/) · [Study files](../../agda/ca39e/)

## Keep the identities of occurrences

A region changes the meaning of a position. In Controls.part the
original positions 0 and 1 become 1 and 0. A certificate for 0 and 2
is useless here. The two blocks have eight rows in total. An unknown
pair costs one solve which finds nothing. A certificate for 0 and 1
saves it. Treating unknown as empty would also skip a positive pair.

Local.Restrict maps each local slot back to its original position.
It visits each unordered pair of slots once. A certified empty pair
suffices. Otherwise it searches the cell's possible third positions
for the origin of each local slot, inserting just the matching triples.
The slots are occurrences, even for repeated or equal images. A missing
cell licenses nothing.

Right.Proof.move transports row membership using the actual CA37R
blocks-of and CA38H's shown-at. Each new cell is justified by the
old pair or triple and the transported memberships. Right.restricted
therefore preserves CA38H.ViewRight.True for **any** list of indices,
including a reordered sublist or repeated positions. The premise is
that the supplied view is true of the original family. Guessed ledger
entries have no such guarantee.

Right.In-region.skip-is-empty applies the landed known-step to this
result. Given a listing of the regional union and the counter's
open-work invariant, a positive skip test gives the same continuation
as one paid empty solve, including inside nested work. Repeating this
argument never uses a claim that unknown pairs are nonempty.

## What is held fixed

Program.report uses the same ordinary client with zero probes in all
modes. It uses CA36D regions and each-region with if-gaining. Program.opened
takes CA37R's left-by bound against the preceding and remaining regions.
A closed part does no direct work. Every open part gets its own copy
of the grant sequence, isolating the effect of the view from changes
in the order or redistribution of credit. This experiment measures
residual work after partitioning. It gives no credit to the view for
cross-region intersections already avoided by the partition.

D uses CA37G packed direct, B the CA38H tagged worker with a blank
view and V the same worker with regional zeros. Z also prints the
regional entries for the model. P stops at the opening bounds. S adds
full enumeration of the regional views. R adds one apart query per
unordered local pair of singletons and prints the number found empty.
This fixed sweep measures reads separately from the count. It does
not estimate the frequency of composite tag probes in V.

## Residual solves

The generated Haskell calls CA36D.each-region, CA37R.left-by,
CA38H.from-ledger and cell-at, then CA38H.counting or CA37G.turns.
The model in run.py reads the original positions and regional bounds,
checks the sum of regional union sizes against the original union,
checks every reported zero by intersection, then runs CA38H's Python
Count on the local family with those entries or none. It compares
bounds, termination, paid and empty solves and skips. It checks D
against B as well. This tests the view relative to the emitted
partition and bounds. It does not independently predict the partition.

[Work counts](../../agda/ca39e/work.csv) cover ten examples and 500
held-out families (seed 3915, ordinary credit from 0, 3, 10 or 30).
Each was run under Z, D and B with both 100,000 of each grant and the
three successive (solve, skip) grants (1,0), (1,2), (3,3). The 3,060
replies passed. At ample credit every open region finished with the
model count. Each skip replaced one solve.

| Ample credit | Open / total regions | Stored pairs / triples | D or B solves | Z solves | Skipped |
| --- | ---: | ---: | ---: | ---: | ---: |
| Unknown positive pair | 1/1 | 0/0 | 1 | 1 | 0 |
| Empty triple after three pairs | 1/1 | 0/0 | 4 | 4 | 0 |
| Same after fourth answer | 0/1 | 0/0 | 0 | 0 | 0 |
| Ten edges of a Gray path | 1/1 | 36/0 | 45 | 9 | 36 |
| Twenty-four edges | 1/1 | 253/0 | 276 | 23 | 253 |
| Twelve rings | 12/12 | 0/0 | 132 | 132 | 0 |
| Nine positive planes | 1/1 | 0/0 | 502 | 502 | 0 |
| Held out | 420/693 | 1,136/38 | 17,405 | 15,551 | 1,854 |

Stored counts refer only to open regions. On the three blocks each
pair has one shared row but all three share none. The fourth ordinary
answer settles the region before handoff. Controls.third separately
supplies just the triple certificate in reversed order and checks
three solves and one skip. Reversing the twelve rings or giving the
ordinary client 100 credits still saves zero regional solves.

For the held-out split grants D paid 2,100 and Z paid 2,037 with
345 skips. A skip can advance the walk to another meeting, and a
known answer with no skip grant left can stop it. Subtracting skips
from the plain payment is valid here only for the completed walks.

## What the remaining savings cost

[Raw samples](../../agda/ca39e/raw.csv) · [All modes and ranges](../../agda/ca39e/summary.csv).
Empty startup took 14.9 ms (8.1–253.1), allocating 72,520 bytes.
There were no timeouts. Each batch repeats one ample request.

| Batch | Setup S−P MB | Reads R−S MB | Reads / hits | D MB | B MB | V MB |
| --- | ---: | ---: | ---: | ---: | ---: | ---: |
| 20 × path 10 | 3.83 | 3.69 | 900 / 720 | 27.61 | 28.27 | 19.07 |
| 20 × path 24 | 48.51 | 52.13 | 5,520 / 5,060 | 199.67 | 207.15 | 130.55 |
| 5 × twelve rings | 3.78 | 1.55 | 360 / 0 | 136.02 | 136.44 | 139.99 |
| 5 × rings after 100 | 3.52 | 1.55 | 360 / 0 | 314.15 | 314.57 | 317.87 |
| 20 × positive | 1.51 | 1.29 | 720 / 0 | 1,795.68 | 1,803.86 | 1,804.90 |

MB are decimal allocation. The differences include forcing the
entries or sweep and formatting the extra output. V can use the view
lazily, so these differences cannot simply be added to B. For path 24
the respective P, S and R medians were 55, 91 and 119 ms. D took
117 ms (87–210), B 117 (91–181) and V 112 (86–417). Peak samples
were 255,088 bytes for D and B and 249,088 for V. The last sample
was 44,816 bytes for every nonempty batch.

On the longer connected path V saved 69 MB against D. The noisy
timings do not establish a speedup. For twelve rings even the modest
extra allocation buys no skips. Omit the view when certificates
only separate components, when there are no known zeros, or when the
region has already closed. Detecting that no useful zero remains by
building the entire view would itself incur the setup cost. Prefer
the plain worker absent advance evidence of many within-region zeros.
No default changes.

## Reproduce and check

Developed from #1761 with Agda 2.8.0.2, Cubical 0.9, GHC 9.12.4 and
Python 3.12. Run the refusal separately and expect UnequalTerms.

```sh
base=ab819a023895d5cc5451345a831ba019b23b910b
python3 agda/caf3/gate.py inventory --base "$base"
scripts/check-trace.sh
agda/caf2/run.sh roots $(cat agda/ca39e/roots.txt)
CLEAP_AGDA_BASE=$base agda/scripts/check.sh
cd agda
for root in $(cat ca39e/roots.txt); do agda -W error "$root" || exit 1; done
agda -W error test/refused/CA39E/Guess.agda
cd ca39e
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

Guess accepts the known pair first and then fails on the blank view
with `1 != 0`. Changing the passing unknown control in a disposable
copy to expect a skip also failed on that payment. No core or support
dependency graph contained Agda.Builtin.Strict.
