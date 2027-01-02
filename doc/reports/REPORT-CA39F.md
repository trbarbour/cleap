# CA39F — A visible separator before counting

[Brief #1762](https://github.com/trbarbour/cleap/pull/1762) · [Trace](../trace/CA39F.md) · [Core](../../agda/clients/CA39F/) · [Study files](../../agda/ca39f/)

## What licenses a split

I fixed the [rule](../../agda/ca39f/rule.md) before timing. Prepare
CA32E marks for each block occurrence. Try visible coordinates newest
first. Accept the first coordinate with a fixed bit on every occurrence
and both values represented. Keep order within each side, including
duplicates. Try the next coordinate on any missing mark or empty side.
This is deliberately incomplete. For instance, a visible name equated
to a hidden name fixed to zero has no literal mark of its own.

Select.Item carries an equation between its bits and the marks for
its source. In Right.fixed, CA32E's marks-fit and coordinate say that
every displayed row has the recorded bit. Right.selected builds a
Partition for the actual success of select. Its constructors consume
exactly the prepared list, prepending the head to just one side.
Right.apart rules out a common row by reading that same coordinate
as both false and true. Right.spans rules out a successful partition
at a coordinate where even one block admits both values. This argument
does not require the other coordinates to be fixed.

With one visible bit, the two singleton blocks split. At zero credit
the two singleton counts already give two. Adding a free block
prevents the split. Duplicating the false singleton preserves the
split and puts two occurrences on its side. Controls also checks
failure when both fixed values are hidden behind aliases.

## Cost and observations

D runs CA37G capped direct. S tries the separator and otherwise runs D.
H runs the landed CA38K hint option. M tries one separator and otherwise
runs H. T just prints the route, position and side sizes when available.
The compiled Program calls CA38K's chosen and run in the hint path.
Select.prepare calls CA32E.marks. Count.run branches on selection
before demanding its fallback. All four counters print lower bound,
upper bound and spent credit.

Count.separate gives the false side the whole grant and the true side
the remainder after the first side's actual spend. Both sides use
CA37G.capped, even at zero credit. Add the endpoints, clipping the
upper endpoint to the visible universe. The disjoint union argument
licenses summing the counts. The Agda proof covers selection and
separation. The credit arithmetic and composition of the two landed
counters are checked by the executable comparison.

## Matched answers

[Work counts](../../agda/ca39f/work.csv) cover four individual cases,
all seven 300-family CA38K fresh classes, and 300 held-out families
(seed 3703). For each of 2,404 inputs, run.py sent all five modes
at 10, 40 and 1,000,000 credits. All 36,060 replies passed. A separate
Python scan reads literal constraints and predicts the coordinate,
both side sizes and fallback. The CA37G Python model with capped
initial high predicts direct payments and endpoints, including both
side counts and leftover credit on success. The independent union
account checks that the side sizes in rows sum to the original answer
and every returned interval contains it. H is checked for enclosure,
spend within budget, equality with M on fallback and exactness at
ample credit. Its individual choices are not modelled again here.

| Families, 300 each | Split | D solves | S solves | H solves | M solves |
| --- | ---: | ---: | ---: | ---: | ---: |
| Unfiltered | 1 | 9,798 | 9,795 | 9,821 | 9,821 |
| Low overlap | 0 | 18,939 | 18,939 | 18,931 | 18,931 |
| Containment | 9 | 7,566 | 7,522 | 7,522 | 7,522 |
| Repeated images | 0 | 4,748 | 4,748 | 4,748 | 4,748 |
| Large hidden chains | 0 | 12,094 | 12,094 | 12,094 | 12,094 |
| Visible regions | 300 | 162,578 | 83,930 | 15,651 | 83,930 |
| Hidden regions | 0 | 154,662 | 154,662 | 154,662 | 154,662 |
| Held out | 0 | 12,199 | 12,199 | 12,268 | 12,268 |

The table uses ample credit. All final widths were zero. The explicit
four-block case and its twenty-coordinate variant with nineteen free
coordinates each took five solves under D and two under S, H and M.
Behind aliases each took five. For the spanning case D and S finish
from the cap alone while H and M spend four.

At credit 40 on visible regions the summed widths were 24,172 for D,
21,421 for S and M, and 6,702 for H. On held-out inputs D and S had
1,079 against 3,595 for H and M. A single coordinate can leave many
disjoint components together on each side, and charging the first
side first can leave the other untouched. The mixed policy inherits
that limitation on precisely the visible examples where H does well.

## Timing includes the decision

[Raw samples](../../agda/ca39f/raw.csv) · [All ranges, allocation and live data](../../agda/ca39f/summary.csv).
Each batch uses ample credit for the first 100 families of the class,
or 100 repetitions of one named example. T includes input, selection
and printing the route. No selection time is subtracted from S or M.
Startup alone took 7.16 ms (4.68–18.26) and allocated 72,520 bytes.

| Batch | Route | Median ms (range) | Allocated MB | Peak live bytes |
| --- | --- | ---: | ---: | ---: |
| Visible regions | D | 2,320 (2,184–2,885) | 7,880.65 | 548,832 |
| | S | 518 (438–699) | 1,548.02 | 447,384 |
| | H | 1,529 (1,350–1,726) | 1,709.59 | 2,301,552 |
| | M | 550 (411–733) | 1,548.02 | 447,384 |
| | T | 26 (21–54) | 62.22 | 301,696 |
| Hidden regions | D | 2,320 (2,000–2,622) | 7,616.15 | 847,192 |
| | S | 2,308 (2,045–2,540) | 7,616.73 | 847,192 |
| | T | 59 (42–141) | 148.80 | 565,080 |
| Held out | D | 167 (134–251) | 470.12 | 259,016 |
| | S | 210 (140–327) | 470.37 | 258,184 |
| | H | 110 (83–138) | 179.55 | 253,232 |
| | M | 117 (71–353) | 179.81 | 252,472 |
| | T | 12 (6–29) | 6.46 | 96,160 |

MB use decimal units. The last live sample in each displayed batch
was 44,816 bytes. H and M on hidden regions timed out at 10 s on
warm-up. Neither has a measured median or live sample there. The
separate correctness check completed those requests. I repeated the
five batches from unfiltered through large hidden chains in isolation
because another local trace check ran during that part of the trial.
The CSV uses the complete repeat for those batches.

The solve count misses ledger, decomposition and block costs. The
visible-region batch was much faster with S than H even though H
used fewer solves across that class. On the twenty-coordinate example
S took 142 ms (88–232) against D's 520 (353–804). S can be useful
when one knows the input has a literal separator and wants the final
answer. H gives better intermediate widths on the visible class.
For held-out inputs selection always fell through and added allocation.
There is no evidence here for switching the default to the mixed rule.

## Reproduce and check

Developed from #1761 with Agda 2.8.0.2, Cubical 0.9, GHC 9.12.4 and
Python 3.12. Run the refusal separately and expect UnequalTerms.

```sh
base=ab819a023895d5cc5451345a831ba019b23b910b
python3 agda/caf3/gate.py inventory --base "$base"
scripts/check-trace.sh
agda/caf2/run.sh roots $(cat agda/ca39f/roots.txt)
CLEAP_AGDA_BASE=$base agda/scripts/check.sh
cd agda
for root in $(cat ca39f/roots.txt); do agda -W error "$root" || exit 1; done
agda -W error test/refused/CA39F/Free.agda
cd ca39f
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

Free accepts the two singleton blocks before refusing the proposed
split of the family with a free block (`nothing != just`). A disposable
copy of Controls with the lower endpoint changed from two to one
failed with `2 != 1`. Agda.Builtin.Strict appeared in neither the
core graphs nor the support graph.
