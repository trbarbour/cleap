# CA39B. Three compulsory stops can settle a refusal

[Brief](../TASK-AGDA-CA39.md#ca39b) · [Trace](../trace/CA39B.md) · [Sources](../../agda/clients/CA39B/) · [Measurements](../../agda/ca39b/)

## Decision and proof

Run CA37Q.wide unchanged. Only when it finds no route, and b ≥ 4, try the following before CA38B.quick-two.

1. At each depth k = 0, 1, 2 look for a wanted pair (i, i − k) with i > k. Stop the test at the first missing witness.
2. Look for an x ≥ 3 that has a wanted y but none of the three points (x, x), (x, x − 1), (x, x − 2). If found, refuse. Otherwise use the original selector.

Every witness requires a positive stop. The first k continuation answers and this stop are shared by all longer draws that ask the question. This is `Stops.same-stop`, by induction on CA35B.keeps. A terminal zero may activate the target row but cannot witness a stop. Any nameable superset must keep that x and hence all three missing points. Their y values are distinct. A CA38B.Double names H extended by just two pairs. `Stops.reject` derives a contradiction even without assuming those two pairs are distinct.

`Caller.same` uses CA38B.Fast.quick-two-is to prove equality of the actual Maybe Two value, including both pairs and the ordered list of names. `Caller.unchanged` covers every strategy, assignment, supply, request, bound, target and fuel. There are no extra initial decisions. Complete or cut replies, order, multiplicity and unsupported status are unchanged. The generated Haskell for select calls quick-two only in the false arm. The caller still executes wide before this test. The proof of equality is erased.

## Scope and work

The independent model enumerates all ternary answers to both draws and deletes up to two bits from the retained pair masks. Of 32,768 conditions at b = 4, 7,048 are supported. The new test catches 1,680 refusals, misses 24,040 and has zero false positives. It deliberately skips b < 4, including all 304 refusals at b = 3. The smallest two-guard control at b = 2 still returns (1,0) then (2,2) with no names.

The model counts calls of H inside the added test under left-to-right short-circuit demand. The first three scans need at most b + (b − 1) + (b − 2) reads. A candidate row x costs at most three plus x + 1. This gives a quadratic bound on extra reads, excluding wide, statement evaluation and fallback. At b = 4 the worst missed certificate took 17 reads. At each measured b, “y is 1” needs one read per witness, three reads rejecting row 3, then three holes and two activity reads in row 4, eleven in total. At 30 this avoids all 108,345 pairs of holes. Excluding x = 1 destroys the depth-zero witness and costs b extra reads before the full fallback. This intentionally difficult miss remains expensive.

## Compiled comparison

One binary contains both selections. The private uppercase commands G, E and F request the new route, ordinary search and target solver. The original lowercase commands call CA38B. On 1,002 requests at fuels 0, 3 and 1,000 all 18,036 lines passed comparison. The independent model checks support, complete rows in order and the subsequence property for cuts. Byte-for-byte line contents, including cuts, are compared with the original commands. Bounds 0–4, both guard and zero controls and four-statement requests are represented. Only selection is timed.

### Measurements

Selection of “y is 1”, median milliseconds (range) and median allocated MB, including the original wide pass. The earlier 591 ms identifies the request in CA38B. The comparisons here use the original selector measured again in the same binary.

| b | Original ms | With test ms | Original MB | With test MB |
| ---: | ---: | ---: | ---: | ---: |
| 10 | 13.26 (7.43–19.72) | 4.01 (3.28–4.41) | 11.76 | 0.51 |
| 20 | 126.69 (95.21–150.20) | 7.87 (5.05–13.85) | 298.39 | 2.80 |
| 30 | 845.29 (719.65–925.17) | 11.94 (7.51–14.10) | 2112.68 | 8.73 |
| 40 | 3783.08 (3430.73–4612.83) | 18.12 (13.16–29.43) | 8605.56 | 20.03 |

At 30 the two successful two-guard requests took 3.31 and 5.04 ms before, 3.92 and 4.46 ms after. Both allocated about 17 kB more. Names and one guard used identical allocation before and after. Process startup alone was 3.42 ms (2.61–6.11), 72,520 bytes. Small timing differences are noisy. The worst missed refusal at 40 still allocated 8.80 GB and took 4.19 seconds (3.92–4.69) with the test, against 4.76 (4.13–5.39) without it. The extra 34,456 allocated bytes reflect additional work despite the lower median time. There is no general bound on refusal time independent of b.

[Raw samples](../../agda/ca39b/raw.csv) and [summary](../../agda/ca39b/summary.txt) give case, b, way (g original, G with test), then in the summary median/minimum/maximum ms, median allocation in bytes and maximum observed live bytes. One fresh process per request, nine cases at each bound, both ways, plus empty input. After warm-up, seven interleaved rounds in seeded random order. A separate eighth recorded round uses GHC -G1 -A64k for frequent full collections including the final collection. Live bytes are max_bytes_used, a sampled maximum, not peak RSS. At 30, “y is 1” used 89,000 and 90,800 live bytes respectively. No 120-second timeout. The harness also runs the original once per request to capture the exact route before measuring.

### Reproduction

Base `ab819a023895d5cc5451345a831ba019b23b910b` (#1761). In agda/ca39b with the project toolchain run:

```sh
agda --compile --ghc-flag=-rtsopts Main.agda
python3 model.py
python3 run.py check ./Main
python3 run.py measure ./Main /tmp/ca39b.csv
python3 run.py table /tmp/ca39b.csv
```

Here Agda 2.8.0.2 and Cubical 0.9 ran on Debian x86-64. I used --ghc-dont-call-ghc with a separate output directory and compiled the generated MAlonzo.Code.Main with ghc -O -rtsopts -Werror --make -main-is MAlonzo.Code.Main in haskell:9.12.4-slim-bookworm. Timings were taken on the host without another local study benchmark. Python assertions were enabled. The Controls and Program dependency graphs had 232 and 246 modules respectively and neither imported Agda.Builtin.Strict. The program is support because it imports the previous executable support. The core roots are listed separately. The bound-two control passed and ZeroStop failed with the expected UnequalTerms on false versus true.

Run the inventory check against the base and scripts/check-trace.sh. The Nix-based agda/caf2/run.sh roots check on the three core roots and CLEAP_AGDA_BASE set to the base for agda/scripts/check.sh require CI or a Nix host.
