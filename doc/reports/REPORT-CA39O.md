# CA39O — Check a line while reading

[Trace](../trace/CA39O.md) · [Agda](../../agda/clients/CA39O/) · [Driver and measurements](../../agda/ca39o/)

The check preserves CA38O's verdict for any split into chunks. Refusing a
line still requires consuming it through LF. One owner can then start the
next frame, even when the refused line was malformed before it became too long.

## Framing

One request takes two LF-terminated frames. Every other byte is one character
with that code, including CR. This is a private byte interface. It performs
no UTF-8 decoding or newline normalization. At EOF between requests there is
no output. An unterminated header or missing or unterminated body gives
`incomplete frame` and never triggers conversion of that body.

The header is `g L D` for the guarded client or `v L D` for just the verdict.
CA38O.limits-of checks at most 20 characters and six significant digits
per numeral. Thus L and D are each at most 999999. The driver retains at most
21 header bytes so an overlong prefix cannot pass. A bad header still
consumes one body and yields `no limits`. The old unguarded n mode is
unavailable. The private p mode compares two parsers on one checked word.

Stream.feed uses CA38O.step and known on at most L characters and enters
draining on the next. It stores the remaining budget and the current CA38O
state. A syntax or digit error cannot finish the frame early because length
takes priority. Right.append works from any cursor, including draining.
Iterating it joins any finite partition, even with empty chunks. Right.whole
identifies the final answer with CA38O.run. Right.framed also gives the
fresh cursor after closing. The driver starts the next request from its own
header so its limits can differ.

Main reads up to 4096 bytes at a time. Only g and p retain a body for later
conversion, as a list of byte chunks of total length at most L. On overflow
that list is dropped. The v path retains no body across chunks. Concatenation
and conversion for a passing g request take additional space proportional to
its length. A sender that never provides LF can still occupy the stream
indefinitely. These are consumer bounds, independent of producer, transport,
policy steps, computations on accepted numbers and output size.

## Evidence and boundary

The generated push forces the result of feed with seq before rebuilding
the session. The g branch calls CA38O.passed, which only enters CA37O
on fine. Thus the ordinary parser receives the same bytes on success.
Decimal.bytes checks the one-byte Asking.number and CA22M.only result
against CA21D.digit for all 256 byte values in Agda. The p probe uses
CA21D.read at word length, as in CA38O.Right.value, and the actual
Asking.number with CA22M.only. The executable comparison covers 0 through
9999, both plain and with five leading zeroes. There is no theorem here
about compiled primIsDigit, primCharToNat, GHC I/O or arbitrary multi-digit
parser execution.

The independent Python checker tested 28,477 pairs (590,511 input bytes)
at each maximum read size 1, 7 and 4096, then four EOF cases. The byte
run splits at every position. This includes all suffixes of length 0–5
over space, zero, nine and x after e, two lengths and three digit limits,
every non-LF byte after a space, and errors immediately followed by valid
requests. A syntactically bad overlong line gives too long. A late bad
character beats an oversized number within the length bound. An unused
1000 in a real policy is refused at D = 3 and the same policy returns
`9 0 1+0` at D = 4. Zeroes count for length even before the first significant
digit. No shared client, format or policy changes.

## Reproduction

Base `ab819a023895d5cc5451345a831ba019b23b910b`. Agda 2.8.0.2,
Cubical 0.9 and GHC 9.12.4. Run from the repository root with out
set to an absolute scratch directory.

```sh
base=ab819a023895d5cc5451345a831ba019b23b910b
(cd agda && for f in $(cat ca39o/roots.txt) clients/CA39O/Decimal.agda; do agda -W error "$f" || exit 1; done)
(cd agda && agda -W error test/refused/CA39O/Short.agda)
(cd agda/ca39o && agda --compile --compile-dir="$out" --ghc-flag=-O --ghc-flag=-rtsopts Main.agda)
python3 agda/ca39o/run.py "$out/Main"
python3 agda/ca39o/measure.py "$out/Main" > "$out/raw.csv"
python3 agda/caf3/gate.py inventory --base "$base"
scripts/check-trace.sh
agda/caf2/run.sh roots $(cat agda/ca39o/roots.txt)
CLEAP_AGDA_BASE=$base agda/scripts/check.sh
```

The checked core graph has no Agda.Builtin.Strict. Decimal reaches it
through executable support CA10F.Program. After the passing neighbour,
Short failed with UnequalTerms on too-long versus malformed. Changing
the expected leading-zero result in a copy failed on fine versus malformed.
The roots wrapper and full audit require Nix, unavailable here.

## Memory before conversion

[Raw samples](../../agda/ca39o/raw.csv) · [All batches](../../agda/ca39o/summary.csv)

Each process reads one request, except that each drain test also sends
a valid short request to verify reset. The v test accepts a run of zeros
followed by nine at D = 1, with no body conversion. The g test puts nine
first, so the number must be refused after checking the complete frame.
The drain test is already malformed when it exceeds L = 16. The last
test sends the long token in the header itself.

| Test | Zeros | Median ms (range) | Allocated bytes | Peak live | Last live |
| --- | ---: | ---: | ---: | ---: | ---: |
| Empty process | 0 | 3.23 (2.50–5.76) | 64,128 | 53,072 | 53,072 |
| v leading | 524,288 | 67.75 (55.83–91.05) | 270,199,536 | 61,480 | 61,480 |
| g oversized numeral | 524,288 | 57.64 (45.12–120.01) | 253,431,216 | 566,104 | 61,480 |
| Drain and reset | 524,288 | 8.07 (4.21–9.30) | 720,272 | 53,920 | 45,352 |
| Drain and reset | 4,194,304 | 29.30 (16.14–43.10) | 5,053,328 | 53,920 | 45,352 |
| Bad header | 4,194,304 | 21.07 (13.34–26.26) | 5,029,928 | 61,480 | 61,480 |

After one warm-up, rotate seven ordinary optimised runs per batch.
A separate `-G1 -A64k -F0.1 -S` run gives the largest and last
full-collection samples in bytes. No 10 s timing or 60 s live timeout
fired. These measurements cover the GHC heap, excluding kernel
buffers and the Python producer. The v path allocates heavily as it
traverses the codes but retains little. The g path retains the body
until it knows whether to pass it on. Draining eight times as much
input left the sampled peak unchanged.
