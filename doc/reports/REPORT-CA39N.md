# CA39N — Read symbols without copying the final character field

[Trace](../trace/CA39N.md) · [Agda](../../agda/clients/CA39N/) · [Experiments](../../agda/ca39n/)

Base `ab819a023895d5cc5451345a831ba019b23b910b`. Version 3 stays private.

## Change and proof boundary

The old fH reader splits the input into words with CA32I.Program.parts,
then traverses the words with texts and symbol-of. In nH the two front
calls consume one field and a delimiter each. The second call hands
the original remaining character list to payload. It constructs the
symbols directly, eliminating the character copy of the long field.
A decimal digit contributes one digit symbol and a point contributes
one end. Nothing strips a leading zero, reorders a place or interprets
a reference here.

Read.frame ranges over all triples of digit-and-point symbol lists,
including empty fields, malformed headers and noncanonical tables.
Right.parse-right recovers the original triple. The support proof
Boundary.split and converted use the actual parts and texts on the
argument portion of the line. Boundary.same-input proves equality
of the decoded arguments, so Boundary.same-reply applies the same
strict continuation to either input. Program.answer false uses the
CA38N fH branch's number, saved-request decoding, from-place,
strictly-faster with indexed, and judged. This proof factors out the
continuation. An attempt to normalize the two complete line dispatchers
used over 8 GB locally and was stopped. The dispatch tags, unframed
input, text I/O and machine implementation are tested separately.
Nothing here proves total byte decoding. The isolated driver uses
Data.Text.IO and primStringToList before the Agda character boundary,
and it still reads the input as text. The measurements use ASCII.

The compiled nH path calls CA39N.Read.parse and the same CA38N.Quick
strict reader and CA35T printer. The nt and st 0. paths use the same
CA38N.Stages.the-text checksum with one pass, so the conversion
comparison forces every symbol in both cases. For each request the
payload has exactly as many symbols as input characters in its final
field. The three-field parser also reads the same k and saved request.
This counts logical input visits, not GHC heap objects.

## Refusals

Two equal places referenced at 0 and 1 yield other form. Appending a
reference to 2 yields no place 2 first. Adding a leading zero to the
version yields malformed in both cases. Each agrees with the independent
Python model and the old strict executable. The model decodes and
re-encodes the canonical form. Short malformed requests exercise the
dispatch boundary too. Missing a separator is different from an empty
field. The neighbour with both separators passes and the missing one
fails with UnequalTerms on nothing versus just. Deleting a leading zero
in a disposable expected value failed with d0 != d3.

The landed CA38N comparison was replayed with an additional nH call
for every fH request. All 32,653 texts matched, including 7,885 small
texts. Of the full set 1,998 were taken by both readers, 6,029 had
another form, 7,579 had a bad reference and 13,219 were malformed.
The remaining 3,828 had another version, plan or run. Five malformed
requests from that suite and seven more framing cases were rejected.

## Reproduction

Use Agda 2.8.0.2 with Cubical 0.9, GHC 9.12.4 and Python 3.13.
Set out to an absolute scratch directory. The Missing check is expected
to fail. The inspected core graph excludes Agda.Builtin.Strict. The
support graph reaches it through CA10F.Program. Nix is unavailable
locally, so CI supplies the roots and full audit verdicts.

```sh
base=ab819a023895d5cc5451345a831ba019b23b910b
(cd agda && agda -W error clients/CA39N/Controls.agda && agda -W error clients/CA39N/Boundary.agda)
(cd agda && agda -W error test/refused/CA39N/Missing.agda)
(cd agda/ca39n && agda --compile --compile-dir="$out" --ghc-flag=-O --ghc-flag=-rtsopts Main.agda)
python3.13 agda/ca39n/run.py "$out/Main"
python3.13 agda/ca39n/measure.py "$out/Main" > "$out/raw.csv"
python3 agda/caf3/gate.py inventory --base "$base"
scripts/check-trace.sh
agda/caf2/run.sh roots $(cat agda/ca39n/roots.txt)
CLEAP_AGDA_BASE=$base agda/scripts/check.sh
```

## Allocation and timing

[Raw samples](../../agda/ca39n/raw.csv) · [All medians, ranges and live samples](../../agda/ca39n/summary.csv)

Each entry is a whole optimised process. The short batch repeats a
3,091-symbol table 100 times. The other batches have one request each.
After warm-up, alternate the order over seven rounds. Empty startup
was 5.00 ms (3.12–13.22), allocating 72,832 bytes. A separate run with
`-G1 -A64k -F0.1 -S` gives the highest and last full-collection samples.
The last sample was 44,816 bytes for every nonempty batch. None reached
the limits of 10 s ordinarily and 60 s for live data.

| Batch | Stage | Old median ms (range) | New median ms (range) | Allocated MB old → new | Peak live MB old → new |
| --- | --- | ---: | ---: | ---: | ---: |
| Short × 100 | Symbols | 116 (98–257) | 104 (84–161) | 328.89 → 294.06 | 0.94 → 0.86 |
| Short × 100 | Strict | 230 (188–308) | 271 (203–378) | 639.03 → 604.32 | 0.94 → 0.87 |
| 256 places | Symbols | 347 (186–484) | 133 (129–304) | 185.73 → 156.04 | 21.50 → 14.42 |
| 256 places | Strict | 712 (529–966) | 655 (422–961) | 437.60 → 407.91 | 21.50 → 18.18 |
| 1,024 places | Symbols | 834 (491–1,497) | 427 (330–605) | 412.30 → 327.67 | 58.41 → 45.77 |
| 1,024 places | Strict | 2,263 (1,677–2,509) | 1,874 (1,731–2,771) | 1,121.76 → 1,037.13 | 58.41 → 55.24 |
| Late bad reference | Strict | 902 (739–994) | 745 (550–824) | 699.53 → 614.90 | 58.41 → 55.23 |
| Malformed header | Strict | 894 (673–1,339) | 768 (593–866) | 612.94 → 528.31 | 58.41 → 55.24 |

For 1,098,409 symbols the reduction is about 84.6 MB at either stage.
That saves about a fifth of conversion allocation and 7.5% of the full
strict allocation. The short strict batch took longer at the median.
The ranges overlap, so the clearest result is the consistent reduction
in allocation. There is no universal speed claim.
