# Report: step CA23B (a stored number checked without keeping the answers)

26 December 2026 · Claude for Timothy Barbour · Brief [CA23B](../TASK-AGDA-CA23.md#ca23b) · Trace [`doc/trace/CA23B.md`](../trace/CA23B.md) · Base `ebae456899639f7dd39a180768dd92b1036548c9` · Sources [`agda/clients/CA23B/`](../../agda/clients/CA23B), [`agda/ca23b/`](../../agda/ca23b), [`agda/test/refused/CA23B/`](../../agda/test/refused/CA23B)

## 1. Answer

**Yes.** A stored number can be checked in bounded calls while nothing of the old answers is kept. After each allowance the check says exactly what CA21D's says, with the answers left out: success with the session, invalid, or pending with the same number missing. This is proved for every tree, first limit, number and list of allowances. It makes the same transitions, none twice.

**The memory goes away where the answers were most of it.** Depth first with 65,535 different answers, CA21D's check holds 6.3 MB at a pause and this one 0.05 MB. With rounds from limit 0 the waiting choices take 14 MB, and the peak hardly changes.

**Counted requests come close, without new code.** CA20I's request, with its answers dropped at once, also keeps nothing between calls. During a call it holds the answers of that call: 0.63 MB with ten calls, and 6.25 MB with one. The new check's peak doesn't depend on the allowance.

## 2. How it works

CA22A's `after-transitions` drops each answer when it comes to it. But it doesn't say if the search was over too early, because its end is just an exhausted session. So a stretch of n transitions makes n − 1, looks whether anything is left, and only then makes the last (`Forgetful.stretch`). If nothing is left there, the number was too large. The rest is CA21D's design: one comparison and one subtraction of the stored number for each call.

A pause (`Halted`) is a number and a CA11J session. That type has no place for an answer.

## 3. What is proved

| Statement | Name in `CA23B.Same` |
| --- | --- |
| After any allowances the check is CA21D's without the answers | `same` |
| Both make as many transitions | `same-work` |
| All calls make at most the sum of the allowances, at most T, and at most the whole search | `all-calls` |
| Only the sum of the allowances matters for the work | `same-cost` |
| With T or the whole search allowed, the verdict and place are those of CA20J's `resume` | `finished` |
| With less than both it is pending, at the session after just these transitions | `unfinished` |
| Whatever is answered at any time is right | `never-wrong` |

The statements are about checks that begin with `begin`. A pause that a client makes up isn't covered.

## 4. Controls

By computing (`Controls`): zero, with and without an allowance; one transition short; the final transition in one call, in two, and alone; one past it, by calls that stop before the end, at it and after it; a number of 31 digits; eight equal answers in a row.

**A check that clamps is told from the right one.** `Clamped` hands a whole call to `after-transitions` and doesn't notice the end. It takes 10 for a place of a search with 9 transitions. `never-wrong` is refuted for it (`clamped-wrong`), and `ClampedRefuses` is a refused file.

**This fault is easy to miss.** It shows only if a call's allowance reaches a number past the end. An allowance that stops at the end doesn't show it, and a very large number doesn't either. In the compiled comparison 38 of 770 requests tell it. So a test needs a number *just* past the end, and one large allowance.

## 5. Compiled

`run.py check`, against a model written in Python from the list of transitions (CA22A's):

- **Verdicts.** 3,461 runs by five clients printed what the model expects.
- **Work, counted by GHC.** For both trees, three numbers and three allowances, the three right clients made just the transitions of one go. One that begins again at each call made up to 131,318 where 511 suffice.
- No proof is compiled into the client.

`run.py measure`, seven interleaved rounds after a warm-up, one process a run, on a machine with nothing else running. Median milliseconds with the least and the most, allocation, the most live data at any time, and the most at a pause after a collection.

| Load | Calls | Client | ms | Allocated MB | Peak MB | At a pause MB |
| --- | --- | --- | --- | --- | --- | --- |
| Different answers, depth first | 1 | CA23B | 131 (111 to 137) | 41.5 | 0.04 | – |
| | | CA21D | 139 (132 to 176) | 77.7 | 6.27 | – |
| | | counted, dropped | 150 (132 to 185) | 76.7 | 6.25 | – |
| | 10 | CA23B | 113 (106 to 144) | 41.5 | 0.04 | 0.02 |
| | | CA21D | 157 (130 to 189) | 77.7 | 6.27 | 5.69 |
| | | counted, dropped | 125 (119 to 166) | 76.7 | 0.63 | 0.02 |
| | 1000 | CA23B | 112 (108 to 148) | 42.1 | 0.04 | 0.05 |
| | | CA21D | 145 (133 to 191) | 78.2 | 6.30 | 6.33 |
| | | counted, dropped | 159 (115 to 162) | 77.3 | 0.04 | 0.05 |
| Different answers, cheapest first | 1000 | CA23B | 175 (165 to 218) | 44.2 | 14.08 | 14.18, at the last 0.05 |
| | | CA21D | 197 (179 to 252) | 80.3 | 14.15 | 14.18, at the last 6.34 |
| | | counted, dropped | 193 (180 to 239) | 79.4 | 14.09 | 14.18, at the last 0.05 |
| Equal answers, depth first | 1000 | CA23B | 30 (28 to 37) | 30.6 | 0.04 | 0.05 |
| | | CA21D | 48 (37 to 55) | 55.1 | 1.60 | 1.62 |
| | | counted, dropped | 36 (33 to 46) | 54.2 | 0.04 | 0.05 |

All 27 rows and the raw times are in [`recorded/`](../../agda/ca23b/recorded). **The times are only an indication:** the ranges overlap in most rows. Allocation and live data hardly vary. The new check allocates a little over half of what the others do.

## 6. Limits

- The runtime's list as store, rounds with steps of one, and three loads. A client whose answers are large would see a larger difference, and one with few answers none.
- To refuse a number that is too large takes the whole search. A caller needs a limit on all calls too, as with CA21D.
- The check says that a number is in range. It doesn't say that somebody's history had it (CA22B).

## 7. Recommendation

1. **Use this check where the old answers aren't wanted**, as when a saved search is taken up from a stored text. The caller may then choose the allowance by time alone.
2. **Use CA21D's where they are wanted.**
3. **With small allowances, counted requests are good enough**, and need no second walk through the search.
4. Test every such check with a number just past the end and an allowance that reaches it.

Whether the stored format uses this check is decided with that format. Nothing else is to be decided here.

## 8. Reproducing this

- `nix-shell agda/toolchain.nix --run 'python3 agda/ca23b/run.py check'`, and `measure DIRECTORY` for the table
- `agda/caf2/run.sh roots $(cat agda/ca23b/roots.txt)`
- `python3 agda/caf3/gate.py inventory --base ebae456899639f7dd39a180768dd92b1036548c9`
- `CLEAP_AGDA_BASE=ebae456899639f7dd39a180768dd92b1036548c9 agda/scripts/check.sh`

The peaks come from runs of their own with frequent collections, `-G1 -A256k -F0.1`, and the data at a pause from the driver's option to collect all garbage there. Neither is timed. Trusted are Agda with its machine arithmetic, and for the measurements its compiler, GHC and the driver's four postulates.
