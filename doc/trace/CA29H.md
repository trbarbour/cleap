# Step CA29H: selection that stops counting early (27 December)

Source: `doc/TASK-AGDA-CA29.md` (PR 1148), CA29H. Report `doc/reports/REPORT-CA29H.md`. Base `b19ded70933e805712f383c5b68402905aaaf960`, which has CA28H. New files only, under `agda/clients/CA29H/`, `agda/test/refused/CA29H/` and `agda/ca29h/`, and the step's own `agda/caf3/inventory/CA29H.tsv`. Shared sources, earlier studies, `check.sh`, CI and the pin are unchanged. Nothing comes from a sibling study or an open branch.

| Requirement of the brief | Met by | Verified by |
| --- | --- | --- |
| CA28H's indexed counting and marks, with bounded selection, for one-shot misses | `Bounded.one-shot`, which starts afresh each time | `one-shot-is`; `run.py` |
| Stop computing exact counts once rank k is known to fit | `Bounded.past` | `past-is`, `later-unread`; the column `added` in `recorded.txt` |
| Counts capped at k + 1 | `low` | `low-is`, `powers-within`, `caps` |
| Comparisons and residual rank subtraction agree with exact selection | `verdict` | `past-is`, `past-cap`, `capped-count`, `past-within` |
| Zero, final rank and past end | | `one-shot-is` for every rank; `all-ranks`, `wide-ends`; `run.py` |
| Bit widths and path visits measured separately, small and huge ranks | the two bounds are switched on their own | `recorded.txt`; `times.txt`; report, section 5 |
| A private definition independent of the CA15B proposal | `low` doubles and stays at the cap; no use of `twice^` | imports of `Bounded` |
| Smallest negative control and a passing neighbour | `capped-at-rank`, `stopped-early` | `not-capped-at-rank`, `not-stopped-early`, their neighbours; `CapAtRank`, `StopAtRank` |

## Audit of the roots

`CA29H.Bounded`, `CA29H.Exact` and `CA29H.Controls`, each at `clients/CA29H/<name>.agda`, are in the class verified core, with the options `--safe --cubical-compatible` under the library file's `--safe -W error`. `CA29H.Program` is executable support, though it needs no weaker option: it reads and prints text, and no theorem is about it. `ca29h/Main.agda` is the driver, with the study's only postulate, input and output. No module declares a primitive or binds a builtin. The files under `test/refused/CA29H/` are tests that must fail, and no root imports them.

## Decisions, and what was rejected

**The count carries the rank that is left.** `past` subtracts each path from the rank as it goes. If the rank isn't on the first side, what is left at the end is already the rank for the second side. A capped sum would need a comparison and then a subtraction, and a proof that the sum is exact in that case.

**The cap is set once, from the rank of the request.** The rank only gets smaller, so the cap stays large enough. A new cap at each position would have to make the powers again.

**Two switches, four selections, one theorem.** The brief asks for bit widths and path visits separately.

**CA28H's `kept`, `marks` and `paths-by` are used as they are.** They don't look at the numbers, so the cap passes through them (`kept-cap`, `paths-cap`).

## Left open

An empty first side still has to be read to its end before it is known to be empty.
