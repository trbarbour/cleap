# A stored format for saved searches (26 December)

Tim adopted a stored format on 26 December. Design with requirements R1 to R10 and the choices D1 to D7: [`doc/DESIGN-SAVED-SEARCH.md`](../DESIGN-SAVED-SEARCH.md). CA23O (`doc/TASK-AGDA-CA23.md`) is included. Report [`doc/reports/REPORT-SAVED.md`](../reports/REPORT-SAVED.md). New files: `agda/clients/Saved/`, `agda/test/refused/Saved/`, `agda/saved/`, `agda/caf3/inventory/SAVED.tsv`, the design, the report and this page.

| Requirement | Met by | Verified by |
| --- | --- | --- |
| R1. Going on is as if nothing had stopped | `Opening.text-of`, `open-text` on CA22M's client | `OpeningRight.goes-on`; `run.py` part 1 |
| R2. A text of something else is refused | `Header.admit` compares with the caller's own text | `HeaderRight.only-own`, `one-text`; `Controls.wrong-but-valid` |
| R3. A changed program is noticed | `Print.print-it` over `numbers` and `tree` | `run.py` part 4; `OtherPrint` refused; `Controls.literals-count` |
| R4. Damage is refused, in part: 3 of 2,657 deletions and 46 of 29,887 insertions pass for another place | `Check.closed` | `Check.one-changed`, `two-exchanged`; part 2 |
| R5. Refusal before any search | `Header` has no tree and no search | Its imports; `OpeningRight.refused-by` |
| R6. Limited length, and limited calls | `Header.within`; CA22M's `allow` | `Controls.long`; CA22M |
| R7. Any client, no central list | The record `Opening.Queries` | `Coins`, and `Controls.small` |
| R8. The format can change | `format`, first in the text and judged first after the spelling | `Controls.wrong-but-valid` |
| R9. One spelling | The comparison of the whole text | `only-own`; `Controls.not-a-text` |
| R10. Errors when compiling | `Running q`, `Print f g`, `back`, the macro's own error | The refused files |
| CA23O. An explicit choice for the first limit | `Header.First` | `own-exactly`, `as-wanted`; `Controls.first-limits` |
| CA23O. Mismatched, malformed, in range but different, overrun, repeated moves | | `Controls` |
| CA23O. The cost of reading, apart | | `run.py` part 5 |
| Design, section 10. A limit on all replays of one opened text (27 December) | `Funded`, which gives the names of CA23D, CA24A, CA24O and CA25T in one place | `FundedRight`; `FundedControls`; `DeclinedForgotten` refused; `agda/ca25t/run.py` |

## Audit classes

`Print`, `Check`, `Header`, `HeaderRight`, `Opening`, `OpeningRight`, `Coins`, `Controls`, `Funded`, `FundedRight` and `FundedControls` are verified core, `--safe --cubical-compatible`. `Program` is support, and `saved/Main` a driver with one postulate for input and output. No module declares a primitive or binds a builtin. `Print` uses Agda's reflection, which the core list has for `Link.Certify`.

## Decisions while building

**Compare the whole text.** `admit` reads the place, writes the text that the caller's query has there, and compares. So nothing about reading has to be right for `only-own`, and a wrong reason can't admit anything.

**The whole text gives 1.** The check number is searched for, and is below 229. The proof is two finite tables over the 97 remainders and 11 symbols, checked by computing.

**The print counts functions by the order of discovery.** Constructors can't be counted so: a program with `true` and one with `false` in its place would have one print.

**Stop at hidden code.** An `opaque` function looks like a postulate to reflection. A print that passed over it would stay the same when it changes. The same holds for a part that Agda hasn't solved when the macro runs (`NotSolved`). Literals count by their values, floats by their bits. The case for a word literal has no test: Agda 2.8 has no syntax for one, and stops with an internal error when a macro puts one in.

Section 9 of the design has the other differences.

**Opening with a credit stands beside `Opening`** (Tim, 27 December, after CA25T, #957). It adds a module and changes none. It is for one search alone.
