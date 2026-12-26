# Step CA23H: a page of the table by path (26 December)

Source: `doc/TASK-AGDA-CA23.md`, CA23H. Report `doc/reports/REPORT-CA23H.md`. Base `ebae456899639f7dd39a180768dd92b1036548c9`. New files only, under `agda/clients/CA23H/`, `agda/test/refused/CA23H/` and `agda/ca23h/`, and the step's own `agda/caf3/inventory/CA23H.tsv`. Shared sources, earlier studies, `check.sh`, CI and the pin are unchanged. Nothing comes from a sibling study or an open branch.

| Requirement of the brief | Met by | Verified by |
| --- | --- | --- |
| Read a contiguous slice of CA21G's full by-path order | `Page.page` | `Exact.page-places`, for every offset and length |
| Skip disjoint subtrees | `places-in`, `rows-in` | `run.py`: steps in the tree and through rows |
| Enumerate only the portion requested | The length is looked at first | The solver is entered 0 times; `empty-page` |
| Equality to taking and dropping from CA20C's actual table | `page-rows` | Accepted for all covered requests |
| Route and fate agreement with repeated selection | `page-selects`, `page-fates` | Accepted; `one-at-a-time` |
| Use coverage explicitly | The hypothesis `Covers` | `needs-coverage` refutes the statement without it |
| Empty windows | `empty-page` | By computation |
| A page crossing a split | `across`, `across-list` | By computation; `not-stale`, `StaleOffset` |
| An offset past the end | `past-the-end` | By computation |
| Unused keys | `unused-page` | By computation |
| A cut | `cut-page` | By computation |
| Compare repeated selection, list traversal and slicing with identical numbers of requests and matched output forcing | `run.py`, `counted` and `measured` | Each way prints the same pages; `recorded.txt`, `times.txt`, `raw.csv` |
| Allocation and time spent computing block sizes | `run.py`, request `d` | `times.txt`: the sizes alone |

## Audit of the roots

`CA23H.Page`, `CA23H.Exact` and `CA23H.Controls`, each at `clients/CA23H/<name>.agda`, are in the class verified core, with the options `--safe --cubical-compatible` under the library file's `--safe -W error`. `CA23H.Program` is executable support, though it needs no weaker option: it reads and prints text, and no theorem is about it. `ca23h/Main.agda` is the driver, with the study's only postulate, input and output. No module declares a primitive or binds a builtin. The files under `test/refused/CA23H/` are tests that must fail, and no root imports them.

## Decisions, and what was rejected

**A list of sizes that goes down with the page, not a count at each step.** CA21G's `block` counts the open requested keys anew. Coverage says that a paid split takes exactly one of them, so the next size is the next element of the list. The price is a lemma, `one-fewer`, that CA21G didn't need.

**An empty list of sizes gives an empty page.** It can't happen under coverage. A size that is made up there would hide a request that doesn't cover the tree.

**`take` and `drop` as the specification.** Pages that follow each other then join by a law of lists.

**The first position that is refused ends repeated selection.** Positions past the end are all refused, so nothing is lost by it.

## Left open

A page of the successful rows only. The count at the root is quadratic in the number of different keys.
