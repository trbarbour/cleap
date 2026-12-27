# Step CA25H: pages in the order of the request, as fuel grows (26 December)

Source: `doc/TASK-AGDA-CA25.md`, CA25H. Report `doc/reports/REPORT-CA25H.md`. Base `a5558f9c4fc1f028983c2952829f9404ea8a0f84`. New files only, under `agda/clients/CA25H/`, `agda/test/refused/CA25H/` and `agda/ca25h/`, and the step's own `agda/caf3/inventory/CA25H.tsv`. Shared sources, earlier studies, `check.sh`, CI and the pin are unchanged. Nothing comes from a sibling study or an open branch.

| Requirement of the brief | Met by | Verified by |
| --- | --- | --- |
| The exact correspondence as fuel grows | `Exact.at-place`, `refreshed-slice` | The proofs; `run.py`, engines `u` and `r` |
| The stable coordinates | `the-rows`, `same-rows`, `final` | `one-unit` to `three-units`, `wide-page` |
| The possible changes of route and fate | `Changes`, `fate-changes`, `halted-grows`, `halted-spent` | `each-change` |
| Does equality of row positions need coverage? No | `same-rows` | `uncovered` |
| Where the interpretation as all completions does | `completions-at` | `uncovered` |
| A shift after filtering successes | `successes`, `winners-stay` | `success-shift` |
| A case that disagrees with the path page | CA23H's `page` | `path-page-moves`, `request-page-stays`; `PathPage`; `run.py`, engine `p` |
| A client that updates a page without revisiting finished rows | `Follow.opened`, `refreshed`, `seen` | `refreshed-opened`; `recorded.txt` |
| Smallest negative control and a passing neighbour | `started-again`, `new-part` | `not-again`, `not-new-part` and their neighbours; the refused files |

## Audit of the roots

`CA25H.Follow`, `CA25H.Exact` and `CA25H.Controls`, each at `clients/CA25H/<name>.agda`, are in the class verified core, with the options `--safe --cubical-compatible` under the library file's `--safe -W error`. `CA25H.Program` is executable support, though it needs no weaker option: it reads and prints text, and no theorem is about it. `ca25h/Main.agda` is the driver, with the study's only postulate, input and output. No module declares a primitive or binds a builtin. The files under `test/refused/CA25H/` are tests that must fail, and no root imports them.

## Decisions, and what was rejected

**The saved page keeps the waiting draw.** To keep only the end and start a halted row again with all the fuel was rejected: it is right, but it pays for the old draws again. To start again with the new units only is wrong, and the control shows it.

**An equation between saved pages, not only between what is seen.** So updates can be repeated, and no invariant has to be carried.

**The new walk is proved equal to CA20C's `fate`,** and doesn't replace it. The table and the slice of CA24L stay the specification.

**The successes as a list with some members left out.** `Within` says that the old winners stay in order. Equality of beginnings would be false.

## Left open

Skipping finished rows altogether. Sharing the work of rows with the same path. A stored format for a saved page.
