# Step CA23J: an order of the request, or two demands that forbid one (26 December)

Source: `doc/TASK-AGDA-CA23.md`, CA23J. Report `doc/reports/REPORT-CA23J.md`. Base `ebae456899639f7dd39a180768dd92b1036548c9`. New files only, under `agda/clients/CA23J/`, `agda/test/refused/CA23J/` and `agda/ca23j/`, and the step's own `agda/caf3/inventory/CA23J.tsv`. Shared sources, earlier studies, `check.sh`, CI and the pin are unchanged. Nothing comes from a sibling study or an open branch.

| Requirement of the brief | Met by | Verified by |
| --- | --- | --- |
| Whether some permutation gives literal order at all paid splits, for a fixed fuel and covered keys | `Choose.chosen` | `order-or-cycle`, `none-chosen` |
| Constraints: the drawn key precedes every other still-open requested key | `Demand.Demand`, `Meets` | |
| Prove the equivalence | `literal-meets`, `meets-literal` | Accepted; the second for covered requests |
| Construct an order | `levels`, `Front.arrange` | `follows-paid`, `arrange-same` |
| Construct a cycle | `Demand.Opposed`, from `joined` | `two-demands`, `never-paid`, `cycle-refuses` |
| Begin with distinct requested keys and explicitly address presets | Repeated keys and presets are in the theorem | `twice`, `three-preset` |
| The opposite y/z priorities of the three-bit tree | `three-opposed` | `three-chosen`, `three-refused`, `OppositeDemands` |
| Zero fuel | `three-chosen`, first part | By computation |
| Unreachable branches | `unreachable` | By computation |
| One unused key | `unused`, `unused-before` | By computation; `UnusedKeyBetween` |
| Refute treating order on returned values as evidence | `Rising-results-suffice`, `no-order-of-sevens` | `not-rising-results`; 288 requests of `run.py` |
| Whether an order for higher fuel works at smaller fuel | `with-less` | Accepted; `not-more-fuel` refutes the converse |

## Audit of the roots

`CA23J.Demand`, `CA23J.Front`, `CA23J.Choose` and `CA23J.Controls`, each at `clients/CA23J/<name>.agda`, are in the class verified core, with the options `--safe --cubical-compatible` under the library file's `--safe -W error`. `CA23J.Program` is executable support, though it needs no weaker option: it reads and prints text, and no theorem is about it. `ca23j/Main.agda` is the driver, with the study's only postulate, input and output. No module declares a primitive or binds a builtin. The files under `test/refused/CA23J/` are tests that must fail, and no root imports them.

## Decisions, and what was rejected

**Read the order off the tree, not off a graph of demands.** Sorting a general graph needs a search for a cycle and an argument that a long enough walk repeats a key. Here all paths must draw the same key at the same depth, so a cycle has two keys, and it is found where the lists of two branches part.

**The answer carries its evidence.** `levels` returns the list with a proof that the paid splits follow it, or the two splits. There is no second function that has to agree with it.

**Move positions, not keys.** All positions with a key go to the front together. So the result is a permutation of the request also where a key is requested twice, and distinct keys are no hypothesis.

**The obstruction speaks of splits, not of the request.** That is why it forbids every request, also with more or other keys.

## Left open

The same question for the successful rows alone. How far a request is from literal order if there is none.
