# Step CA25L: two general denominations (26 December)

Source: `doc/TASK-AGDA-CA25.md`, CA25L (PR 927), and Tim's request of 26 December, 19:22 UTC. Starting commit `a5558f9c4fc1f028983c2952829f9404ea8a0f84`. Report `doc/reports/REPORT-CA25L.md`. New files only, under `agda/clients/CA25L/`, `agda/test/refused/CA25L/` and `agda/ca25l/`, with their lines in `agda/caf3/inventory/CA25L.tsv`. Shared modules, earlier studies, the generator, `check.sh`, CI and the pin are unchanged.

| Requirement of the brief | Met by | Verified by |
| --- | --- | --- |
| The price direction for positive coefficients, with the landed draw prices | `Direction.dearer`, `cheaper`, `rises`, `falls`, on `CA24G.Price.price` | Agda, for all inputs |
| Its use for the search | `Draws.request₂`, `by-price`; `Right.small-first-line`, `large-first-line` | The same |
| Differences between arbitrary solutions | `Direction.apart` | The same |
| Bounded solutions in draw order | `Enumerate.line₂`; `Right.line₂-lists` | The same |
| Non-coprime coefficients, empty lines, zero coordinates | `Right.step-least`, `up`; `Controls.divisor`, `multiple`, `edges` | Agda; `refl` |
| Equality | `Special.equal-request`, `equal-none`; `Controls.equal-hole` | The same |
| The relation of the unit coefficient to CA24G | `Special.unit-request`, `unit-line`, `unit-front` | Agda, for all inputs |
| A strict increase rejected with an actual tie | `Controls.tie`, `not-strict`; refused `StrictRise` | Agda; Agda's error |
| A negative control with a passing neighbour | `Controls.front-wrong` and `front-same`; refused `EveryMultiple` | The same |

## Audit classes

| Path | Class | Builtins beyond the core list |
| --- | --- | --- |
| `clients/CA25L/{Draws,Direction,Enumerate,Right,Special,Controls}` | Verified core | None |
| `test/refused/CA25L/*` | Refused | None |

No module declares a primitive or binds a builtin (PR 756).

## Decisions, and what was rejected

**The step is the least number that works, and not `d` divided by a gcd.** Minimality is all that the proof of completeness uses. A gcd would need its own theory, and nobody asks for its value.

**One proof of the direction, used twice.** For the larger coefficient first the draws are exchanged. The price is the same sum.

**Uniqueness of the ordered list** (`one-list`) connects the enumeration, CA24G's line and the line for equal coefficients. So no two enumerations are compared step by step.

## Left open

The exact condition for a tie, in terms of the gcd. Three coefficients.
