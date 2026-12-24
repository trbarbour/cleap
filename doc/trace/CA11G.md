# Step CA11G: a generated match and dependent bind (24 December)

Source: [CA11G](../TASK-AGDA-AFTER-474.md#ca11g) (PR 475). Report [`doc/reports/REPORT-CA11G.md`](../reports/REPORT-CA11G.md). Base `c524fd6`. New files only: `agda/clients/CA11G/`, `agda/test/refused/CA11G/`, the report and this page.

| Requirement of the brief | Met by | Verified by |
| --- | --- | --- |
| A generated case on a demanded computed numeral, with arms that search differently | `Programs.arms`, `selfArms`; the existing `shared` on a coin | Generator, unchanged; `Cases` sections 1 and 4 |
| Begin with an existing supported match | `Cases.shared-link`, `shared-in-two`, `shared-least` | Agda |
| A shared value in the continuation | `selfArms`: the arm reads the matched coin again | `self-three`; refused `SplitCoin` |
| The exact observer, and what it forces | `Match.force`, `Asks`, `observe-asks`, `demand-asks`, `whole-number` | `not-whole`, `asks-nothing`; refused `WholeObserver`, `AsksNothing` |
| Connection to the runtime's bind | `match-is-bind`, `Match.link`, for every certified match by `match-of`; `self-link` by reduction | Agda |
| `dependent≅` for the labelled source comparison, by a named translation | `Source.through-match`, `same-arm`; `Closed.yields-in-two` | Agda; instances in `Cases` |
| `dependent-least` for the final lookup | `labels`, `match-labels`, `yields-labels` | Agda |
| Two intermediate values, one result | `self-three` | Lists written by hand, by `refl` |
| Failing selected arm, unselected failure | `failing-three`, `unselected-three` | `refl`; refused `OtherArm` |
| Repeated identifier | `apart-zero`, `arm-continued`, `arm-alone`, `isn't-compatible` | `refl` |
| Unused failing binder; strict sequencing must fail | `unused-answers`, `half-answers`, `not-strict`, `not-strict-unused` | Agda; refused `StrictBinder` |
| If the general case is blocked, what is missing | `Boundary.pair-match-is-bind`; the source rules in the report, section 6 | Agda; the existing refusal `MatchOnPair` |
| Fixed sides or restart | `no-fixed-side`; `Cases` section 2 | Agda |
| Compatible core | The five roots | `agda/caf2/run.sh roots` |

## Decisions, and what was rejected

**The head as the intermediate value, not a number.** The brief speaks of a computed numeral, and `Link.Runs.observed` already treats one that is read to its end. A match doesn't read that far. With whole numbers the statement is false (`not-whole`).

**An equation between trees, not a correspondence.** The brief allows either. The equation is stronger, needs no function extensionality, and lets CA10G's theorem be used as it stands.

**The link is taken from the translation.** The alternative, one lemma for each generated function, would prove the same recursion each time and would leave open whether another match is covered.

**Any observer that asks, not the generated one alone.** It costs one record, and shows which property matters. A demand for nothing hasn't got it.

**No comparison half by half with the source.** The source's scrutinee includes what the arm demands behind the constructor. `demanded-in-all`, `forced-by-match` and `read-in-arm` show the difference on one program. `same-arm` states what does agree.

**No script of its own.** CAF2's audit of roots does what `agda/ca10g/closure.sh` did for CA10G.

## Left open

A source term for a match on a pair, with its demand rule. A general statement for a match behind a constructor. Order of answers.
