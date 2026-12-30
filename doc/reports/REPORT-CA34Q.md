# Report: step CA34Q (derived places for a draw that depends on another)

29 December 2026 · Claude for Timothy Barbour · Brief `doc/TASK-AGDA-CA34.md` (PR 1439), CA34Q · Trace [`doc/trace/CA34Q.md`](../trace/CA34Q.md) · Base `d6949955981e449561bedf41a63a8f6e466423f3` · Sources [`agda/clients/CA34Q/`](../../agda/clients/CA34Q), [`agda/test/refused/CA34Q/`](../../agda/test/refused/CA34Q), [`agda/ca34q/`](../../agda/ca34q)

## 1. Answer

**CA34B's description of draws fits the dependent draw as well.** For CA19F's `bundle`, `sites` finds the three draws, at the places that CA34A read off by hand (`as-by-hand`). Names made from the description are CA34A's names (`same-names`). So there is an end-to-end result: from the evidence that `derive` makes to the rows, order and status of the search, at every supply, for all of CA34A's questions (`derived`).

**CA34B's translation for independent draws doesn't fit, except where only one branch asks about y.** "y isn't v" can be given if the answers settle x, or if x is at most 1 (`x-settled`, `at-most-1`). With two branches it fails, and no other names would help: `two-branches-fail`.

## 2. The description

| Draw | Place | Bound in the description |
| --- | --- | --- |
| x | `left (left s)` | the numeral b |
| y | `left (left (right s))` | **the draw of x itself**, as a lifted number |
| z | `left (left (right (right s)))` | the numeral c |

- The dependency shows in the bound (`bounds`). It isn't a numeral for any b above 0 (`no-numeral`), and CA34B's theorem asks for one.
- The names of the three draws are still separate, and that comes from the evidence (`separated`). A dependent bound doesn't disturb it.
- **CA34A's question "is y equal to x less k?" needs no bound.** It's the k-th question of the description, `question σ k`. The bound is needed only to translate "is y v?".

## 3. Where the independent interface works

An answer "y isn't v" is meant for every branch (`as-meant`). CA34B's names for it need a bound u for y, and are the right ones in the branch x = u. `one-branch` proves the whole outcome, at every supply, if x can only be u or 0. In the branch x = 0 nobody asks about y.

This holds for any answers about x and y, any target, any bound of z and any fuel.

## 4. Where it fails

**The smallest case has the branches x = 1 and x = 2, and the answer "y isn't 1".** Rows are (x + y, z), and z is 0 here:

| Target | Paid by x, y | Meant | Names with u = 1 | Names with u = 2 |
| ---: | --- | --- | --- | --- |
| 4 | 1, 1 | nothing | nothing | **(2, 0)** |
| 7 | 2, 2 | (4, 0) | **nothing** | (4, 0) |

The question "is y 1?" of the first branch has the same name as "is y 2?" of the second (`one-name`).

`two-branches-fail`: at any supply, no list of decisions gives what is meant for every target. The proof uses the targets 2, 4 and 7 and goes through the 81 states of the four questions. With b = 1 there is only one branch with a question, and `at-most-1` proves that it works. So two branches are needed for a failure.

**So a dependent draw needs an interface of its own,** with questions relative to x, and a description alone doesn't decide what its questions mean.

## 5. Controls

- By hand: what is meant, and both bounds (`meant`, `either-bound`).
- **Three refused files,** each with an accepted twin: `NumeralBound`, `SecondBranch` and `OtherBranch`.

## 6. Limits

- One program with one dependent draw. The description would list deeper chains, but nothing is proved about their questions.
- The theorems are about the plain search of the offer's tree, as in CA34A.
- No program was compiled and nothing was timed.

## 7. Reproducing this

- The audit: `agda/caf2/run.sh roots $(cat agda/ca34q/roots.txt)`. Inventory: `agda/caf3/inventory/CA34Q.tsv`.
- The study's whole check: `CLEAP_AGDA_BASE=d6949955981e449561bedf41a63a8f6e466423f3 agda/scripts/check.sh`. CI runs all of it.
- No unresolved assumption. CA34A and CA34B are used as landed.
