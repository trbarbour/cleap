# CA39M — The first and last gaps of three

[Brief #1762](https://github.com/trbarbour/cleap/pull/1762) · [Trace](../trace/CA39M.md) · [Proofs](../../agda/clients/CA39M/)

A gap of three means the observed search could end three transitions
later, with no possible end one or two transitions later. It may end here.
We start with **no initial decisions**, as in CA37M.first-moves, and count
the first reply among the observations. A silence is an observation too.

| Initial limit | First gap of three | Last gap of three |
| --- | ---: | ---: |
| 0 | 1 | 1 |
| 1 | never | never |
| 2 | 7 | 9 |
| F ≥ 3 | 2F + 3 | open |

The first two lines are CA38M's. The table describes possibility over
searches with the given observations. It does not give replay credit or a
deadline for the search actually in hand.

## The lower bound

CA38M.Gap.near reduces a later ending to a place one or two transitions
from the end, or to an empty current round with precisely one choice
waiting. Only the latter needs work. The conversion in First.reduce uses
the actual CA37M membership proof and the rule that an ending after one
transition can also be delayed until two.

Suppose the current round still has d subtrees, each with limit at least
n, and none is waiting. Early.early allows at most d + 2n + 1 observations
from here. Taking a subtree decreases d. Staying uses a silence. Opening
a choice adds one place but can lower the common limit by one. In each
case the remaining allowance suffices for induction on the trace.

At the first deferral n must be zero. After it, if d places remain,
there are at most d + 1 observations left. At least d are needed because
one transition removes at most one place. Instead of deferring, keep
the current subtree. With exactly d observations, consume one place at
each. With d + 1, consume answers up to the first silence, keep the
front place there and consume all remaining observations. An all-answer
suffix of that length could not have occurred. Spare.spare leaves exactly
one place on this alternative run.

After the first transition a continuing search with F positive starts
with two places at F − 1. The allowance is 2F + 1 more observations,
so no gap of three occurs through 2F + 2. First.attained counts the
landed CA38M.Tight witness including its first silence. It has F + 1
silences, an answer, a silence and F answers.

## Why limit two has a last example

A run reaching the single waiting choice may have changed rounds.
After that first change every limit is zero and there is initially no
waiting choice. CA38M.Zeros.instead then provides a run leaving a single
ordinary place. Otherwise the two initial places of limit one can supply
at most four leaves. At least one must have been deferred. Rounds.bounded
tracks the number of possible leaves plus one if anything waits. In this
case **at most three answers** occur in the entire trace.

The finite check in Ten considers the nine observations after the first
silence, branching with CA37M.from-each. It ignores impossible prefixes.
If k answers out of three are still available, for each i from zero to k
there is a reachable state with no waiting choices and either i + 1 or
i + 2 current places. For any later suffix with i answers, keep the
front place on every silence and take one on each answer. Continue.follow
therefore leaves one or two places for an arbitrarily long suffix.
The finite check does not put a length bound on that suffix.

With 0 for silence and 1 for an answer, `000100011` gives the last gap
of three. Inserting a silence to get `0001000011` gives two. An immediate
answer ends the search. An observation after that answer is impossible.

## Reproduction

Base #1761 with Agda 2.8.0.2 and project libraries available.
From the repository root run

```sh
for f in $(cat agda/ca39m/roots.txt); do agda -W error "agda/$f" || exit 1; done
agda -W error agda/test/refused/CA39M/Nine.agda
base=ab819a023895d5cc5451345a831ba019b23b910b
python3 agda/caf3/gate.py inventory --base "$base"
scripts/check-trace.sh
agda/caf2/run.sh roots $(cat agda/ca39m/roots.txt)
CLEAP_AGDA_BASE=$base agda/scripts/check.sh
```

Cutoff and Controls checked with fatal warnings, covering all nine core
modules. The proof graph contains no Agda.Builtin.Strict. In a disposable
copy, reducing the finite window from nine to eight after the first
observation failed with `false != true`. The refusal passed the ten-step
neighbour and failed at nine with `3 != 2 of type Nat`. Inventory and trace
passed. The roots wrapper and full audit need Nix and are left to CI.
