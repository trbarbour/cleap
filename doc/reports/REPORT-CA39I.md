# CA39I — Checking a transcript tail by replay

A saved text can anchor a replay. It does not record which pages the user asked for afterward.
Keep the commands and the extent of each interrupted write independently. With those inputs
one can check the rows in order, transition numbers, statuses and the intervening non-page lines.
The format on screen is unchanged.

## What to keep

Use the same CA38T.Recorded.History parameters throughout. Supply the query implementation
and query, first limit, layout of the old release and layout of the display. Assume a single
owner, honest releases and the initial layout evidence required by History. Choose the
command boundary just after the last independently confirmed saved text, retaining its exact
owner state (text and number). With no such text start at nothing-yet. Confirmation includes
the prefix up to this boundary. A successful parse alone does not confirm its earlier pages.

For each command in order keep its release and policy, store, text limit, allowance, believed
text and ordered requests including both answer limits and transition quotas. Keep whether
the command completed. At an interruption keep the count of complete lines from that command
and the resume number. This design trusts these records. Do not infer them from the tail
being tested. Recovery by layout in CA38I.Resume does not use the restart text limit.
Discard any incomplete final line before checking. An interrupted command can have zero
complete lines. A stop just after a saved line can also restart with a sealed text, so the
anchor must be the actual owner after recovery.

## Correctness

[Replay](../../agda/clients/CA39I/Replay.agda) runs CA37T.Owner.perform, reads the exact
CA38T.Recorded.says lines, updates the owner and compares CA38J.printed-all to the candidate.
[Right](../../agda/clients/CA39I/Right.agda) works backwards by a chosen number of commands
from any genuine History. A depth at least its length selects the beginning. The depth
is a proof parameter for choosing a boundary. No history proof or prefix text is used
as input to check.

* ReplayOf gives the genuine anchor, the command plan and the splitting equality. For a
  whole command, owner relates held-after to the owner in the new log. For a stop,
  recovers identifies the prefix even at a character cut. Cancelling the prior lines
  and taking exactly the retained count gives the same list. The resume equality supplies
  the owner for the next step.
* reconstructed puts the replayed suffix back after the prefix. The resulting list is
  equal to the entire genuine list, so CA38T.Recorded.its-rows and its-end apply with
  their original premises. Repeated rows remain repeated.
* accepts proves the genuine display passes. unchanged requires every accepted candidate
  to have the same sequence of character codes, including line endings. The comparison is
  against CA38J's character model. Relating this to driver strings has the same assumptions
  as CA38T.Displayed.

Changing both the evidence and the tail is outside this guarantee. In particular a forged
stop before the last page can explain a deletion. Passing the test does not identify a
query from the pages.

## Work

For C replayed commands and L retained lines the definition has C applications of perform.
Budget for the entire stopped command, even when its retained part is empty. Bound search
transitions per command by the sum of requested page quotas plus the allowances for reopening
the saved search (the incoming cursor for as-needed, otherwise the sum of the explicit list).
CA22M.Client.step caps each allow by its remaining distance. The first command from nothing-yet
has no reopening cost. Sum these budgets across commands, including repeated reconstruction
from the start. A long prefix can therefore be expensive even with just one page to verify.
A transition is a search step, with no constant time assumption on its internal work.

Taking prefixes traverses at most L retained lines in total. The simple accumulating append
can traverse up to C × L list cells. In addition to formatting, comparison reads at most
the length of the shorter character list plus one end test. These are source-level counts
assuming shared results. There is no compiled timing claim.

## Closed cases and checks

[Controls](../../agda/clients/CA39I/Controls.agda) uses the bundle instance, old bare
layout, list storage, first limit zero, text limit 90 and as-needed reopening.

| Input | Replay |
| --- | --- |
| (1,4,1), one answer within 99 | Accept 0,1 at 20 cut. Reject 19 or exhausted. |
| Same, then nine within 5 and nine within 99 | Accept the empty page at 25 cut and 2,0 at 40 exhausted. Reject deletion of just the middle page. |
| Same, complete first command, then nine within 99 | From saved text at 20 accept there followed by 2,0 at 40 exhausted. The tail budget is 20 + 99, independent of the first page quota. |
| (2,7,1) and (3,7,0), one within 99 | Both accept 4,0 at 29 cut. CA38T.Controls.one-goes-on and another-goes-on show different continuations. |

Base #1761, [assignment #1762](https://github.com/trbarbour/cleap/pull/1762).
From the root with Agda 2.8.0.2 and the project's libraries available, run

```sh
for root in $(cat agda/ca39i/roots.txt); do agda -W error "agda/$root" || exit 1; done
agda -W error -i agda/test/refused agda/test/refused/CA39I/Changed.agda
base=ab819a023895d5cc5451345a831ba019b23b910b
python3 agda/caf3/gate.py inventory --base "$base"
scripts/check-trace.sh
agda/caf2/run.sh roots $(cat agda/ca39i/roots.txt)
CLEAP_AGDA_BASE=$base agda/scripts/check.sh
```

The three safe Cubical-compatible modules passed. The dependency graphs of Controls and
Right include Replay and no Agda.Builtin.Strict. Changed failed only after its passing
neighbour with UnequalTerms, false != true of type Bool. Requiring acceptance of the
missing line in a disposable copy gave the same error. Inventory and trace passed.
The last two commands need Nix and gave no local verdict. CI must check the audit
and discovery of the refusal.
