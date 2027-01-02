# CA39A. The minimum number of guards

The calculation in [the review](../REVIEW-AGDA-CA38.md#minimum-guards-from-the-requested-pairs) holds. At bound 30, asking for y = 1 requires **464 guards**. [Thirty](../../agda/clients/CA39A/Thirty.agda) checks the length of the actual list. At x = 1 through 29 the construction retains x + 1 results, and at 30 it retains 30. That gives 494 results, of which 30 are wanted.

## What is minimised

For any Boolean condition H, observe exactly 0 ≤ y ≤ x ≤ b. [Minimum.minimum](../../agda/clients/CA39A/Minimum.agda) returns a superset P, CA35B names for P, the list of pairs to delete and two proofs. Applying the guards gives H on the triangle. Any other condition M with CA35B.Fits at b and any list giving H from M has length at least this large. Each guard has unit cost. There is no restriction on the order, range or repetition of competing guards. This is a statement about pairs before evaluation of the rest of the bundle. It makes no assumptions about initial runtime decisions, fuel, answer order, multiplicity or final status, and predicts none of them.

## Why the construction works

[Depth.best](../../agda/clients/CA39A/Depth.agda) scans depths without storing a maximum. After k shifts the current condition at remaining bound n is H (n + k) y. Only rows with n positive are asked a question. The test `end` means that no requested point has depth greater than k. It includes y = 0. The test `skip` means that no positive y is requested at exactly k. Thus before the largest requested depth L the draw continues, also allowing a stop precisely at the positive stops D. At L it answers yes if asked. A shorter draw ends at zero. This implements the stated min(x,L) rule. The other draw selects exactly the active x values using CA35B.one-draw. CA35B.names? supplies a finite list because the constructed draws witness Fits.

The induction in `minimum-row` proves a stronger fact for the second draw. Each individual row has minimum size among answers covering the whole family. If no continuation is needed, one result suffices and CA35B.gives supplies the competitor's lower bound. Otherwise a later wanted point rules out answering yes. Any wanted positive stop rules out answering no. Shift the family by one question and apply the induction hypothesis, keeping the zero-ended rows out of the next question. `lower` sums over active rows. Competitors may keep other rows too.

[Count.partition](../../agda/clients/CA39A/Count.agda) splits this size into wanted and extra pairs. Each extra is listed once in descending x then descending y. The two bounded sums in `one-cut` show that a guard can reduce the total by at most one. Induction on the competitor's list and cancellation of the wanted count prove minimality. For an empty condition use the singleton (0,0) and delete it. With no guards, two applications of gives exhibit a surviving pair even at b = 0.

[Two](../../agda/clients/CA39A/Two.agda) proves both directions for CA38B.Guarded-by-two. Shorter lists admit padding at (0,1), outside the triangle. For the three-point tie the construction deletes (2,1). Continuing instead at depth 1 and deleting (2,0) also works. A minimum does not specify a preferred route.

## Evidence

Base `ab819a023895d5cc5451345a831ba019b23b910b` (#1761), [brief](../TASK-AGDA-CA39.md#ca39a) from #1762. All changes are private. [Trace](../trace/CA39A.md) maps declarations and controls. Local Debian checks used the Agda 2.8.0.2 Linux release and Cubical v0.9 with the project's safe flags and fatal warnings.

- From agda, `agda clients/CA39A/Thirty.agda` and `agda clients/CA39A/Two.agda` passed. Agda dependency graphs for those roots contain 134 and 137 modules respectively, covering all six roots, without Agda.Builtin.Strict.
- `python3 agda/caf3/gate.py propose` gave six core roots and one refusal. The inventory check against the base passed. The refusal reports UnequalTerms with “1 != 0 of type Nat”.
- The study group from `agda/scripts/check.sh` discovered and checked all seven files on a copy. Changing 464 to 463 in that copy failed with UnequalTerms, “464 != 463 of type Nat”. The trace check passed.
- Run `scripts/check-trace.sh`, `agda/caf2/run.sh roots $(grep '^clients/' agda/ca39a/roots.txt)` and `CLEAP_AGDA_BASE=ab819a023895d5cc5451345a831ba019b23b910b agda/scripts/check.sh` from the repository root. The local machine lacks Nix, so the pinned audit and full suite require CI or a Nix host.
