# Report: step REP198 (a lower bound from three tight faces)

31 December 2026 · Claude for Timothy Barbour · Brief `doc/TASK-LEAN-AFTER-1570.md` (PR 1635) · Base `d9903a84b871aaf2d4d1d959928b16f54725d6b1` · Lean 4.36.0

## Plan, written after a first look at 10 of the 85 arrangements

* **Baseline.** Seven fields need 1,961 tails or more, and four tight faces need 1,969 (step REP183). Step REP120 counts 85 arrangements of three tight faces up to names and direction.
* **Scope.** For each of the 85: the 799 tails of the three faces are there, and no other tail lacks one of the three fields. A linear program says how many tails with all three fields the open demands need.
* **First look.** 10 arrangements have bounds from 1,957.6 to 1,969.2. So the weakest one is probably no better than 1,961, and no uniform improvement is claimed before all 85 are known.
* **In Lean.** At least one arrangement with a bound above 1,961, with whole-number weights that the kernel checks. Preferably one theorem for any fields.
* **Budget.** At most 20 seconds in the kernel for each theorem. The weights of one arrangement may be stored; those of the others stay out of the repository.
* **Failure.** An arrangement whose program doesn't end is reported as open.
* **Controls.** A weight that is too large, a tail that isn't in the arrangement, and an arrangement that is compatible with fewer tails.
