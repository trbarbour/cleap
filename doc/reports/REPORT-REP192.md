# Report: step REP192 (absent lists of three and four fields)

31 December 2026 · Claude for Timothy Barbour · Brief `doc/TASK-LEAN-AFTER-1570.md` (PR 1635) · Base `d9903a84b871aaf2d4d1d959928b16f54725d6b1` · Lean 4.36.0

## Plan, written before the measurements

* **Baseline.** Step REP150's `no_near` already excludes the lists of four fields of which one or two aren't in `p`: 24 + 36 of the 72 cases. The 12 with one common field are open.
* **Scope.** Prove those 12, and state all 72 in the common wording `Only`. A search that reaches its limit proves nothing.
* **Checker.** Two absent lists that are known need no sets of open lists. So a state can be three numbers, and a word is refused by one comparison.
* **Budget.** At most 20 seconds in the kernel for each theorem, and at most 5 minutes for all of them.
* **Failure.** If a class has no certificate within the budget, the report names it and `Only` isn't claimed.
* **Controls.** The same certificate with a wrong count at one deletion; a table that shows that the search doesn't refute what is possible.
