# V29 — Validate every remaining arm of the current G3 exception

24 December 2026 · Claude Code, Lean · Ready in parallel · [Common instructions and base](STREAMS.md#lean-work-after-rep1) · [Integration checks](CHECKS.md)

## Goal and ownership

Complete independent comparison of the current list-filter class. [V27](reports/REPORT-V27.md) covers the call-bearing arm and [V28](reports/REPORT-V28.md) the Boolean matcher. The class still checks the other arms of the unit's own `G` and its fuel function `L`. A faulty class check must no longer suffice to grant the exception. Follow L20, D34 and Q25.

Own the validator changes in [PairTarget](../Cleap/Meta/PairTarget.lean), new `Cleap/Bridge/V29*.lean` and the minimal wiring of existing writers and fixtures. Use [IsFilterG and IsFilterL](../Cleap/Bridge/V20Filter.lean), [the current checks](../Cleap/Bridge/V21Read.lean), [V27Write](../Cleap/Bridge/V27Write.lean) and [V28Write](../Cleap/Bridge/V28Write.lean). Coordinate a queue slot for validator edits. No new exception, class or change to generated program semantics. Do not make REP2 depend on this validator.

## V29.1 — The remaining level arms

1. Record the current accepted units, exceptions, reasons and audit profiles. Identify every fact currently checked by `checkArms` and `fuelFault`. For each name the independent comparison that will enforce it.
2. Write the expected non-`cons` alternatives from fixed class equations, independently supplied names, parameters and types. Do not obtain the intended term by inspecting the candidate body or copying the old decision. Preserve V27's check on `cons` and the operation-use constraint. Check exactly one alternative per required constructor, no extras, the correct discriminant and the absence of surrounding computation.
3. Check nil, choice, failure, hole, guard and cut. In particular preserve the choice identity, arities and index, the guard arguments and continuation, and the lower-level continuation passed to narrowing. Ensure calls cannot be hidden in a newly checked alternative. Derive the required function list from the unit and checked uses, independently of what the writer offers.
4. Use the validator's existing unfolding-equation reader and syntactic comparison where sufficient. Retain its documented tolerance for binder names, metadata and presentation marks. No extra reduction that can erase a duplicated call. Keep the class diagnostic for useful messages.

## V29.2 — The unit's own fuel function

Require the correct `u.L` for the checked `u.G`, even if it is absent from the writer's list. Validate both fuel constructors. At zero invoke G once at zero with the cut continuation. At successor n + 1 invoke G once at n + 1 with the recursive continuation using L at n. Check argument order, supply, predicate and input. Distinguish these functions from the already checked matcher levels `M.L` and `M.G`. Reject a same-typed substitute from a different unit.

## V29.3 — Demonstrate independence

Build a test-only path that bypasses the corresponding old class decision, first separately and then both together. Prove a good fixture reaches and passes the new comparison in each mode. Show that a faulty fixture actually reaches the intended check. A failure of elaboration or an earlier unrelated refusal is not evidence for this comparison. Never expose a bypass through production configuration.

| Mutant family | Minimum controls |
| --- | --- |
| Non-call arms | Change nil, exchange failure and cut, alter a choice identity or index, drop or replace a guard, change the hole continuation. Leave `cons` and both Boolean matcher functions untouched. |
| Execution | Insert an extra well-typed call whose value is discarded, and a different supply. Include at least one mutant agreeing on a small value observation. |
| Fuel | Replace the zero continuation, change the level passed to G, lose or duplicate the call, use another compatible function, or ignore the lower continuation. Use kernel-accepted fixtures where possible. Separate mutations Lean already rejects. |
| Incomplete writer | Omit a required function or constructor, repeat one, add an unexpected arm or supply the wrong unit. Test the comparison of names as well as bodies. |
| Compatibility | Rerun the V26–V28 mutants and the existing positive units. Compare before and after verdicts and diagnostic quality. Include benign binder renaming. |

In the report give a trust table before and after. Separate the writer, the reader of unfolding equations, the comparison, completeness of the required list, dispatch, the class's obligation and its proof. For each old check claimed redundant, justify why passing the new comparison entails the relevant old condition and document any stricter refusal. A finite mutation suite alone cannot establish that implication. Retain an old check in the trust list where coverage remains uncertain. Keep execution events distinct from source choice demands and compiled costs.
