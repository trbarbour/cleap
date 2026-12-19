import Cleap.Bridge.B6ViewAfter

/-!
# Cleap.Bridge.B7Evidence: reusable evidence, counted once (step B7, B7.6, Y8)

doc/TASK-B7.md Y8. A hand item is reusable when an explicit annotation says so
(`@[logic_evidence reusable]`); a function-valued parameter does not make it so. `filtView_laws`, the
laws of a generic view builder (`Cleap.Bridge.B5Tests`), is annotated, and step B6's two queries of
supplied views, `oneTwoB` and `oneB6`, both use it. The census counts each query's uses apart from
the reusable declarations, each counted once; estimates stay labelled.
-/

/--
info: Cleap.Bridge.B5Tests.oneTwoB: by hand for the query 9, uses of reusable items 2
Cleap.Bridge.B6View.oneB6: by hand for the query 8, uses of reusable items 2
reusable declarations, each counted once: 2 [Cleap.Bridge.instFaithfulNNat, Cleap.Bridge.B5Tests.filtView_laws] (estimated where no `@[logic_evidence]` states it)
-/
#guard_msgs in
#logic_evidence_census Cleap.Bridge.B5Tests.oneTwoB Cleap.Bridge.B6View.oneB6
