import Cleap.Bridge.AddRefRec
import Cleap.Bridge.M170Value
import Cleap.Tests.M163ATests

/-!
# Cleap.Tests.M170Tests: requested values, read by coefficients (step M170)

doc/reports/REPORT-M170.md; doc/trace/M170.md. `bounded` and `mixed` are step M163's; `early`, `hidden`, `same` and `choice` are step M154's; `three` is step M143's.
-/

open Cleap.Std (N)
open Cleap.Source (Ctx Tm Total Derives)
open Cleap.Bridge
open Cleap.Bridge.NegTable

namespace Cleap.Tests.M170Tests

open Lean Meta Elab
open Cleap.Bridge.NegFind (Direct Target)
open Cleap.Bridge.M170Value (Place)
open Cleap.Tests.M154Tests (replied runE runH runS runC runM)
open Cleap.Tests.M163Tests

/-- The reply with the reader in each of the three places, which must be the same. -/
def asked (e : Term) : TermElabM String := do
  let [t, t', t''] ← [Place.fallback, .second, .every].mapM fun p => return (← replied e fun a => M170Value.respond p a).text | throwError "three places"
  unless t = t' && t = t'' do throwError "{e}: the places differ:\n{t}\n{t'}\n{t''}"
  return t

/-- Whether the kernel accepts `d` as an answer to `e`. -/
def verdict (e : Term) (d : Direct) : TermElabM String := do
  let t ← Target.of (← NegShow.ask e NegFind.findCmd)
  return match ← NegFind.confirms? (← M170Value.claim t (← t.known) d) with
    | none => "accepted"
    | some .refused => "refused"
    | some w => s!"{repr w}"

/-! ## The number that was just displayed

`Cleap/Tests/M163ATests.lean` ends with this pair: the command displays 6 and leaves "is 6 a result?" open. -/

/--
info: has a result: 6, with x = 2 and x#2 = 2
asked back, the same reply
---
info: this value is excluded, since these can't hold together:
  guard 1: 3 ≤ 2·x
  guard 3: 2 ≤ x#2
  the requested value: 2·x + x#2 ≤ 5
found by a search over whole numbers, not with the table, and checked by the kernel on the query itself
---
info: this value is excluded, since these can't hold together:
  guard 2: 2·x + x#2 ≤ 6
  the requested value: 7 ≤ 2·x + x#2
found by a search over whole numbers, not with the table, and checked by the kernel on the query itself
-/
#guard_msgs in
run_elab do
  let shown := (← replied (← `(bounded.replyAny (Request.any (bounded.input 3 6)) runB)) fun a => NegFind.respond a).text
  let back ← asked (← `(bounded.reply (Request.value (bounded.input 3 6) (.ofNat 6)) runB))
  logInfo m!"{(shown.splitOn "\n").head!}\nasked back, {if shown = back then "the same reply" else back}"
  -- Its neighbours are no results.
  for v in [5, 7] do logInfo (← asked (← `(bounded.reply (Request.value (bounded.input 3 6) (.ofNat $(quote v))) runB)))

/-! ## A value between two results, a name for two sums, an unknown after a guard, and two unknowns with one name -/

/--
info: this value is excluded, since these can't hold together:
  guard 1: 3 ≤ a
  the requested value: 3·a + 2·b ≤ 10
  the requested value: 10 ≤ 3·a + 2·b
found by a search over whole numbers, not with the table, and checked by the kernel on the query itself
---
info: has a result: 11, with a = 2 and b = 1
found by a search over whole numbers, not with the table, and checked by the kernel on the query itself
---
info: has a result: 9, with b = 2 and b#2 = 5
found by a search over whole numbers, not with the table, and checked by the kernel on the query itself
-/
#guard_msgs in
run_elab do
  logInfo (← asked (← `(M154Tests.early.reply (Request.value (M154Tests.early.input 5) (.ofNat 10)) runE)))
  logInfo (← asked (← `(M154Tests.hidden.reply (Request.value (M154Tests.hidden.input 3 11) (.ofNat 11)) runH)))
  logInfo (← asked (← `(M154Tests.same.reply (Request.value (M154Tests.same.input 3) (.ofNat 9)) runS)))

/-! ## What stays with the table: a choice, a `match` and an undefined input. The reply is the command's, whole -/

/--
info: asked the query's table, as `#logic_neg_show` does, since the query isn't a plain list of guards with a sum as its result:
---
info: asked the query's table, as `#logic_neg_show` does, since the query isn't a plain list of guards with a sum as its result:
---
info: asked the query's table, as `#logic_neg_show` does, since an input isn't defined:
-/
#guard_msgs in
run_elab do
  let es := #[← `(M154Tests.choice.reply (Request.value (M154Tests.choice.input 2) (.ofNat 1)) runC), ← `(M154Tests.mixed.reply (Request.value (M154Tests.mixed.input 2) (.ofNat 1)) runM),
    ← `(bounded.reply (Request.value (Cleap.Source.Env.cons .bot (.cons (.ofNat 3) .nil)) (.ofNat 6)) runB)]
  for e in es do
    let t ← asked e
    unless t = (← replied e fun a => NegFind.respond a).text do throwError "{e}: another reply than the command's"
    logInfo (t.splitOn "\n").head!

/-! ## What the command reads today has the same reply, and so has any result -/

/-- info: 6 replies, the same as the command's -/
#guard_msgs in
run_elab do
  let es := #[← `(Cleap.Tests.M143Tests.three.reply (Request.value (Cleap.Tests.M143Tests.three.input 2) (.ofNat 6)) Cleap.Tests.M143Tests.run3),
    ← `(Cleap.Tests.M143Tests.three.reply (Request.value (Cleap.Tests.M143Tests.three.input 2) (.ofNat 5)) Cleap.Tests.M143Tests.run3),
    ← `(Cleap.Bridge.M5Client.sum2.reply (Request.value (Cleap.Bridge.M5Client.sum2.input 2) (.ofNat 3)) Cleap.Tests.M143Tests.run2),
    ← `(Cleap.Bridge.M7Client.twice.replyAny (Request.any (Cleap.Bridge.M7Client.twice.input 2 5)) ⟨0, Cleap.Bridge.defaultSchedule, 2⟩),
    ← `(M154Tests.early.replyAny (Request.any (M154Tests.early.input 5)) runE), ← `(M154Tests.choice.replyAny (Request.any (M154Tests.choice.input 2)) runC)]
  for e in es do
    let old := (← replied e fun a => NegFind.respond a).text
    let new ← asked e
    unless new = old do throwError "{e}: {new}\nnot: {old}"
  logInfo m!"{es.size} replies, the same as the command's"

/-! ## What the kernel refuses -/

/--
info: its own request: accepted
its own request: accepted
another value: refused
another value: refused
another input: refused
another input: refused
another result: refused
other numbers: refused
one unknown too few: refused
no value named: refused
another value named: refused
without the value's last row: refused
the value's rows exchanged: refused
any result: refused
-/
#guard_msgs in
run_elab do
  let ask (hi v : Nat) : TermElabM Term := `(bounded.reply (Request.value (bounded.input 3 $(quote hi)) (.ofNat $(quote v))) runB)
  let get (e : Term) : TermElabM Direct := do
    let .ok d ← (M170Value.answer .every (fun _ => pure ()) (← NegShow.ask e NegFind.findCmd) NegFind.commandLimits).run | throwError "no answer"
    return d
  let yes ← get (← ask 6 6)
  let no ← get (← ask 6 7)
  let .yes ns us r := yes | throwError "expected a result"
  let .no _ gs m D := no | throwError "expected no result"
  let mut out := #[]
  for (what, e, d) in [("its own request", ← ask 6 6, yes), ("its own request", ← ask 6 7, no), ("another value", ← ask 6 5, yes), ("another value", ← ask 6 6, no), ("another input", ← ask 5 6, yes),
      ("another input", ← ask 7 7, no), ("another result", ← ask 6 6, .yes ns us (r + 1)), ("other numbers", ← ask 6 6, .yes ns [3, 0] r), ("one unknown too few", ← ask 6 6, .yes ns us.tail r),
      ("no value named", ← ask 6 7, .no ns gs none D), ("another value named", ← ask 6 7, .no ns gs (m.map (· + 1)) D), ("without the value's last row", ← ask 6 7, .no ns gs.dropLast m D),
      ("the value's rows exchanged", ← ask 6 7, .no ns (gs.dropLast.dropLast ++ (gs.drop (gs.length - 2)).reverse) m D), ("any result", ← `(bounded.replyAny (Request.any (bounded.input 3 6)) runB), yes)] do
    out := out.push s!"{what}: {← verdict e d}"
  logInfo ("\n".intercalate out.toList)

/-! ## A total that is doubled 125 times

The result has 39 digits, and its neighbour is excluded by the two rows of the value alone: `2 ^ 125 * a + 1` isn't even. `#logic_graph` stops at such a query, so the reader is asked directly. -/

set_option maxRecDepth 20000 in
example : M170Value.valueRows three (doubled 125) (some 8) = some (1, [⟨1, [-1], 3⟩, ⟨2, [2 ^ 125], -10 ^ 40⟩, ⟨0, [2 ^ 125], -7⟩, ⟨0, [-(2 ^ 125)], 7⟩]) := by decide +kernel
set_option maxRecDepth 20000 in
example : M170Value.shows three (doubled 125) (some (3 * 2 ^ 125 + 1)) [3] (3 * 2 ^ 125 + 1) = true := by decide +kernel
set_option maxRecDepth 20000 in
example : M170Value.shows three (doubled 125) (some (3 * 2 ^ 125 + 2)) [3] (3 * 2 ^ 125 + 1) = false := by decide +kernel

/-! ## The theorem used from outside: `bounded` has one result at 3 and 6 -/

theorem bounded_values (v : Nat) : Derives (Inp.env (bounded.input 3 6)) bounded.negQuery.body (.ofNat v) ↔ v = 6 := by
  have hr : M50Numbers.Reads (Inp.env (bounded.input 3 6)) (.cons (some 6) (.cons (some 3) .nil)) := M50Numbers.Reads.number (M50Numbers.Reads.number M50Numbers.Reads.nil 3) 6
  obtain ⟨k, l, hk, hl, rows⟩ : ∃ k l : Int, k = -v ∧ l = v ∧ M170Value.valueRows (.cons (some 6) (.cons (some 3) .nil)) bounded.negQuery.body (some v) =
      some (2, [⟨1, [0, -2], 3⟩, ⟨2, [1, 2], -6⟩, ⟨3, [-1, 0], 2⟩, ⟨0, [1, 2], k⟩, ⟨0, [-1, -2], l⟩]) := ⟨0 - v, -(0 - v), by omega, by omega, rfl⟩
  subst hk hl
  rw [M170Value.rows_iff hr (PairSound.num?_ofNat v) rows]
  constructor
  · rintro ⟨y, hl, hy⟩
    obtain ⟨b, a, rfl⟩ : ∃ b a, y = [b, a] := match y, hl with | [b, a], _ => ⟨b, a, rfl⟩
    have h1 := of_decide_eq_true (hy _ (.head _))
    have h2 := of_decide_eq_true (hy _ (.tail _ (.head _)))
    have h3 := of_decide_eq_true (hy _ (.tail _ (.tail _ (.head _))))
    have h4 := of_decide_eq_true (hy _ (.tail _ (.tail _ (.tail _ (.head _)))))
    have h5 := of_decide_eq_true (hy _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))
    simp only [LeastPoint.dot] at h1 h2 h3 h4 h5
    omega
  · rintro rfl
    exact ⟨[2, 2], rfl, by unfold LeastPoint.Sol; decide⟩

/-- info: 'Cleap.Tests.M170Tests.bounded_values' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms bounded_values

/-- info: 'Cleap.Bridge.M170Value.pair_iff' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms M170Value.pair_iff

/-- info: 'Cleap.Bridge.M170Value.covers' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms M170Value.covers

/-- info: 'Cleap.Bridge.M170Value.asked_back' depends on axioms: [propext] -/
#guard_msgs in #print axioms M170Value.asked_back

end Cleap.Tests.M170Tests
