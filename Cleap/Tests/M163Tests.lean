import Cleap.Bridge.AddRefRec
import Cleap.Bridge.M163Any
import Cleap.Tests.M154Tests

/-!
# Cleap.Tests.M163Tests: named sums read with one coefficient for each unknown (step M163)

doc/reports/REPORT-M163.md; doc/trace/M163.md. The queries of step M154 are asked again, and must get the same replies. The new ones are about names, and about sums that are doubled again and again. Those are put to the
reader directly, since `#logic_graph` stops after a few doublings.
-/

open Cleap.Std (N)
open Cleap.Source (Ctx Ty Tm Rel Total Derives)
open Cleap.Bridge
open Cleap.Bridge.NegTable
open Cleap.Bridge.M50Numbers (Nums)
open Cleap.Bridge.M163Plan (Lin Plan plan eval)

namespace Cleap.Tests.M163Tests

open Lean Meta Elab
open Cleap.Bridge.NegFind (Direct Target)
open Cleap.Tests.M154Tests (replied runE runH runS runC runM)

/-- Whether the kernel accepts `d` as an answer to `e`. -/
def verdict (e : Term) (d : Direct) : TermElabM String := do
  let t ← Target.of (← NegShow.ask e NegFind.findCmd)
  return match ← NegFind.confirms? (← M163Any.claim t (← t.known) d) with
    | none => "accepted"
    | some .refused => "refused"
    | some w => s!"{repr w}"

/-! ## Step M154's requests have the same replies, word for word

The one with a choice has an answer since step M178A (`M178Tests`), and step M154's variant has none. -/

/-- info: 10 replies, the same as step M154's -/
#guard_msgs in
run_elab do
  let es := #[← `(Cleap.Tests.M143Tests.three.replyAny (Request.any (Cleap.Tests.M143Tests.three.input 2)) Cleap.Tests.M143Tests.run3),
    ← `(M154Tests.early.replyAny (Request.any (M154Tests.early.input 5)) runE), ← `(M154Tests.early.replyAny (Request.any (M154Tests.early.input 2)) runE), ← `(M154Tests.early.replyAny (Request.any (.bot : Cleap.Source.Val .nat)) runE),
    ← `(M154Tests.hidden.replyAny (Request.any (M154Tests.hidden.input 3 11)) runH), ← `(M154Tests.hidden.replyAny (Request.any (M154Tests.hidden.input 3 10)) runH), ← `(M154Tests.same.replyAny (Request.any (M154Tests.same.input 3)) runS),
    ← `(M154Tests.same.replyAny (Request.any (M154Tests.same.input 5)) runS), ← `(M154Tests.mixed.replyAny (Request.any (M154Tests.mixed.input 2)) runM),
    ← `(M154Tests.early.reply (Request.value (M154Tests.early.input 5) (.ofNat 9)) runE)]
  for e in es do
    let old ← replied e
    let new ← replied e fun a => NegFind.respond a
    unless new.text == old.text do logError m!"{e}: {new.text}\nnot: {old.text}"
  logInfo m!"{es.size} replies, the same as step M154's"

/-! ## Names: an input between the unknowns, an unknown with the name of a sum, a sum with the name of an unknown, and one that nothing reads -/

/-- With `x`, `x'` for the first and the second `x` of the source: `lo ≤ 2·x`, `x' + 1 ≤ x`, `lo ≤ 3·x' + 1`, and the result is `2·x + 5·x'`. -/
@[logic] def names : N :=
  let x : N := free
  let lo : N := free
  let t : N := Cleap.Std.add x x
  atom!(lo ≤ t) &>
  let _idle : N := free
  let old : N := x
  let x : N := free
  atom!(x + 1 ≤ old) &>
  let idle : N := Cleap.Std.add x (Cleap.Std.add x x)
  atom!(lo ≤ idle + 1) &> Cleap.Std.add t (Cleap.Std.add idle (Cleap.Std.add x x))
#guard_msgs (drop info) in #logic_graph names public lo
#guard_msgs (drop info) in #logic_neg_table names rules [guardAtom, letFree, guardsClash]
def runN : RunReport names.ctx names.L := ⟨0, Cleap.Bridge.defaultSchedule, 2⟩

/-- `lo ≤ 2·x`, `2·x + x' ≤ hi` and `2 ≤ x'`, with one name for both sums. -/
@[logic] def bounded : N :=
  let x : N := free
  let lo : N := free
  let hi : N := free
  let t : N := Cleap.Std.add x x
  atom!(lo ≤ t) &>
  let x : N := free
  let t : N := Cleap.Std.add t x
  atom!(t ≤ hi) &> atom!(2 ≤ x) &> t
#guard_msgs (drop info) in #logic_graph bounded public lo hi
#guard_msgs (drop info) in #logic_neg_table bounded rules [guardAtom, letFree, guardsClash]
def runB : RunReport bounded.ctx bounded.L := ⟨0, Cleap.Bridge.defaultSchedule, 2⟩

/--
info: has a result: 9, with x = 2, _idle = 0 and x#2 = 1
found by a search over whole numbers, not with the table, and checked by the kernel on the query itself
---
info: has a result: 6, with x = 2 and x#2 = 2
found by a search over whole numbers, not with the table, and checked by the kernel on the query itself
---
info: no result at this input, since these can't hold together:
  guard 1: 3 ≤ 2·x
  guard 2: 2·x + x#2 ≤ 5
  guard 3: 2 ≤ x#2
found by a search over whole numbers, not with the table, and checked by the kernel on the query itself
-/
#guard_msgs in
run_elab do
  logInfo (← replied (← `(names.replyAny (Request.any (names.input 4)) runN)) fun a => NegFind.respond a).text
  logInfo (← replied (← `(bounded.replyAny (Request.any (bounded.input 3 6)) runB)) fun a => NegFind.respond a).text
  logInfo (← replied (← `(bounded.replyAny (Request.any (bounded.input 3 5)) runB)) fun a => NegFind.respond a).text

/-- Where the number of unknowns isn't the one in the definition, no name is given at all. -/
def namesFor (n : Nat) : TermElabM (List String) := do
  let a ← NegShow.ask (← `(names.replyAny (Request.any (names.input 4)) runN)) NegFind.findCmd
  NegFind.allNames n a.type.getAppArgs

/--
info: [x#2, _idle, x]; [unknown 2, unknown 1]; [unknown 4, unknown 3, unknown 2, unknown 1]
-/
#guard_msgs in run_elab do logInfo m!"{← namesFor 3}; {← namesFor 2}; {← namesFor 4}"

/-! ## Sums that are doubled again and again, put to the reader -/

/-- A name for twice the last one, `k` times, then `last ≤ 10 ^ 40` and the last name plus 1. -/
def doublings : (k : Nat) → {Γ : Ctx} → Tm (.nat :: Γ) .nat
  | 0, _ => .guard (.atom .le [(1, .here)] (-10 ^ 40)) (.succ (.var .here))
  | k + 1, _ => .let_ (.recNat (.var .here) (.var .here) (.succ (.var .here))) (doublings k)

/-- With the input `lo` and the unknown `a`: `lo ≤ a`, then the doublings of `a`. -/
def doubled (k : Nat) : Tm [.nat] .nat := .let_ .free (.guard (.atom .le [(1, .there .here), (-1, .here)] 0) (doublings k))

def three : Nums [.nat] := .cons (some 3) .nil
def doubledRows (k : Nat) : Option (Nat × List LeastPoint.Con) := some (1, [⟨1, [-1], 3⟩, ⟨2, [2 ^ k], -10 ^ 40⟩])

-- Both readers, up to 12 doublings.
#guard (List.range 13).all fun k => M163Any.anyRows three (doubled k) = doubledRows k && M154Any.anyRows three (doubled k) = doubledRows k

-- The new one far beyond them, in the kernel. The result has 39 digits at 125 doublings; 200 break the last guard.
set_option maxRecDepth 20000 in
example : M163Any.anyRows three (doubled 200) = doubledRows 200 := by decide +kernel
set_option maxRecDepth 20000 in
example : M163Any.shows three (doubled 125) [3] (3 * 2 ^ 125 + 1) = true := by decide +kernel
set_option maxRecDepth 20000 in
example : M163Any.shows three (doubled 200) [3] (3 * 2 ^ 200 + 1) = false := by decide +kernel

/-! ## The first forms that aren't read -/

/-- What the reader makes of `e` under one unknown. -/
def read (e : Tm [.nat] .nat) : Option Plan := plan (Δ := []) 0 1 [] [] (.let_ .free e)

#guard read (.succ (.var .here)) = some ⟨1, [], ⟨[1], 1⟩⟩
-- A name for something else is no obstacle while nothing uses it.
#guard read (.let_ (.choice (.var .here) .nzero) (.var (.there .here))) = some ⟨1, [], ⟨[1], 0⟩⟩
#guard read (.let_ (.choice (.var .here) .nzero) (.var .here)) = none
#guard read (.choice (.var .here) .nzero) = none
-- An unknown inside of a sum, and a guard inside of one.
#guard read (.succ (.let_ .free (.var .here))) = none
#guard read (.succ (.guard (.atom .le [(1, .here)] 0) (.var .here))) = none
-- A product: `x * 2` by recursion.
#guard read (.recNat (.var .here) .nzero (.succ (.succ (.var .here)))) = none
-- A guard on a name that isn't a sum.
#guard read (.let_ (.choice (.var .here) .nzero) (.guard (.atom .le [(1, .here)] 0) (.var (.there .here)))) = none

/-! ## What the kernel refuses -/

/--
info: its own input: accepted
its own input: accepted
another input: refused
another input: refused
another result: refused
other numbers: refused
one unknown too few: refused
one unknown too many: refused
one guard too few: refused
a requested value: refused
one guard twice: refused
one name too few: refused
another query: refused
-/
#guard_msgs in
run_elab do
  let big ← `(bounded.replyAny (Request.any (bounded.input 3 6)) runB)
  let small ← `(bounded.replyAny (Request.any (bounded.input 3 5)) runB)
  let get (e : Term) : TermElabM Direct := do
    let .ok (.direct d) ← (NegFind.answer (fun _ => pure ()) (← NegShow.ask e NegFind.findCmd) NegFind.limits).run | throwError "no answer"
    return d
  let yes ← get big
  let no ← get small
  let .yes ns us r := yes | throwError "expected a result"
  let .no _ gs m D := no | throwError "expected no result"
  let mut out := #[]
  for (what, e, d) in [("its own input", big, yes), ("its own input", small, no), ("another input", small, yes), ("another input", big, no), ("another result", big, .yes ns us (r + 1)),
      ("other numbers", big, .yes ns (us.map (· + 1)) (r + 3)), ("one unknown too few", big, .yes ns us.tail r), ("one unknown too many", big, .yes ns (us ++ [0]) r), ("one guard too few", small, .no ns gs.tail m D),
      ("a requested value", small, .no ns gs (some 9) D), ("one guard twice", small, .no ns (gs ++ gs.take 1) m D), ("one name too few", small, .no ns.tail gs m D),
      ("another query", ← `(M154Tests.hidden.replyAny (Request.any (M154Tests.hidden.input 3 10)) runH), no)] do
    out := out.push s!"{what}: {← verdict e d}"
  logInfo ("\n".intercalate out.toList)

/-! ## The theorem used from outside, for every number of doublings -/

/-- The rows of `doublings k`, where the last name is `c` times the one unknown. -/
theorem plan_doublings (acc : List LeastPoint.Con) : ∀ (k : Nat) {Γ : Ctx} (c : Nat) (σ : List (Option Lin)),
    (plan 1 2 (some ⟨[c], 0⟩ :: σ) acc (doublings k (Γ := Γ))).map (fun p => (p.unknowns, p.rows)) = some (1, acc.reverse ++ [⟨2, [(c * 2 ^ k : Nat)], -10 ^ 40⟩])
  | 0, _, c, σ => by simp [doublings, plan, M163Plan.row, M163Plan.find, M163Plan.scale, M163Plan.cons, M163Plan.sum]
  | k + 1, Γ, c, σ => by
    have h := plan_doublings acc k (Γ := .nat :: Γ) (c + c) (some ⟨[c], 0⟩ :: σ)
    rw [show (c + c) * 2 ^ k = c * 2 ^ (k + 1) by rw [Nat.pow_succ, ← Nat.two_mul, Nat.mul_comm 2 c, Nat.mul_assoc, Nat.mul_comm 2]] at h
    exact h

/-- However often `a` is doubled: there is a result exactly when the doublings of `lo` stay within the bound. -/
theorem doubled_iff (k lo : Nat) : (∃ v, Total v ∧ Derives (.cons (.ofNat lo) .nil) (doubled k) v) ↔ lo * 2 ^ k ≤ 10 ^ 40 := by
  have hr : M50Numbers.Reads (.cons (.ofNat lo) .nil) (.cons (some lo) .nil) := M50Numbers.Reads.nil.number lo
  have rows : M163Any.anyRows (.cons (some lo) .nil) (doubled k) = some (1, [⟨1, [-1], lo⟩, ⟨2, [(1 * 2 ^ k : Nat)], -10 ^ 40⟩]) := by
    refine Eq.trans ?_ (plan_doublings [⟨1, [-1], lo⟩] k (Γ := [.nat]) 1 [some ⟨[0], lo⟩])
    simp [M163Any.anyRows, M163Any.constants, M163Any.inputs, doubled, plan, M163Plan.row, M163Plan.find, M163Plan.scale, M163Plan.cons, Lin.shift, Lin.last]
  rw [M163Any.any_iff hr rows, Nat.one_mul]
  constructor
  · rintro ⟨y, hl, hy⟩
    obtain ⟨a, rfl⟩ : ∃ a, y = [a] := match y, hl with | [a], _ => ⟨a, rfl⟩
    have h1 := of_decide_eq_true (hy _ (.head _))
    have h2 := of_decide_eq_true (hy _ (.tail _ (.head _)))
    simp only [LeastPoint.dot] at h1 h2
    have h3 : lo * 2 ^ k ≤ a * 2 ^ k := Nat.mul_le_mul_right _ (by omega)
    have h4 : ((a * 2 ^ k : Nat) : Int) ≤ 10 ^ 40 := by rw [Nat.mul_comm, Int.natCast_mul]; omega
    omega
  · intro h
    have h' : ((lo * 2 ^ k : Nat) : Int) ≤ 10 ^ 40 := by omega
    rw [Nat.mul_comm, Int.natCast_mul] at h'
    refine ⟨[lo], rfl, fun c hc => ?_⟩
    rcases List.mem_cons.mp hc with rfl | hc
    · refine decide_eq_true ?_
      simp only [LeastPoint.dot]; omega
    · cases List.mem_singleton.mp hc
      refine decide_eq_true ?_
      simp only [LeastPoint.dot]; omega

/-- info: 'Cleap.Tests.M163Tests.doubled_iff' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms doubled_iff

/-- info: 'Cleap.Bridge.M163Plan.weight_sum' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms M163Plan.weight_sum

end Cleap.Tests.M163Tests
