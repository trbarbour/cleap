import Cleap.Bridge.REP190Fuels
import Cleap.Bridge.REP190Paths
import Cleap.Tests.REP178Client
import Cleap.Tests.REP179Client

/-!
# Cleap.Tests.REP190Client: a recursive caller with both fuels, and the paths of a generated query (step REP190)

doc/TASK-LEAN-AFTER-1508.md, "REP190"; `Cleap/Bridge/REP190Fuels.lean`, `Cleap/Bridge/REP190Paths.lean`; doc/reports/REPORT-REP190.md.

1. **`callingDeep_follows`**: step REP178's caller that no text fitted, at every fuel. Its table for inputs that are there and
   inputs that the search opens, with the fuels 0 to 5. The text with one fuel stays refused.
2. **`anyGated`**, a generated query that draws its number: the tags of its paths, and 4 solutions for the numbers 0 to 3. Cuts,
   failures, waiting paths and repeated numbers. The padded count of 15 from the same paths.
-/

namespace Cleap.Tests.REP190Client

open Cleap.REP190 Cleap.REP168
open Cleap.Tests.REP157Queries
open Cleap.Tests.REP157Client (gatedT gated_follows one)
open Cleap.Tests.REP167Queries Cleap.Tests.REP178Queries
open Cleap.Tests.REP168Client (gate step domain)
open Cleap.Tests.REP178Client (given deep_agrees calling_follows)
open Cleap.REP157 (Bit Num refs Says)
open Cleap.REP76 (Own)
open KicsLean (ID Supply Valuation Sem)

/-! ## The caller with two fuels -/

/-- The two parameters of a called definition, for two variables of its caller. -/
def pass {Γ : Nat} (a b : Fin Γ) : Text.Place [.bit, .bit] Γ
  | .z => a
  | .s .z => b

/-- **The text of `callingDeep`.** The called body is a match on a parameter. In its branch another match begins, with the rest of the
fuel. -/
def deepT : Rec 1 where
  base := .var 0
  step := .bind .free (.post (.var 0) (.bind (.self rfl fun _ => 1)
    (.inside (.test (.var 2) (.enter (.test (.var 0) (.leave (.lit true)) (.leave (.lit false)))) (.lit false)))))

/-- The called body is step REP178's text of `deep`, which its reader gives. -/
theorem deep_called {Γ : Nat} (a b : Fin Γ) : Text.called (rec := true) (m := 1) (joined% deep) (pass a b) =
    some (.test (.var a) (.enter (.test (.var b) (.leave (.lit true)) (.leave (.lit false)))) (.lit false)) := rfl

/-- **The generated program is this text**, at every fuel and place, for all trees as inputs, open or not. -/
theorem callingDeep_follows : Follows (m := 1) (fun n s x e => callingDeep.L n s x (e 0)) deepT := by
  refine Rec.follows (fun k n s x e => callingDeep.G (fun s b x => k s x fun _ => b) n s (e 0) x)
    (fun _ _ _ => rfl) (fun _ _ _ _ => rfl) (fun _ _ _ _ _ _ _ => rfl) (fun _ _ _ _ => rfl) (fun _ _ _ _ => rfl)
    (fun _ _ _ _ _ _ _ => rfl) ?_ (fun _ _ _ _ => rfl) ?_
  · intro k n s i e
    rw [show e = fun _ => e 0 from funext fun | ⟨0, _⟩ => rfl]
    exact congrArg (KicsLean.Bool.L.choice i [0, 1]) (funext fun | 0 => rfl | 1 => rfl | _ + 2 => rfl)
  · intro k n s x e c h
    refine .bind (body := fun y => KicsLean.ensure.L n y.toRef
      (deep.L n (e 0) (callingDeep.G (fun s b x => k s x fun _ => b) n (Supply.site 1 s) (e 0) x))) .free fun y => .post (.var 0 rfl) ?_
    refine .bind (body := fun r => deep.L n (e 0) r) (.self h rfl _ (fun _ => e 0) fun _ => rfl) fun r => ?_
    exact .call (deep_called 2 0) (e := .cons (a := .bit) (e 0) (.cons (a := .bit) r .nil))
      (fun | .z => rfl | .s .z => rfl) (deep_agrees n _ _)

/-- Step REP178's caller `calling`, whose branches use no fuel, follows too, with its older text. -/
theorem calling_new : Follows (m := 1) (fun n s x e => calling.L n s x (e 0)) (.old (recursion% calling)) := .old calling_follows

/-- **The fuel for the numbers 0 to 3**, there and unknown. The matches of `callingDeep` take two units. The wrong text with one fuel
says one. -/
theorem fuels_needed : [0, 1, 2, 3].map deepT.there = [0, 2, 2, 2] ∧ [0, 1, 2, 3].map deepT.found = [1, 3, 4, 5] ∧
    [0, 1, 2, 3].map (Rec.old (recursion% calling)).there = [0, 1, 1, 1] ∧
    [0, 1, 2, 3].map (Rec.old (recursion% callingDeep)).there = [0, 1, 1, 1] := by decide +kernel

/-! ### Inputs that are there, and inputs that the search opens -/

/-- The number 1 or 2 at the place 8, and all bits `true`. -/
def world (d : Nat) : Valuation := REP37.val fun p => if p = [8] then number d else .app 1 []

/-- What the program says at the fuels 0 to 5. The number is there or unknown, and so is the bit `b`. All bits are `true`. -/
def row (d : Nat) (open' : Bool) (b : Own) : List (Sem Bool) := (List.range 6).map fun n =>
  KicsLean.Bool.L.sem (world d) (callingDeep.L n Supply.root (if open' then .hole (.prog [8]) else REP157.numeral d) b).toRef

/-- **Fuel one and two.** With a number that is there and a known bit one unit is enough, for the draw. An unknown bit takes a second
one: `deep` opens it, and the match below has only the rest. An unknown number takes one unit more for each constructor that has to be
found before the matches run. The last row is the number 0, whose body has no match. -/
theorem rows :
    row 1 false .true = [.cut, .value true, .value true, .value true, .value true, .value true] ∧
    row 1 false (.hole (.prog [7])) = [.cut, .cut, .value true, .value true, .value true, .value true] ∧
    row 1 true .true = [.cut, .cut, .value true, .value true, .value true, .value true] ∧
    row 1 true (.hole (.prog [7])) = [.cut, .cut, .cut, .value true, .value true, .value true] ∧
    row 2 true (.hole (.prog [7])) = [.cut, .cut, .cut, .cut, .value true, .value true] ∧
    row 0 true (.hole (.prog [7])) = [.cut, .value true, .value true, .value true, .value true, .value true] := by decide +kernel

/-- **What the program says of a number that is there**, for every fuel, place and assignment: from the fuel `there`
on the meaning of the text, and below it that or `cut`. -/
theorem known {σ : Valuation} (hσ : KicsLean.Coherent σ) (d n : Nat) (s : Supply) (b : Own) {v : Option Bool}
    (hb : KicsLean.Bool.L.sem σ b.toRef = .ofOption v) :
    Says (deepT.there d ≤ n) (KicsLean.Bool.L.sem σ (callingDeep.L n s (REP157.numeral d) b).toRef)
      (deepT.mean (REP157.drawn σ) d s fun _ => v) :=
  callingDeep_follows.known hσ d n s (e := fun _ => b) fun _ => hb

/-- **And of an unknown one**, from the fuel `found` on. By `rows` no less is enough for the numbers 0 to 2. -/
theorem unknown {σ : Valuation} (hσ : KicsLean.Coherent σ) {i : ID} {d : Nat} (hd : KicsLean.N.L.decode (σ i) = some d) (n : Nat)
    (s : Supply) (b : Own) {v : Option Bool} (hb : KicsLean.Bool.L.sem σ b.toRef = .ofOption v) :
    Says (deepT.found d ≤ n) (KicsLean.Bool.L.sem σ (callingDeep.L n s (.hole i) b).toRef)
      (deepT.mean (REP157.drawn σ) d s fun _ => v) :=
  callingDeep_follows.unknown hσ hd n s (e := fun _ => b) fun _ => hb

/-! ### The controls -/

/-- **With one fuel for all matches the text is wrong**, in this fragment as in the older one. It gives the called body all the fuel,
and says `true` at fuel 1, where the program is cut. -/
theorem one_fuel_fails : ¬ Follows (m := 1) (fun n s x e => callingDeep.L n s x (e 0)) (.old (recursion% callingDeep)) := by
  intro h
  have := congrArg (KicsLean.Bool.L.sem (given [] fun _ => true)) (h 1 Supply.root (.succ .zero) fun _ => .hole (.prog [7]))
  exact absurd this (by decide +kernel)

/-- **Nor may the inner match take the caller's fuel.** The premise of the call rule doesn't hold for such a body. -/
theorem wrong_leave : Text.called (rec := true) (m := 1) (joined% deep) (pass (Γ := 3) 2 0) ≠
    some (.test (.var 2) (.leave (.enter (.test (.var 0) (.leave (.lit true)) (.leave (.lit false))))) (.lit false)) := nofun

/-- A called definition on pairs has no text here. -/
theorem no_pairs (f : Text.Place [.pair .bit .bit] 1) : Text.called (rec := true) (m := 1) (joined% joined) f = none := rfl

/-! ## The paths of a generated query -/

/-- A term that no unknown bit ends. -/
inductive Solid : Bit → Prop
  | false : Solid .false
  | true : Solid .true
  | choice {i : ID} {ars : List Nat} {alts : Nat → Bit} : (∀ k, Solid (alts k)) → Solid (.choice i ars alts)
  | fail : Solid .fail
  | guard {g : ID} {c : KicsLean.Constraint} {x : Bit} : Solid x → Solid (.guard g c x)
  | cut : Solid .cut

theorem solid_test {t f : Bit} (ht : Solid t) (hf : Solid f) : ∀ (n : Nat) (x : Bit), Solid (REP31.test t f n x) := by
  have body : ∀ {k : Bit → Bit}, Solid (k .false) → Solid (k .true) → ∀ x, Solid (REP31.test.G t f k x) := by
    intro k h₀ h₁ x
    induction x with
    | false => exact hf
    | true => exact ht
    | choice _ _ _ ih => exact .choice ih
    | fail => exact .fail
    | hole => exact .choice fun | 0 => h₀ | 1 => h₁ | _ + 2 => .fail
    | guard _ _ _ ih => exact .guard ih
    | cut => exact .cut
  intro n
  induction n with
  | zero => exact body .cut .cut
  | succ n ih => exact body (ih _) (ih _)

/-- A match that gives its bit back changes nothing there. -/
theorem solid_same {t : Bit} (h : Solid t) (n : Nat) : REP31.test .true .false n t = t := by
  have body : ∀ k, REP31.test.G .true .false k t = t := by
    intro k
    induction h with
    | false | true | fail | cut => rfl
    | choice _ ih => exact congrArg (KicsLean.Bool.L.choice _ _) (funext ih)
    | guard _ ih => exact congrArg (KicsLean.Bool.L.guard _ _) ih
  cases n <;> exact body _

theorem gated_solid : ∀ (n : Nat) (i : ID) (s : Supply), Solid (gatedT.run n (.hole i) s fun _ => .true)
  | 0, _, _ => .choice fun | 0 => .cut | 1 => .cut | _ + 2 => .fail
  | n + 1, i, s => .choice fun
    | 0 => by show Solid (gatedT.run n .zero s fun _ => .true); cases n <;> exact .true
    | 1 => by
      show Solid (gatedT.run n (.succ (.hole (.arg 0 i))) s fun _ => .true)
      rw [show gatedT.run n (.succ (.hole (.arg 0 i))) s (fun _ => .true) =
        KicsLean.ensure.L n (.hole (Supply.idAt 0 s)) (gatedT.run n (.hole (.arg 0 i)) (Supply.site 1 s) fun _ => .true) by cases n <;> rfl,
        REP31.ensure_eq]
      exact solid_test (gated_solid n _ _) .fail n _
    | _ + 2 => .fail

/-- **The generated query is step REP168's program with an unknown number**, at every fuel. So the theorems on paths hold for it. -/
theorem anyGated_ask (n : Nat) : (anyGated.L n Supply.root).toRef = gate.ask REP190.unknown n Supply.root :=
  ((gated_follows n (Supply.site 1 Supply.root) (.hole (.prog place)) (one .true)).trans rfl).trans
    (solid_same (gated_solid n (.prog place) (Supply.site 1 Supply.root)) n).symm

/-- The label 0 is the number's, for both queries. `step` gets a draw of its caller. -/
theorem spare : gate.Spare ∧ step.Spare := ⟨⟨by decide, fun _ _ h => nomatch h⟩, by decide, fun _ _ h => by cases h; decide⟩

/-- **For every fuel, budget and number**: the answers of `anyGated` and what is open bound the solutions. -/
theorem anyGated_between (d n budget : Nat) (v : Bool) : gate.mass d (gate.says n budget v) ≤ gate.ways d v ∧
    gate.ways d v ≤ gate.mass d (gate.says n budget v) + gate.mass d (gate.opens n budget) :=
  Ask.answers_between spare.1 d n budget v

/-! ### Tags -/

/-- The bits of a draw on a path. -/
abbrev t : Option Bool := some true
abbrev f : Option Bool := some false

/-- **The paths of the four solutions**, in the order of the search, with their tags for the numbers 0 to 3. Each has decided the
number and all its draws. -/
theorem answer_tags : (gate.says 4 400 true).reverse.map (gate.tags domain) = [[(0, [])], [(1, [t])], [(2, [t, t])], [(3, [t, t, t])]] := by
  decide +kernel

/-- **The paths that fail.** The program looks at a draw before it goes on with the number, so one path fails for all numbers from there
on. It has a tag for each, and its later draws are open. -/
theorem failed_tags : (gate.fails 4 400).reverse.map (gate.tags domain) =
    [[(1, [f]), (2, [f, none]), (3, [f, none, none])], [(2, [t, f]), (3, [t, f, none])], [(3, [t, t, f])]] := by decide +kernel

/-- **The two paths that are cut** at fuel 4 belong to no number up to 3. They have found four successors. -/
theorem cut_tags : (gate.opens 4 400).reverse.map (gate.tags [0, 1, 2, 3, 4]) = [[(4, [t, t, t, f])], [(4, [t, t, t, t])]] := by
  decide +kernel

/-- **A number that stands twice in the list has two tags on the same path**, and counts twice. The path itself is found once. -/
theorem repeated : (gate.says 4 400 true).reverse.map (gate.tags [1, 1, 2]) = [[], [(1, [t]), (1, [t])], [(2, [t, t])], []] ∧
    gate.massAll [1, 1, 2] (gate.says 4 400 true) = 3 ∧ gate.massAll [1, 1, 2].eraseDups (gate.says 4 400 true) = 2 ∧
    gate.total [1, 1, 2] true = 3 := by decide +kernel

/-! ### Counts -/

/-- On the paths of a round: the assignments of the list for `true` and `false`, those that fail, and those on open paths. -/
def counts (a : Ask 1) (ds : List Nat) (n budget : Nat) : Nat × Nat × Nat × Nat :=
  (a.massAll ds (a.says n budget true), a.massAll ds (a.says n budget false), a.massAll ds (a.fails n budget),
    a.massAll ds (a.opens n budget))

/-- **Fuel.** The 15 assignments for 0 to 3 are shared out at every fuel. At fuel 4 none is open: 4 solutions and 11 failures. These
are the tallies that step REP168 found by going through all assignments. `step` has 42, and none fails. -/
theorem fuels :
    [0, 1, 2, 3, 4, 5].map (counts gate domain · 400) =
      [(0, 0, 0, 15), (1, 0, 0, 14), (2, 0, 7, 6), (3, 0, 10, 2), (4, 0, 11, 0), (4, 0, 11, 0)] ∧
    [0, 1, 2, 3].map (counts step [0, 1, 2] · 400) = [(0, 0, 0, 42), (1, 1, 0, 40), (17, 9, 0, 16), (25, 17, 0, 0)] := by
  decide +kernel

/-- **Budget.** A path that waits is open too, so the interval is right at each budget. -/
theorem budgets : [0, 1, 3, 5, 8, 20].map (counts gate domain 4) =
    [(0, 0, 0, 15), (0, 0, 0, 15), (1, 0, 0, 14), (1, 0, 7, 7), (2, 0, 10, 3), (4, 0, 11, 0)] := by decide +kernel

/-- **The count is exact, by the theorem**: the solutions of the generated query for 0 to 3 are those of step REP179's one world. The
runtime's own flag says that something was cut, since there are larger numbers. -/
theorem solutions : gate.massAll domain (gate.says 4 400 true) = gate.total domain true ∧ gate.total domain true = 4 ∧
    (KicsLean.searchAt (fun n s => (anyGated.L n s).toRef) 4 400).flags.narrowingCut = true :=
  ⟨Ask.total_exact spare.1 true (by decide +kernel), by decide +kernel, by decide +kernel⟩

/-- **The padded count.** If each path is given all three draws of the list, the same four paths count for 8, 4, 2 and 1. The sum is
the 15 of step REP179's naive world, and it isn't the number of solutions. -/
theorem padded : ((gate.says 4 400 true).reverse.map fun D =>
      2 ^ (REP179Client.every gate domain).countP fun p => (bitOf D p).isNone) = [8, 4, 2, 1] ∧
    (REP179Client.foundNaive gate domain 1 400).1 = 15 ∧ gate.total domain true ≠ 15 := by decide +kernel

/-- **A cut isn't a failure.** At fuel 1 the solution for the number 1 is on a cut path, and no path fails. -/
theorem cut_refused : counts gate [1] 1 400 = (0, 0, 0, 2) ∧ counts gate [1] 3 400 = (1, 0, 1, 0) ∧
    ¬ gate.mass 1 (gate.says 1 400 true) = gate.ways 1 true := by decide +kernel

/-- **A number outside the list says nothing of it.** The number 4 is open at fuel 4, and the list is exact. -/
theorem outside : counts gate [4] 4 400 = (0, 0, 14, 2) ∧ counts gate domain 4 400 = (4, 0, 11, 0) := by decide +kernel

/-- **The premise is needed.** If the call gets the number's own unknown as its bit, the label isn't spare. -/
theorem not_spare : ¬ (⟨gatedT, 1, fun _ => .inr 0⟩ : Ask 1).Spare := fun h => h.2 0 0 rfl rfl

/-! ## Axioms (pinned) -/

/-- info: 'Cleap.REP190.Text.old_run' depends on axioms: [Quot.sound] -/
#guard_msgs in #print axioms Text.old_run
/-- info: 'Cleap.REP190.Text.called_run' depends on axioms: [Quot.sound] -/
#guard_msgs in #print axioms Text.called_run
/-- info: 'Cleap.REP190.Rec.follows' depends on axioms: [Quot.sound] -/
#guard_msgs in #print axioms Rec.follows
/-- info: 'Cleap.REP190.Rec.run_says' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Rec.run_says
/-- info: 'Cleap.Tests.REP190Client.callingDeep_follows' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms callingDeep_follows
/-- info: 'Cleap.Tests.REP190Client.one_fuel_fails' depends on axioms: [propext] -/
#guard_msgs in #print axioms one_fuel_fails
/-- info: 'Cleap.REP168.Ask.sat_iff' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Ask.sat_iff
/-- info: 'Cleap.REP168.Ask.tag_iff' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Ask.tag_iff
/-- info: 'Cleap.REP168.Ask.weight_count' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Ask.weight_count
/-- info: 'Cleap.REP168.Ask.all_paths' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Ask.all_paths
/-- info: 'Cleap.REP168.Ask.answers_between' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Ask.answers_between
/-- info: 'Cleap.REP168.Ask.failed_between' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Ask.failed_between
/-- info: 'Cleap.REP168.Ask.cut_none' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Ask.cut_none
/-- info: 'Cleap.REP168.Ask.total_exact' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Ask.total_exact
/-- info: 'Cleap.REP168.Ask.fits_one' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Ask.fits_one
/-- info: 'Cleap.Tests.REP190Client.anyGated_ask' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms anyGated_ask
/-- info: 'Cleap.Tests.REP190Client.solutions' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms solutions
/-- info: 'Cleap.Tests.REP190Client.padded' depends on axioms: [propext] -/
#guard_msgs in #print axioms padded

end Cleap.Tests.REP190Client
