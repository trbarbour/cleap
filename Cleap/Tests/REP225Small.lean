import Cleap.Bridge.REP225Two
import Cleap.Tests.REP212Three

/-!
# Cleap.Tests.REP225Small: no pair in small programs, and controls (step REP225)

Brief REP225 of the work packages after #1702 (#1763); results in doc/reports/REPORT-REP225.md. The programs are step
REP212's, and the pieces may have any size.

* `Done`, **`settled`**: in each program `prog₃ M t q` with at most two ends in `M`, two in `t` and four in `q` an earlier
  step proves that nine tests give `y` and `2y`. **`none_small`**: so there is no pair, whatever the two pieces are.
  `settled_same`: for two pieces that are programs.
* `apart_forms`: step REP212's two pieces with a balanced tree, told apart by their own trees alone.
* `twin`, **`identical`**: two different pieces with two ends that no test tells apart, in any environment.
* `mix`, **`edge`**: in a small program of the right kind two pieces with one end agree in eight of the nine tests
  and differ in `y` and `2y`. Only `yy` tells them apart. So `one_end` needs that test.
* `mix_settled`, `same_shape`: that program is settled too, and the same own tree doesn't make pieces agree.
-/

namespace Cleap.Tests.REP225Small

open Cleap.Trace.Obs Cleap.Trace.Obs.FieldsEnv Cleap.Trace.Obs.FieldsEnv.Nine

/-! ## Small programs -/

/-- The weights that step REP177's condition may try. -/
def scales : List (Nat × Nat) := [(0, 0), (1, 0), (0, 1)]

/-- The program with these marks. -/
def of (N t : Tr Bool) (q : Tr Unit) : Cleap.Trace.Tm [] Duo := prog₃ (N.map fun b => (false, b)) t q

/-- The forms of the rest with at most four ends, in parts that the kernel checks on their own: nine forms. -/
def rests : List (Tr Unit) := shapes [()] 4

theorem rests_nine : rests.length = 9 := by decide +kernel

/-- Each program with one of these rests is settled. -/
def Done (qs : List (Tr Unit)) : Prop := ∀ q ∈ qs, ∀ N ∈ shapes [false, true] 2, ∀ t ∈ shapes [false, true] 2,
  Settled scales (of N t q)
instance (qs : List (Tr Unit)) : Decidable (Done qs) := inferInstanceAs (Decidable (∀ _ ∈ _, _))

theorem done_a : Done (rests.take 3) := by decide +kernel
theorem done_b : Done ((rests.drop 3).take 2) := by decide +kernel
theorem done_c : Done ((rests.drop 5).take 2) := by decide +kernel
theorem done_d : Done (rests.drop 7) := by decide +kernel

theorem done {q : Tr Unit} (h : q ∈ rests) {N t : Tr Bool} (hN : N ∈ shapes [false, true] 2)
    (ht : t ∈ shapes [false, true] 2) : Settled scales (of N t q) := by
  have cut : ∀ q ∈ rests, q ∈ rests.take 3 ∨ q ∈ (rests.drop 3).take 2 ∨ q ∈ (rests.drop 5).take 2 ∨
      q ∈ rests.drop 7 := by decide +kernel
  rcases cut q h with h | h | h | h
  · exact done_a q h N hN t ht
  · exact done_b q h N hN t ht
  · exact done_c q h N hN t ht
  · exact done_d q h N hN t ht

/-- **Each program with at most two, two and four ends is settled.** -/
theorem settled (M : Tr (Bool × Bool)) (t : Tr Bool) (q : Tr Unit) (hM : M.size ≤ 2) (ht : t.size ≤ 2)
    (hq : q.size ≤ 4) : Settled scales (prog₃ M t q) := by
  have bits : ∀ b : Bool, b ∈ [false, true] := by decide
  have h₁ := mem_shapes bits 2 (M.map Prod.snd) (Nat.le_trans (Nat.le_of_eq (Tr.size_map _ _)) hM)
  have h₂ := mem_shapes bits 2 t ht
  have h₃ := mem_shapes (ends := [()]) (fun _ => List.mem_singleton_self _) 4 q hq
  have all : Settled scales (of (noPlace (M.map Prod.snd)) (noPlace t) (noPlace q)) := done h₃ h₁ h₂
  exact bare_prog M t q ▸ all

/-- **There is no pair in these programs**, with pieces of any size. -/
theorem none_small (M : Tr (Bool × Bool)) (t : Tr Bool) (q : Tr Unit) (hM : M.size ≤ 2) (ht : t.size ≤ 2)
    (hq : q.size ≤ 4) (R R' : Pc)
    (h : ∀ ds ∈ nine, seen (world₂ (prog₃ M t q)) R ds empty = seen (world₂ (prog₃ M t q)) R' ds empty) :
    Gives (world₂ (prog₃ M t q)) R R' empty := (settled M t q hM ht hq).gives h

/-- The same for two pieces that are programs, and for what a client of them observes. -/
theorem settled_same (M : Tr (Bool × Bool)) (t : Tr Bool) (q : Tr Unit) (hM : M.size ≤ 2) (ht : t.size ≤ 2)
    (hq : q.size ≤ 4) {e e' : Part} (h : ∀ ds ∈ nine, .res ∈ ds →
      Same (prog₃ M t q) (prog₃ M t q) e e' (word [false, true] ds)) :
    Same (prog₃ M t q) (prog₃ M t q) e e' (word [false, true] [.res]) ∧
      Same (prog₃ M t q) (prog₃ M t q) e e' (word [false, true] [.fld true, .res]) := (settled M t q hM ht hq).same h

/-! ## Balance, own trees and tests -/

/-- The own tree of a piece of step REP199: its ends give `false`. -/
theorem form_piece (v w : Bool) : ∀ N : Tr Bool, form v w (piece N) = N.map fun _ => false
  | .leaf b => by cases b <;> cases v <;> rfl
  | .node p l r => by
    show Tr.node p (form v w (piece l)) (form v w (piece r)) = Tr.node p (l.map _) (r.map _)
    rw [form_piece v w l, form_piece v w r]

/-- **Step REP212's pieces again**: whatever program `prog₃` it is, and so also where the tree of the second piece is
balanced, nine tests tell a piece that ends after `x₂` from one that goes on with two ends. Their own trees differ. -/
theorem apart_forms (M : Tr (Bool × Bool)) (t : Tr Bool) (q : Tr Unit) {N : Tr Bool} (two : 2 ≤ N.size) :
    ¬ ∀ ds ∈ nine, seen (world₂ (prog₃ M t q)) (.ask true (.done false) (.done false)) ds empty =
      seen (world₂ (prog₃ M t q)) (.ask true (piece N) (piece N)) ds empty := fun h => by
  have e : Tr.leaf false = form false false (piece N) := same_form steady₃ ⟨.start, start₃ ..⟩ h
  rw [form_piece] at e
  have e := congrArg Tr.size e
  rw [Tr.size_map] at e
  exact absurd (e ▸ two) (by decide)

/-- Two ends, after `x₂`. -/
def ends₂ : Pc := .toss none (.done false) (.done true)
def once : Pc := .ask true ends₂ ends₂
/-- The same piece, but it reads `x₂` twice. -/
def twin : Pc := .ask true once once

theorem twin_run {S : Type} (W : World S) (s : S) : run W once s = run W twin s := by
  show (W.ask true s).bind _ = (W.ask true s).bind _
  refine Tr.bind_congr fun x hx => ?_
  have k : W.ask true x.2 = .leaf (x.1, x.2) := kn_of_mem hx
  have e : run W once x.2 = run W ends₂ x.2 := by
    show (W.ask true x.2).bind _ = _
    rw [k]
    cases x.1 <;> rfl
  show cond x.1 (run W ends₂ x.2) (run W ends₂ x.2) = cond x.1 (run W once x.2) (run W once x.2)
  rw [e]

/-- **A genuinely identical pair**: two different pieces, with two ends each, that no list of tests tells apart. -/
theorem identical : once ≠ twin ∧ 2 ≤ (form false false once).size ∧ ∀ {S : Type} (W : World S) (ds : List Dem) (s : S),
    seen W once ds s = seen W twin ds s := by
  refine ⟨fun h => ?_, by decide, fun W ds => ?_⟩
  · unfold twin once ends₂ at h
    injection h with _ h
    exact nomatch h
  · induction ds with
    | nil => exact fun _ => rfl
    | cons d ds ih =>
      intro s
      cases d with
      | fld l => exact Tr.bind_congr fun x _ => congrArg _ (ih x.2)
      | res =>
        show (run W once s).bind _ = (run W twin s).bind _
        rw [twin_run]
        exact Tr.bind_congr fun x _ => congrArg _ (ih x.2)

/-! ## The edge: one end -/

/-- One of two ends has the mark, one of two runs of the part waits, and the rest has two runs. -/
def mixM : Tr (Bool × Bool) := .node none (.leaf (false, true)) (.leaf (false, false))
def mixT : Tr Bool := .node none (.leaf true) (.leaf false)
def mixQ : Tr Unit := .node none (.leaf ()) (.leaf ())

theorem mix : Mixed₃ mixM mixT mixQ :=
  ⟨by decide, ⟨_, .inl rfl⟩, .inl rfl, .inr (.inr rfl), by decide⟩

/-- Eight of the nine tests, without `yy`. -/
def eight : List (List Dem) := nine.filter fun ds => decide (ds ≠ [.res, .res])

/-- **Without `yy` there is a pair**: a piece that ends and one that reads `x₁` agree in the eight other tests, and both
`y` and `2y` tell them apart. Each has one end, so nine tests do (`one_end`), and the program is `Mixed₃`. -/
theorem edge : eight.length = 8 ∧
    (∀ ds ∈ eight, seen (world₂ (prog₃ mixM mixT mixQ)) (.done false) ds empty =
      seen (world₂ (prog₃ mixM mixT mixQ)) (.ask false (.done false) (.done false)) ds empty) ∧
    (∀ ds ∈ [[.res], [.fld true, .res], [.res, .res]], ¬ seen (world₂ (prog₃ mixM mixT mixQ)) (.done false) ds empty =
      seen (world₂ (prog₃ mixM mixT mixQ)) (.ask false (.done false) (.done false)) ds empty) := by
  decide +kernel

/-- So the same own tree is needed and not enough: these two have it, and `yy` tells them apart. -/
theorem same_shape : form false false (.done false) = form false false (.ask false (.done false) (.done false)) := rfl

/-- And this program is settled, so there is no pair with more ends either. -/
theorem mix_settled : Settled scales (prog₃ mixM mixT mixQ) := settled _ _ _ (by decide) (by decide) (by decide)

/-! ## Axioms (pinned) -/

/-- info: 'Cleap.Trace.Obs.FieldsEnv.Nine.gives_of_y' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms gives_of_y
/-- info: 'Cleap.Trace.Obs.FieldsEnv.Nine.same_form' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms same_form
/-- info: 'Cleap.Trace.Obs.FieldsEnv.Nine.one_end' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms one_end
/-- info: 'Cleap.Trace.Obs.FieldsEnv.Nine.pair_mixed' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms pair_mixed
/-- info: 'Cleap.Trace.Obs.FieldsEnv.Nine.pair_needs' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms pair_needs
/-- info: 'Cleap.Trace.Obs.FieldsEnv.Nine.Settled.gives' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Settled.gives
/-- info: 'Cleap.Trace.Obs.FieldsEnv.Nine.Settled.same' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Settled.same
/-- info: 'Cleap.Trace.Obs.FieldsEnv.Nine.mem_shapes' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms mem_shapes
/-- info: 'Cleap.Trace.Obs.FieldsEnv.Nine.bare_prog' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms bare_prog
/-- info: 'Cleap.Tests.REP225Small.settled' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms settled
/-- info: 'Cleap.Tests.REP225Small.none_small' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms none_small
/-- info: 'Cleap.Tests.REP225Small.settled_same' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms settled_same
/-- info: 'Cleap.Tests.REP225Small.apart_forms' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms apart_forms
/-- info: 'Cleap.Tests.REP225Small.twin_run' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms twin_run
/-- info: 'Cleap.Tests.REP225Small.identical' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms identical
/-- info: 'Cleap.Tests.REP225Small.mix' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms mix
/-- info: 'Cleap.Tests.REP225Small.edge' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms edge

end Cleap.Tests.REP225Small
