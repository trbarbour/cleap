import Cleap.Bridge.REP32Cost
library_module bridge

/-!
# Cleap.Bridge.REP32Inside: a piece that waits for its environment is inside a field (step REP32)

doc/TASK-LEAN-AFTER-625.md; doc/DESIGN.md D24, D33, Q22. A piece gets at its environment by asking for fields. So when
it waits for a choice of the environment, it is in the middle of a demand of one field, and it can't end before that
field is known (`piece_inside`). The proof goes through the piece, as `tr_sim` of step REP5 does, for one program.
-/

namespace Cleap.Trace.Obs.FieldsEnv

open KicsLean
open PairEnv (demand_traced)

/-- No error, and a result comes with a map of decisions between two. -/
def Good {β : Type} : Walk β → Prop
  | .ok _ D _ => TwoMap D
  | .need _ => True
  | .bad => False

theorem Good.not_bad {β : Type} {r : Walk β} (h : Good r) : r ≠ .bad := fun e => by rw [e] at h; exact h

theorem Good.bind {β γ : Type} {r : Walk β} {f : β → DecisionMap → List Bool → Walk γ} (h : Good r)
    (hf : ∀ y D ks, TwoMap D → Good (f y D ks)) : Good (r.bind f) := by
  cases r with
  | ok y D ks => exact hf y D ks h
  | need i => trivial
  | bad => exact h.elim

section Inside

variable {c : Ty} (d : Tm [] c)

/-- **The reading `o` is inside a field when it waits for the environment**: from `D`, if it waits for the choice `i` of
the environment, a field waits for the same choice, and each run of `o` with a result makes that field known. -/
def Inside {β : Type} (o : DecisionMap → List Bool → Walk β) (D : DecisionMap) : Prop :=
  (∀ ks, Good (o D ks)) ∧ ∀ i, o D [] = .need i → Env d i → ∃ m, demand m (copy d 0 []) D [] = .need i ∧
    ∀ {ks y D' r}, o D ks = .ok y D' r → Done (demand m (copy d 0 [])) D'

/-- A value whose bits are all read like this. -/
def InsideVal (a : Ty) (x : L a) : Prop := ∀ (l : Leaf a) (D : DecisionMap), TwoMap D → Inside d (demand l x) D

variable {d} {β γ : Type} {D : DecisionMap}

theorem Inside.congr {o o' : DecisionMap → List Bool → Walk β} (h : ∀ ks, o D ks = o' D ks) (ho : Inside d o D) :
    Inside d o' D := by
  refine ⟨fun ks => h ks ▸ ho.1 ks, fun i hi hR => ?_⟩
  obtain ⟨m, hm, hd⟩ := ho.2 i ((h _).trans hi) hR
  exact ⟨m, hm, fun hr => hd ((h _).trans hr)⟩

theorem Inside.bind {o : DecisionMap → List Bool → Walk β} {f : β → DecisionMap → List Bool → Walk γ} (ro : Reading o)
    (tf : ∀ y, PairEnv.Traced (f y)) (ho : Inside d o D) (hf : ∀ y E, TwoMap E → Inside d (f y) E) :
    Inside d (fun D ks => (o D ks).bind f) D := by
  refine ⟨fun ks => (ho.1 ks).bind fun y E ks hE => (hf y E hE).1 ks, fun i hi hR => ?_⟩
  have h₀ := ho.1 []
  dsimp only at hi ⊢
  cases hr : o D [] with
  | bad => rw [hr] at hi; cases hi
  | need j =>
    rw [hr] at hi
    cases hi
    obtain ⟨m, hm, hd⟩ := ho.2 _ hr hR
    refine ⟨m, hm, fun {ks y D' r} h => ?_⟩
    cases hk : o D ks with
    | need j => rw [hk] at h; cases h
    | bad => rw [hk] at h; cases h
    | ok z D₁ r₁ =>
      rw [hk] at h
      exact (hd hk).mono (demand_reading m _) ((tf z).ends h).ext
  | ok z D₁ r₁ =>
    have hz := ro.done hr (Ext.refl D)
    have hD : TwoMap D := by rw [hz] at h₀; exact h₀
    rw [hz] at hi
    obtain ⟨m, hm, hd⟩ := (hf z D hD).2 i hi hR
    refine ⟨m, hm, fun {ks y D' r} h => hd (ks := ks) (y := y) (r := r) ?_⟩
    rwa [hz] at h

/-- A field is inside itself. -/
theorem inside_env : InsideVal d c (copy d 0 []) := fun l D hT => by
  refine ⟨fun ks => ?_, fun i hi _ => ⟨l, hi, fun h => ⟨_, (demand_ends l _ h).settled _ (Ext.refl _)⟩⟩⟩
  have h := copy_local d 0 [] hT (fun _ _ => rfl) l D D (PairEnv.beside_refl ..) ks
  change Like _ _ (demand l (copy d 0 []) D ks) (demand l (copy d 0 []) D ks) at h
  cases hr : demand l (copy d 0 []) D ks with
  | need i => trivial
  | bad => rw [hr] at h; exact h.elim
  | ok v D' r =>
    rw [hr] at h
    obtain ⟨_, _, n, hn, _, hnT, _⟩ := h
    show TwoMap D'
    rw [hn]
    exact two_append hnT hT

theorem InsideVal.choice {a : Ty} {i : ID} (hi : ¬ Env d i) {x₀ x₁ : Unit → L a} (h₀ : InsideVal d a (x₀ ()))
    (h₁ : InsideVal d a (x₁ ())) : InsideVal d a (choice2 i x₀ x₁) := fun l D hT => by
  cases hl : D.lookup i with
  | some d' =>
    obtain ⟨k, rfl⟩ := two_look hT hl
    cases k
    · refine (h₀ l D hT).congr fun ks => ?_
      unfold choice2
      rw [demand_choice]
      unfold atChoice
      rw [hl]
      rfl
    · refine (h₁ l D hT).congr fun ks => ?_
      unfold choice2
      rw [demand_choice]
      unfold atChoice
      rw [hl]
      rfl
  | none =>
    unfold choice2
    refine ⟨fun ks => ?_, fun j hj hR => ?_⟩
    · rw [demand_choice]
      unfold atChoice
      rw [hl]
      match ks with
      | [] => trivial
      | false :: ks => exact (h₀ l _ (hT.cons i false)).1 ks
      | true :: ks => exact (h₁ l _ (hT.cons i true)).1 ks
    · rw [demand_choice] at hj
      unfold atChoice at hj
      rw [hl] at hj
      cases hj
      exact (hi hR).elim

theorem InsideVal.ite {a : Ty} (n : Nat) {x : L .bit} {x₀ x₁ : Unit → L a} (hx : InsideVal d .bit x)
    (h₀ : InsideVal d a (x₀ ())) (h₁ : InsideVal d a (x₁ ())) : InsideVal d a (iteL n x₀ x₁ x) := fun l D hT => by
  refine Inside.congr (fun ks => (demand_ite l n x₀ x₁ x D ks ((hx .bit D hT).1 ks).not_bad).symm)
    (Inside.bind (demand_reading .bit x) (fun | false => demand_traced l _ | true => demand_traced l _) (hx .bit D hT)
      fun | false => h₀ l | true => h₁ l)

theorem InsideVal.fst {a b : Ty} (n : Nat) {x : L (.pair a b)} (h : InsideVal d (.pair a b) x) :
    InsideVal d a (fst.L n (show Pair.L (L a) (L b) from x)) := fun l D hT =>
  (h (.fst l) D hT).congr fun ks => (demand_fst l n x D ks ((h (.fst l) D hT).1 ks).not_bad).symm

theorem InsideVal.snd {a b : Ty} (n : Nat) {x : L (.pair a b)} (h : InsideVal d (.pair a b) x) :
    InsideVal d b (sndL n (show Pair.L (L a) (L b) from x)) := fun l D hT =>
  (h (.snd l) D hT).congr fun ks => (demand_snd l n x D ks ((h (.snd l) D hT).1 ks).not_bad).symm

theorem InsideVal.pair {a b : Ty} {x : L a} {y : L b} (hx : InsideVal d a x) (hy : InsideVal d b y) :
    InsideVal d (.pair a b) (Pair.L.mk x y)
  | .fst l, D, hT => hx l D hT
  | .snd l, D, hT => hy l D hT

variable (d) in
/-- A row of such values. Code is one at the supplies where it fits. -/
inductive InsideRow : {Γ : Ctx} → Row kics.Name Γ → Row FitName Γ → Prop
  | nil : InsideRow .nil .nil
  | shared {Γ : Ctx} {a : Ty} {τ : Row kics.Name Γ} {φ : Row FitName Γ} {x : L a} (hx : InsideVal d a x)
      (h : InsideRow τ φ) : InsideRow (.cons (b := .shared a) x τ) (.cons (b := .shared a) () φ)
  | code {Γ : Ctx} {a : Ty} {τ : Row kics.Name Γ} {φ : Row FitName Γ} {f : Supply → L a} {ψ : Supply → Prop}
      (hf : ∀ s, ψ s → InsideVal d a (f s)) (h : InsideRow τ φ) :
      InsideRow (.cons (b := .code a) f τ) (.cons (b := .code a) ψ φ)

theorem InsideRow.get_shared {a : Ty} {Γ : Ctx} {τ : Row kics.Name Γ} {φ : Row FitName Γ} (h : InsideRow d τ φ)
    (x : Var Γ (.shared a)) : InsideVal d a (τ.get x) := by
  induction h with
  | nil => cases x
  | shared hx _ ih => cases x with
    | here => exact hx
    | there x => exact ih x
  | code _ _ ih => cases x with
    | there x => exact ih x

theorem InsideRow.get_code {a : Ty} {Γ : Ctx} {τ : Row kics.Name Γ} {φ : Row FitName Γ} (h : InsideRow d τ φ)
    (x : Var Γ (.code a)) {s : Supply} (hs : φ.get x s) : InsideVal d a (τ.get x s) := by
  induction h with
  | nil => cases x
  | code hf _ ih => cases x with
    | here => exact hf s hs
    | there x => exact ih x hs
  | shared _ _ ih => cases x with
    | there x => exact ih x hs

/-- **A program whose own choices aren't the environment's is inside a field when it waits for the environment.** -/
theorem tr_inside (n₀ : Nat) : ∀ {Γ : Ctx} {a : Ty} (t : Tm Γ a) {τ : Row kics.Name Γ} {φ : Row FitName Γ}
    {s : Supply} {n : Nat}, Fits (fun i => ¬ Env d i) t φ s n → InsideRow d τ φ → InsideVal d a (tr kics n₀ t τ s n)
  | _, _, .lit false, _, _, _, _, _, _ => fun | .bit, _, hT => ⟨fun _ => hT, nofun⟩
  | _, _, .lit true, _, _, _, _, _, _ => fun | .bit, _, hT => ⟨fun _ => hT, nofun⟩
  | _, _, .choice _ e₀ e₁, τ, _, s, n, hF, h =>
    InsideVal.choice (x₀ := fun _ => tr kics n₀ e₀ τ s n) (x₁ := fun _ => tr kics n₀ e₁ τ s (n + e₀.sites)) hF.1
      (tr_inside n₀ e₀ hF.2.1 h) (tr_inside n₀ e₁ hF.2.2 h)
  | _, _, .ite x e₀ e₁, _, _, _, _, hF, h =>
    .ite n₀ (tr_inside n₀ x hF.1 h) (tr_inside n₀ e₀ hF.2.1 h) (tr_inside n₀ e₁ hF.2.2 h)
  | _, _, .pair e₁ e₂, _, _, _, _, hF, h => .pair (tr_inside n₀ e₁ hF.1 h) (tr_inside n₀ e₂ hF.2 h)
  | _, _, .fst e, _, _, _, _, hF, h => (tr_inside n₀ e hF h).fst n₀
  | _, _, .snd e, _, _, _, _, hF, h => (tr_inside n₀ e hF h).snd n₀
  | _, _, .var x, _, _, _, _, _, h => h.get_shared x
  | _, _, .call x, _, _, _, _, hF, h => h.get_code x hF
  | _, _, .letS e e', _, _, _, _, hF, h => tr_inside n₀ e' hF.2 (.shared (tr_inside n₀ e hF.1 h) h)
  | _, _, .letN e e', _, _, _, _, hF, h => tr_inside n₀ e' hF (.code (fun _ hs => tr_inside n₀ e hs h) h)

/-- **The piece, in its environment.** -/
theorem piece_inside (e : Tm [.shared c] .bit) (hT : TwoMap D) : Inside d (demand .bit (piece d e)) D := by
  have hF : Fits (fun i => ¬ Env d i) e (.cons (b := .shared c) () .nil) [] (0 + d.sites) := by
    refine fits_of_placed (κ := Unit) (P := fun _ => pieceOnly d e) (π := fun _ => .cons (b := .shared c) () .nil)
      (fun i site hi => ?_) e (fun _ k hk hk' q => ?_) (.shared .nil)
    · rintro ⟨q, k, rfl, _, hk⟩
      have hi := hi ()
      rw [pieceOnly_prog, ite_eq_left hk] at hi
      cases hi
    · have hk := Nat.not_lt.mpr hk
      exact ((pieceOnly_prog e q k).trans (ite_eq_right hk)).trans (place_body d e .nil _ hk)
  exact tr_inside 0 e hF (.shared inside_env .nil) .bit D hT

end Inside

end Cleap.Trace.Obs.FieldsEnv
