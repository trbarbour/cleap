import Cleap.Bridge.REP29Decide
import Cleap.Bridge.TraceValues

/-!
# Cleap.Bridge.REP43Says: bits that a program always answers in one way, read from its text (step REP43)

doc/TASK-LEAN-AFTER-692.md; doc/DESIGN.md D24, D33, Q22. A client that chooses its next question by an answer can only
choose where the answer varies. `says` reads from the text of a program which of its bits always have one value. It looks
at no run: a choice between two equal bits is one, and so is a condition that always goes one way.

**`demands_says`**: whatever is asked, in any order and with any list of alternatives, the answers are the bits of one
value of the program, and that value has the bits that `says` gives.
-/

namespace Cleap.Trace.Obs.FieldsEnv.Adaptive

open KicsLean

/-- What is known of the bits of a value: `none` where nothing is. -/
abbrev Hint (a : Ty) : Type := Leaf a → Option Bool

/-- The bit of a value at a leaf. -/
def bitAt : {a : Ty} → Leaf a → Val a → Bool
  | _, .bit, v => v
  | _, .fst l, v => bitAt l v.1
  | _, .snd l, v => bitAt l v.2

/-- The value has the bits of the hint. -/
def Hint.Holds {a : Ty} (h : Hint a) (v : Val a) : Prop := ∀ l b, h l = some b → bitAt l v = b

/-- What both hints say. -/
def Hint.meet {a : Ty} (h h' : Hint a) : Hint a := fun l => if h l = h' l then h l else none

/-- The bits of a name: of its value, or of every run of its code. -/
def HintName : Bind → Type
  | .shared a => Hint a
  | .code a => Hint a

/-- **The bits that a program always answers in one way.** -/
def says : {Γ : Ctx} → {a : Ty} → Tm Γ a → Row HintName Γ → Hint a
  | _, _, .lit b, _ => fun _ => some b
  | _, _, .choice _ e₀ e₁, η => (says e₀ η).meet (says e₁ η)
  | _, _, .ite c e₀ e₁, η => match says c η .bit with
    | some false => says e₀ η
    | some true => says e₁ η
    | none => (says e₀ η).meet (says e₁ η)
  | _, _, .pair e₁ e₂, η => fun
    | .fst l => says e₁ η l
    | .snd l => says e₂ η l
  | _, _, .fst e, η => fun l => says e η (.fst l)
  | _, _, .snd e, η => fun l => says e η (.snd l)
  | _, _, .var x, η => η.get x
  | _, _, .call x, η => η.get x
  | _, _, .letS e e', η => says e' (.cons (b := .shared _) (says e η) η)
  | _, _, .letN e e', η => says e' (.cons (b := .code _) (says e η) η)

/-- The values of a row have the bits of a row of hints. -/
inductive HoldsR : {Γ : Ctx} → Row FixedName Γ → Row HintName Γ → Prop
  | nil : HoldsR .nil .nil
  | shared {Γ : Ctx} {a : Ty} {η : Row FixedName Γ} {θ : Row HintName Γ} {v : Val a} {h : Hint a} (hv : h.Holds v)
      (hr : HoldsR η θ) : HoldsR (.cons (b := .shared a) v η) (.cons (b := .shared a) h θ)
  | code {Γ : Ctx} {a : Ty} {η : Row FixedName Γ} {θ : Row HintName Γ} {f : Supply → Val a} {h : Hint a}
      (hf : ∀ s, h.Holds (f s)) (hr : HoldsR η θ) : HoldsR (.cons (b := .code a) f η) (.cons (b := .code a) h θ)

theorem HoldsR.get_shared {Γ : Ctx} {η : Row FixedName Γ} {θ : Row HintName Γ} (h : HoldsR η θ) {a : Ty}
    (x : Var Γ (.shared a)) : Hint.Holds (a := a) (θ.get x) (η.get x) := by
  induction h with
  | nil => cases x
  | shared hv _ ih => cases x with
    | here => exact hv
    | there x => exact ih x
  | code _ _ ih => cases x with
    | there x => exact ih x

theorem HoldsR.get_code {Γ : Ctx} {η : Row FixedName Γ} {θ : Row HintName Γ} (h : HoldsR η θ) {a : Ty}
    (x : Var Γ (.code a)) (s : Supply) : Hint.Holds (a := a) (θ.get x) (η.get x s) := by
  induction h with
  | nil => cases x
  | code hf _ ih => cases x with
    | here => exact hf s
    | there x => exact ih x
  | shared _ _ ih => cases x with
    | there x => exact ih x

theorem Hint.meet_two {a : Ty} {h h' : Hint a} {v w : Val a} (hv : h.Holds v) (hw : h'.Holds w) (k : Bool) :
    (h.meet h').Holds (two k v w) := fun l b hb => by
  unfold Hint.meet at hb
  by_cases e : h l = h' l
  · rw [ite_eq_left e] at hb
    cases k
    · exact hv l b hb
    · exact hw l b (e ▸ hb)
  · rw [ite_eq_right e] at hb
    cases hb

/-- **The value of a program has the bits that its text says**, whatever is decided. -/
theorem says_fixed (σ : Oracle) : ∀ {Γ : Ctx} {a : Ty} (t : Tm Γ a) {η : Row FixedName Γ} {θ : Row HintName Γ},
    HoldsR η θ → ∀ s n, (says t θ).Holds (t.fixed σ η s n)
  | _, _, .lit b, _, _, _, _, _ => fun l b' h => by
    cases h
    cases l
    rfl
  | _, _, .choice _ e₀ e₁, _, _, h, s, n =>
    Hint.meet_two (says_fixed σ e₀ h s n) (says_fixed σ e₁ h s (n + e₀.sites)) _
  | _, _, .ite c e₀ e₁, η, θ, h, s, n => by
    have hc := says_fixed σ c h s n .bit
    have h₀ := says_fixed σ e₀ h s (n + c.sites)
    have h₁ := says_fixed σ e₁ h s (n + c.sites + e₀.sites)
    unfold says Tm.fixed
    cases hs : says c θ .bit with
    | none => exact Hint.meet_two h₀ h₁ _
    | some b =>
      have hc : c.fixed σ η s n = b := hc b hs
      rw [hc]
      cases b
      · exact h₀
      · exact h₁
  | _, _, .pair e₁ e₂, _, _, h, s, n => fun
    | .fst l => says_fixed σ e₁ h s n l
    | .snd l => says_fixed σ e₂ h s (n + e₁.sites) l
  | _, _, .fst e, _, _, h, s, n => fun l => says_fixed σ e h s n (.fst l)
  | _, _, .snd e, _, _, h, s, n => fun l => says_fixed σ e h s n (.snd l)
  | _, _, .var x, _, _, h, _, _ => h.get_shared x
  | _, _, .call x, _, _, h, s, n => h.get_code x (n :: s)
  | _, _, .letS e e', _, _, h, s, n => says_fixed σ e' (.shared (says_fixed σ e h s n) h) s (n + e.sites)
  | _, _, .letN e e', _, _, h, s, n => says_fixed σ e' (.code (fun s' => says_fixed σ e h s' 0) h) s n

/-! ## Answers are bits of one value -/

section Answers

variable {σ : Oracle}

/-- One answer: the bit of the value under any decisions that agree with the map. -/
theorem under_val : ∀ {a : Ty} (l : Leaf a) {x : L a} {D D' : DecisionMap} {ks r : List Bool} {v : Bool},
    demand l x D ks = .ok v D' r → Ext D D' ∧ ∀ {w : Val a}, Agrees σ D' → val σ a x = some w → bitAt l w = v
  | _, .bit, x, D, D', ks, r, v, h => by
    obtain ⟨b, D₁, ks₁, h₁, h₂⟩ := Walk.bind_eq_ok h
    cases h₂
    obtain ⟨hD, hv⟩ := walkBit_val (σ := σ) h₁
    exact ⟨hD, fun ha hw => Option.some.inj (hw.symm.trans (hv ha))⟩
  | .pair a b, .fst l, x, D, D', ks, r, v, h => by
    obtain ⟨⟨u, u'⟩, D₁, ks₁, h₁, h₂⟩ := Walk.bind_eq_ok h
    obtain ⟨hD, hv⟩ := walkPair_val (σ := σ) (f := val σ a) (g := val σ b) h₁
    obtain ⟨hD', hv'⟩ := under_val l (x := u) h₂
    exact ⟨hD.trans hD', fun ha hw => hv' ha (val_mk ((hv (ha.ext hD')).symm.trans hw)).1⟩
  | .pair a b, .snd l, x, D, D', ks, r, v, h => by
    obtain ⟨⟨u, u'⟩, D₁, ks₁, h₁, h₂⟩ := Walk.bind_eq_ok h
    obtain ⟨hD, hv⟩ := walkPair_val (σ := σ) (f := val σ a) (g := val σ b) h₁
    obtain ⟨hD', hv'⟩ := under_val l (x := u') h₂
    exact ⟨hD.trans hD', fun ha hw => hv' ha (val_mk ((hv (ha.ext hD')).symm.trans hw)).2⟩

theorem demands_val {a : Ty} {x : L a} : ∀ {ls : List (Leaf a)} {D D' : DecisionMap} {ks r vs : List Bool},
    demands ls x D ks = .ok vs D' r → Ext D D' ∧
      ∀ {w : Val a}, Agrees σ D' → val σ a x = some w → vs = ls.map (bitAt · w)
  | [], _, _, _, _, _, h => by cases h; exact ⟨Ext.refl _, fun _ _ => rfl⟩
  | l :: ls, D, D', ks, r, vs, h => by
    obtain ⟨v, D₁, ks₁, h₁, h⟩ := Walk.bind_eq_ok h
    obtain ⟨us, D₂, ks₂, h₂, h⟩ := Walk.bind_eq_ok h
    cases h
    obtain ⟨hD, hv⟩ := under_val (σ := σ) l h₁
    obtain ⟨hD', hv'⟩ := demands_val h₂
    refine ⟨hD.trans hD', fun ha hw => ?_⟩
    show _ = bitAt l _ :: ls.map _
    rw [hv (ha.ext hD') hw, hv' ha hw]

end Answers

/-- The decisions of a map, and `false` elsewhere. -/
def oracleOf (D : DecisionMap) : Oracle := fun i => match D.lookup i with
  | some k => altOf k
  | none => false

theorem oracleOf_agrees {D : DecisionMap} (hT : TwoMap D) : Agrees (oracleOf D) D := fun i k hi => by
  obtain ⟨b, rfl⟩ := two_look hT hi
  show _ = dec (match D.lookup i with
    | some k => altOf k
    | none => false)
  rw [hi]
  show _ = dec (altOf (dec b))
  rw [altOf_dec]

/-- The bits that a closed program always answers in one way. -/
def Says {a : Ty} (ρ : Hint a) (e : Tm [] a) : Prop := ∀ l b, ρ l = some b → says e .nil l = some b

/-- **All answers of one run are bits of one value**, and it has the bits that the text says. -/
theorem demands_says {a : Ty} {e : Tm [] a} {ls : List (Leaf a)} {ks vs r : List Bool} {D : DecisionMap}
    (h : demands ls (copy e 0 []) [] ks = .ok vs D r) :
    ∃ w : Val a, vs = ls.map (bitAt · w) ∧ ∀ {ρ : Hint a}, Says ρ e → ρ.Holds w := by
  have hT : TwoMap D := by
    have := PairEnv.root_run e ls ks
    rw [h] at this
    obtain ⟨_, _, n, rfl, _, hn, _⟩ := this
    exact two_append hn fun _ h => (List.not_mem_nil h).elim
  have hv := tr_val (σ := oracleOf D) 0 e .nil [] 0
  exact ⟨_, (demands_val h).2 (oracleOf_agrees hT) hv, fun hρ l b hl => says_fixed _ e .nil _ _ l b (hρ l b hl)⟩

end Cleap.Trace.Obs.FieldsEnv.Adaptive
