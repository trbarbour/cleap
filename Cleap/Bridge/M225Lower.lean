import Cleap.Bridge.M219Split

/-!
# Cleap.Bridge.M225Lower: a name that nobody uses is left out (step M225)

doc/TASK-LEAN-AFTER-1702.md M225; doc/reports/REPORT-M225.md. Once every `match` on a `Bool` unknown is the branch of its value (`M219Split.split`), the name of the unknown isn't used any more. The table's readers stop at a name of type `Bool`, even at such a one. `drop` leaves it
out. **`drop_iff`: the same values**, total or not.
-/

namespace Cleap.Bridge.M225Lower

open Cleap.Source (Ctx Ty Tm Var Val Env Derives Ren)

/-- The place of a variable without some of the names, if it has one. -/
abbrev Back (Γ Δ : Ctx) : Type := (a : Ty) → Var Γ a → Option (Var Δ a)

def Back.lift {Γ Δ : Ctx} {b : Ty} (k : Back Γ Δ) : Back (b :: Γ) (b :: Δ)
  | _, .here => some .here
  | a, .there x => (k a x).map .there

/-- Without the innermost name. -/
def unskip {Γ : Ctx} {b : Ty} : Back (b :: Γ) Γ
  | _, .here => none
  | _, .there x => some x

/-- Each term of an atom, at its new place. -/
def terms {Γ Δ : Ctx} (k : Back Γ Δ) : List (Int × Var Γ .nat) → Option (List (Int × Var Δ .nat))
  | [] => some []
  | (c, x) :: ts => match k _ x, terms k ts with
    | some y, some us => some ((c, y) :: us)
    | _, _ => none

/-- **The same query without some of the names**, if it uses none of them. -/
def lower : {Γ Δ : Ctx} → {a : Ty} → Back Γ Δ → Tm Γ a → Option (Tm Δ a)
  | _, _, _, k, .var x => (k _ x).map .var
  | _, _, _, k, .let_ e body => do return .let_ (← lower k e) (← lower k.lift body)
  | _, _, _, k, .choice l r => do return .choice (← lower k l) (← lower k r)
  | _, _, _, _, .failed => some .failed
  | _, _, _, _, .zero => some .zero
  | _, _, _, _, .one => some .one
  | _, _, _, k, .pair l r => do return .pair (← lower k l) (← lower k r)
  | _, _, _, k, .fst e => (lower k e).map .fst
  | _, _, _, k, .snd e => (lower k e).map .snd
  | _, _, _, k, .caseBit s t f => do return .caseBit (← lower k s) (← lower k t) (← lower k f)
  | _, _, _, _, .nzero => some .nzero
  | _, _, _, k, .succ e => (lower k e).map .succ
  | _, _, _, k, .caseNat s z f => do return .caseNat (← lower k s) (← lower k z) (← lower k.lift f)
  | _, _, _, _, .free => some .free
  | _, _, _, k, .eq l r => do return .eq (← lower k l) (← lower k r)
  | _, _, _, k, .guard c e => do return .guard (← lower k c) (← lower k e)
  | _, _, _, k, .atom r ts n => (terms k ts).map fun us => .atom r us n
  | _, _, _, k, .recNat s z f => do return .recNat (← lower k s) (← lower k z) (← lower k.lift.lift f)
  | _, _, _, k, .checked o x y => do return .checked o (← k _ x) (← k _ y)

/-- `r` puts each variable back where it was. -/
def Undoes {Γ Δ : Ctx} (r : Ren Δ Γ) (k : Back Γ Δ) : Prop := ∀ (a : Ty) (x : Var Γ a) (y : Var Δ a), k a x = some y → r a y = x

theorem Undoes.lift {Γ Δ : Ctx} {b : Ty} {r : Ren Δ Γ} {k : Back Γ Δ} (h : Undoes r k) : Undoes (r.lift (b := b)) k.lift := by
  intro a x y hk
  cases x with
  | here => cases hk; rfl
  | there x =>
    obtain ⟨y, hy, rfl⟩ := Option.map_eq_some_iff.mp hk
    exact congrArg Var.there (h _ _ _ hy)

theorem undoes_skip {Γ : Ctx} {b : Ty} : Undoes (Ren.skip (Γ := Γ) (b := b)) unskip := by
  intro a x y hk
  cases x with
  | here => cases hk
  | there x => cases hk; rfl

theorem terms_eq {Γ Δ : Ctx} {r : Ren Δ Γ} {k : Back Γ Δ} (h : Undoes r k) : ∀ {ts : List (Int × Var Γ .nat)} {us : List (Int × Var Δ .nat)}, terms k ts = some us → us.map (fun t => (t.1, r _ t.2)) = ts
  | [], _, hk => by cases hk; rfl
  | (c, x) :: ts, us, hk => by
    unfold terms at hk
    split at hk
    · rename_i hy hs
      cases hk
      rw [List.map_cons, terms_eq h hs, h _ _ _ hy]
    · cases hk

/-- What is left is the query, once the names are back. -/
theorem lower_eq {Γ Δ : Ctx} {a : Ty} (k : Back Γ Δ) (e : Tm Γ a) : ∀ {r : Ren Δ Γ} {e' : Tm Δ a}, Undoes r k → lower k e = some e' → e'.rename r = e := by
  fun_induction lower k e <;> intro r e' h hk <;>
    simp only [Option.map_eq_some_iff, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at hk
  case case1 => obtain ⟨y, hy, rfl⟩ := hk; simp only [Tm.rename, h _ _ _ hy]
  case case2 ih1 ih2 => obtain ⟨l, h1, m, h2, rfl⟩ := hk; simp only [Tm.rename, ih1 h h1, ih2 h.lift h2]
  case case3 ih1 ih2 => obtain ⟨l, h1, m, h2, rfl⟩ := hk; simp only [Tm.rename, ih1 h h1, ih2 h h2]
  case case7 ih1 ih2 => obtain ⟨l, h1, m, h2, rfl⟩ := hk; simp only [Tm.rename, ih1 h h1, ih2 h h2]
  case case8 ih => obtain ⟨l, h1, rfl⟩ := hk; simp only [Tm.rename, ih h h1]
  case case9 ih => obtain ⟨l, h1, rfl⟩ := hk; simp only [Tm.rename, ih h h1]
  case case10 ih1 ih2 ih3 => obtain ⟨l, h1, m, h2, n, h3, rfl⟩ := hk; simp only [Tm.rename, ih1 h h1, ih2 h h2, ih3 h h3]
  case case12 ih => obtain ⟨l, h1, rfl⟩ := hk; simp only [Tm.rename, ih h h1]
  case case13 ih1 ih2 ih3 => obtain ⟨l, h1, m, h2, n, h3, rfl⟩ := hk; simp only [Tm.rename, ih1 h h1, ih2 h h2, ih3 h.lift h3]
  case case15 ih1 ih2 => obtain ⟨l, h1, m, h2, rfl⟩ := hk; simp only [Tm.rename, ih1 h h1, ih2 h h2]
  case case16 ih1 ih2 => obtain ⟨l, h1, m, h2, rfl⟩ := hk; simp only [Tm.rename, ih1 h h1, ih2 h h2]
  case case17 => obtain ⟨us, hu, rfl⟩ := hk; simp only [Tm.rename, terms_eq h hu]
  case case18 ih1 ih2 ih3 => obtain ⟨l, h1, m, h2, n, h3, rfl⟩ := hk; simp only [Tm.rename, ih1 h h1, ih2 h h2, ih3 h.lift.lift h3]
  case case19 => obtain ⟨x, hx, y, hy, rfl⟩ := hk; simp only [Tm.rename, h _ _ _ hx, h _ _ _ hy]
  all_goals subst hk; rfl

/-- **Each name of type `Bool` that isn't used after it is left out**, whatever its value. -/
def drop : {Γ : Ctx} → {a : Ty} → Tm Γ a → Tm Γ a
  | _, _, .let_ (a := .bit) e body => (lower unskip (drop body)).getD (.let_ e (drop body))
  | _, _, .let_ e body => .let_ (drop e) (drop body)
  | _, _, .guard c e => .guard c (drop e)
  | _, _, .choice l r => .choice (drop l) (drop r)
  | _, _, e => e

theorem drop_iff {Γ : Ctx} {a : Ty} (e : Tm Γ a) : ∀ {ρ : Env Γ} {v : Val a}, Derives ρ (drop e) v ↔ Derives ρ e v := by
  fun_induction drop e with
  | case1 _ _ e body ih =>
    intro ρ v
    have hb : Derives ρ (.let_ e (drop body)) v ↔ Derives ρ (.let_ e body) v := by simp only [Derives.let_iff, ih]
    cases h : lower unskip (drop body) with
    | none => exact hb
    | some b =>
      rw [← hb, ← lower_eq unskip (drop body) undoes_skip h]
      exact Derives.let_unused_iff.symm
  | case2 _ _ _ e body _ ih1 ih2 => intro ρ v; simp only [Derives.let_iff, ih1, ih2]
  | case3 _ _ c e ih => intro ρ v; simp only [Derives.guard_iff, ih]
  | case4 _ _ l r ih1 ih2 => intro ρ v; rw [Derives.choice_iff, Derives.choice_iff, ih1, ih2]
  | case5 => exact .rfl

end Cleap.Bridge.M225Lower
