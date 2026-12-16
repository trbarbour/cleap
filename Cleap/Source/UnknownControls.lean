import Cleap.Source.Unknowns

/-!
# Two wrong semantics of unknowns and equality as negative controls (step S3, N3 and N4)

doc/TASK-S3.md, S3.2. As in step S1 (`Controls.lean`), each control is defined independently of
`Derives`, every rule written out again, so that an error in the real judgement cannot carry
over, and each is shown to disagree with `Derives` on one of the examples U1–U8.

* **N3, an unknown re-chosen at each use.** `DerivesRechoose` reads `let x := e₁; e₂` as
  `e₂[e₁/x]`, so `let x := free; (x, x)` becomes `(free, free)`. It admits `(0, 1)` for U2.
* **N4, equality on agreement of approximations.** `DerivesApproxEq` is `Derives` with one change: `=:=`
  succeeds when both sides derive a common approximation other than `⊥`. It gives U5
  (`let x := free; (x =:= succ x) &> x`) the observation `succ zero`: `x` and `succ x` agree
  on `succ ⊥`.

`DerivesRechoose` works on closed terms, where no variable is ever looked up; it has no rule
for `caseNat`, whose branch binds a value and not a term. Neither omission matters for N3,
which needs only `let`, `free` and pairs.
-/

namespace Cleap.Source

open Unknowns

/-! ## N3: an unknown re-chosen at each use -/

/-- Closed-term derivations with `let` read as substitution: each use of a variable bound to
`free` is a new unknown. -/
inductive DerivesRechoose : {a : Ty} → Tm [] a → Val a → Prop where
  | bot {a : Ty} {e : Tm [] a} : DerivesRechoose e .bot
  | let_ {a b : Ty} {e₁ : Tm [] a} {e₂ : Tm [a] b} {v : Val b} :
      DerivesRechoose (e₂.subst0 e₁) v → DerivesRechoose (.let_ e₁ e₂) v
  | choiceL {a : Ty} {e₁ e₂ : Tm [] a} {v : Val a} :
      DerivesRechoose e₁ v → DerivesRechoose (.choice e₁ e₂) v
  | choiceR {a : Ty} {e₁ e₂ : Tm [] a} {v : Val a} :
      DerivesRechoose e₂ v → DerivesRechoose (.choice e₁ e₂) v
  | zero : DerivesRechoose .zero .zero
  | one : DerivesRechoose .one .one
  | pair {a b : Ty} {e₁ : Tm [] a} {e₂ : Tm [] b} {v₁ : Val a} {v₂ : Val b} :
      DerivesRechoose e₁ v₁ → DerivesRechoose e₂ v₂ → DerivesRechoose (.pair e₁ e₂) (.pair v₁ v₂)
  | fst {a b : Ty} {e : Tm [] (.pair a b)} {v : Val a} :
      DerivesRechoose e (.pair v .bot) → DerivesRechoose (.fst e) v
  | snd {a b : Ty} {e : Tm [] (.pair a b)} {v : Val b} :
      DerivesRechoose e (.pair .bot v) → DerivesRechoose (.snd e) v
  | caseZero {c : Ty} {s : Tm [] .bit} {t f : Tm [] c} {v : Val c} :
      DerivesRechoose s .zero → DerivesRechoose t v → DerivesRechoose (.caseBit s t f) v
  | caseOne {c : Ty} {s : Tm [] .bit} {t f : Tm [] c} {v : Val c} :
      DerivesRechoose s .one → DerivesRechoose f v → DerivesRechoose (.caseBit s t f) v
  | nzero : DerivesRechoose .nzero .nzero
  | succ {e : Tm [] .nat} {v : Val .nat} : DerivesRechoose e v → DerivesRechoose (.succ e) (.succ v)
  | free {a : Ty} {v : Val a} : DerivesRechoose .free v
  | eq {a : Ty} {e₁ e₂ : Tm [] a} {w : Val a} :
      Total w → DerivesRechoose e₁ w → DerivesRechoose e₂ w → DerivesRechoose (.eq e₁ e₂) .one
  | guard {a : Ty} {c : Tm [] .bit} {e : Tm [] a} {v : Val a} :
      DerivesRechoose c .one → DerivesRechoose e v → DerivesRechoose (.guard c e) v

/-- Observations when an unknown is re-chosen at each use. -/
def ObsRechoose {a : Ty} (e : Tm [] a) (v : Val a) : Prop := Total v ∧ DerivesRechoose e v

/-- U2's body after substitution is U3: the substitution duplicates the unknown. -/
theorem u2_subst_body : Tm.subst0 (.pair Examples.v0 Examples.v0) (Tm.free : Tm [] .bit) = u3 :=
  rfl

/-- **N3.** Re-choosing the unknown at each use admits `(0, 1)` for U2, which the source
semantics excludes (U2). -/
theorem rechoose_disagrees_on_u2 :
    ¬ Obs u2 (.pair .zero .one) ∧ ObsRechoose u2 (.pair .zero .one) := by
  refine ⟨fun h => ?_, ⟨.pair .zero .one, .let_ (.pair .free .free)⟩⟩
  rcases (u2_obs _).mp h with h | h <;> cases h

/-! ## N4: equality on agreement of approximations -/

/-- `Derives` with one change: `=:=` succeeds on a common approximation other than `⊥`. -/
inductive DerivesApproxEq : {Γ : Ctx} → {a : Ty} → Env Γ → Tm Γ a → Val a → Prop where
  | bot {Γ : Ctx} {a : Ty} {ρ : Env Γ} {e : Tm Γ a} : DerivesApproxEq ρ e .bot
  | var {Γ : Ctx} {a : Ty} {ρ : Env Γ} {x : Var Γ a} {v : Val a} :
      v ⊑ ρ.get x → DerivesApproxEq ρ (.var x) v
  | let_ {Γ : Ctx} {a b : Ty} {ρ : Env Γ} {e₁ : Tm Γ a} {e₂ : Tm (a :: Γ) b} {u : Val a}
      {v : Val b} :
      DerivesApproxEq ρ e₁ u → DerivesApproxEq (.cons u ρ) e₂ v →
        DerivesApproxEq ρ (.let_ e₁ e₂) v
  | choiceL {Γ : Ctx} {a : Ty} {ρ : Env Γ} {e₁ e₂ : Tm Γ a} {v : Val a} :
      DerivesApproxEq ρ e₁ v → DerivesApproxEq ρ (.choice e₁ e₂) v
  | choiceR {Γ : Ctx} {a : Ty} {ρ : Env Γ} {e₁ e₂ : Tm Γ a} {v : Val a} :
      DerivesApproxEq ρ e₂ v → DerivesApproxEq ρ (.choice e₁ e₂) v
  | zero {Γ : Ctx} {ρ : Env Γ} : DerivesApproxEq ρ .zero .zero
  | one {Γ : Ctx} {ρ : Env Γ} : DerivesApproxEq ρ .one .one
  | pair {Γ : Ctx} {a b : Ty} {ρ : Env Γ} {e₁ : Tm Γ a} {e₂ : Tm Γ b} {v₁ : Val a}
      {v₂ : Val b} :
      DerivesApproxEq ρ e₁ v₁ → DerivesApproxEq ρ e₂ v₂ →
        DerivesApproxEq ρ (.pair e₁ e₂) (.pair v₁ v₂)
  | fst {Γ : Ctx} {a b : Ty} {ρ : Env Γ} {e : Tm Γ (.pair a b)} {v : Val a} :
      DerivesApproxEq ρ e (.pair v .bot) → DerivesApproxEq ρ (.fst e) v
  | snd {Γ : Ctx} {a b : Ty} {ρ : Env Γ} {e : Tm Γ (.pair a b)} {v : Val b} :
      DerivesApproxEq ρ e (.pair .bot v) → DerivesApproxEq ρ (.snd e) v
  | caseZero {Γ : Ctx} {c : Ty} {ρ : Env Γ} {s : Tm Γ .bit} {t f : Tm Γ c} {v : Val c} :
      DerivesApproxEq ρ s .zero → DerivesApproxEq ρ t v → DerivesApproxEq ρ (.caseBit s t f) v
  | caseOne {Γ : Ctx} {c : Ty} {ρ : Env Γ} {s : Tm Γ .bit} {t f : Tm Γ c} {v : Val c} :
      DerivesApproxEq ρ s .one → DerivesApproxEq ρ f v → DerivesApproxEq ρ (.caseBit s t f) v
  | nzero {Γ : Ctx} {ρ : Env Γ} : DerivesApproxEq ρ .nzero .nzero
  | succ {Γ : Ctx} {ρ : Env Γ} {e : Tm Γ .nat} {v : Val .nat} :
      DerivesApproxEq ρ e v → DerivesApproxEq ρ (.succ e) (.succ v)
  | caseNZero {Γ : Ctx} {c : Ty} {ρ : Env Γ} {s : Tm Γ .nat} {z : Tm Γ c}
      {f : Tm (.nat :: Γ) c} {v : Val c} :
      DerivesApproxEq ρ s .nzero → DerivesApproxEq ρ z v → DerivesApproxEq ρ (.caseNat s z f) v
  | caseSucc {Γ : Ctx} {c : Ty} {ρ : Env Γ} {s : Tm Γ .nat} {z : Tm Γ c}
      {f : Tm (.nat :: Γ) c} {u : Val .nat} {v : Val c} :
      DerivesApproxEq ρ s (.succ u) → DerivesApproxEq (.cons u ρ) f v →
        DerivesApproxEq ρ (.caseNat s z f) v
  | free {Γ : Ctx} {a : Ty} {ρ : Env Γ} {v : Val a} : DerivesApproxEq ρ .free v
  /-- The one change: a common approximation other than `⊥`, not a common total value. -/
  | eq {Γ : Ctx} {a : Ty} {ρ : Env Γ} {e₁ e₂ : Tm Γ a} {w : Val a} :
      w ≠ .bot → DerivesApproxEq ρ e₁ w → DerivesApproxEq ρ e₂ w →
        DerivesApproxEq ρ (.eq e₁ e₂) .one
  | guard {Γ : Ctx} {a : Ty} {ρ : Env Γ} {c : Tm Γ .bit} {e : Tm Γ a} {v : Val a} :
      DerivesApproxEq ρ c .one → DerivesApproxEq ρ e v → DerivesApproxEq ρ (.guard c e) v

/-- Observations under equality on agreement of approximations. -/
def ObsApproxEq {a : Ty} (e : Tm [] a) (v : Val a) : Prop := Total v ∧ DerivesApproxEq .nil e v

/-- **N4.** With equality on agreement of approximations, U5 observes `succ zero`: `x := succ zero`
derives `succ ⊥`, and so does `succ x`. The source semantics observes nothing (U5). -/
theorem approxEq_disagrees_on_u5 :
    ¬ Obs u5 (.succ .nzero) ∧ ObsApproxEq u5 (.succ .nzero) := by
  refine ⟨u5_obs _, ⟨.succ .nzero, ?_⟩⟩
  exact .let_ (u := .succ .nzero) .free
    (.guard (.eq (w := .succ .bot) nofun (.var (.succ .bot)) (.succ .bot)) (.var (Le.refl _)))

end Cleap.Source
