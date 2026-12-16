import Cleap.Source.Value

/-!
# The source judgement (step S1, decisions S1d and S1e)

`Derives ρ e v`: under the environment `ρ`, which gives each variable *one* approximate value,
the expression `e` can produce `v` by a finite derivation. The rules follow call-time choice
with let-rewriting (CRWL style):

* every expression derives `⊥` (`bot`);
* a variable derives everything below its one value (`var`);
* `let` chooses *one* approximation `u` of its bound expression, possibly `⊥`, and the body
  sees that same `u` at every use (`let_`) — this is what makes two uses of one binding
  different from two evaluations of one expression;
* a choice takes a value from either arm (`choiceL`, `choiceR`);
* `failed` has no rule of its own, so it derives only `⊥`;
* constructors derive themselves; pairs derive their fields independently;
* a projection demands only the field it returns (the other field may be `⊥`);
* a case demands only the constructor it inspects;
* (step S3) numbers are like the other constructors, and a case on a successor binds *one*
  approximation of the predecessor, as `let` does (G5);
* (S3, G6) an unknown `free` derives **every** approximate value of its type: bound by `let`,
  it is one value seen at every use (`let_`); unbound, each occurrence is its own unknown;
* (S3, G7) `a =:= b` derives success (`one`) when `a` and `b` derive one **total** value, and
  nothing else but `⊥`; `c &> e` derives `v` when `c` derives success and `e` derives `v`.

Choices recorded in `doc/reports/REPORT-S1.md`: the choice rules carry no "non-bottom" side
condition (S1d says the arm's observation is non-bottom); since `bot` already derives `⊥`
for every expression, the side condition removes duplicate derivations but no derivable
judgement, and leaving it out shortens every proof by one case.
-/

namespace Cleap.Source

/-- Environments: one approximate value per variable of the context. -/
inductive Env : Ctx → Type where
  | nil : Env []
  | cons {Γ : Ctx} {a : Ty} : Val a → Env Γ → Env (a :: Γ)

/-- The value of a variable. -/
def Env.get : {Γ : Ctx} → {a : Ty} → Env Γ → Var Γ a → Val a
  | _, _, .cons v _, .here => v
  | _, _, .cons _ ρ, .there x => ρ.get x

/-- The number a total numeral denotes (step C3d). -/
def Val.num? : {a : Ty} → Val a → Option Nat
  | _, .nzero => some 0
  | _, .succ v => (Val.num? v).map (· + 1)
  | _, _ => none

/-- The value `Σ c · x` of an atom's terms under `ρ`, if every variable is a total number
(step C3d). Written independently of the runtime's `LinAtom.sumRead`; the two meet only in the
bridge. -/
def linVal {Γ : Ctx} (ρ : Env Γ) : List (Int × Var Γ .nat) → Option Int
  | [] => some 0
  | (c, x) :: ts => match (ρ.get x).num?, linVal ρ ts with
    | some n, some s => some (c * n + s)
    | _, _ => none

/-- The relation of an atom on the value of its expression (step C3d). -/
def Rel.test : Rel → Int → Bool
  | .le, s => decide (s ≤ 0)
  | .eq, s => decide (s = 0)

/-- `Derives ρ e v` (S1d). -/
inductive Derives : {Γ : Ctx} → {a : Ty} → Env Γ → Tm Γ a → Val a → Prop where
  | bot {Γ : Ctx} {a : Ty} {ρ : Env Γ} {e : Tm Γ a} : Derives ρ e .bot
  | var {Γ : Ctx} {a : Ty} {ρ : Env Γ} {x : Var Γ a} {v : Val a} :
      v ⊑ ρ.get x → Derives ρ (.var x) v
  | let_ {Γ : Ctx} {a b : Ty} {ρ : Env Γ} {e₁ : Tm Γ a} {e₂ : Tm (a :: Γ) b} {u : Val a}
      {v : Val b} :
      Derives ρ e₁ u → Derives (.cons u ρ) e₂ v → Derives ρ (.let_ e₁ e₂) v
  | choiceL {Γ : Ctx} {a : Ty} {ρ : Env Γ} {e₁ e₂ : Tm Γ a} {v : Val a} :
      Derives ρ e₁ v → Derives ρ (.choice e₁ e₂) v
  | choiceR {Γ : Ctx} {a : Ty} {ρ : Env Γ} {e₁ e₂ : Tm Γ a} {v : Val a} :
      Derives ρ e₂ v → Derives ρ (.choice e₁ e₂) v
  | zero {Γ : Ctx} {ρ : Env Γ} : Derives ρ .zero .zero
  | one {Γ : Ctx} {ρ : Env Γ} : Derives ρ .one .one
  | pair {Γ : Ctx} {a b : Ty} {ρ : Env Γ} {e₁ : Tm Γ a} {e₂ : Tm Γ b} {v₁ : Val a}
      {v₂ : Val b} :
      Derives ρ e₁ v₁ → Derives ρ e₂ v₂ → Derives ρ (.pair e₁ e₂) (.pair v₁ v₂)
  | fst {Γ : Ctx} {a b : Ty} {ρ : Env Γ} {e : Tm Γ (.pair a b)} {v : Val a} :
      Derives ρ e (.pair v .bot) → Derives ρ (.fst e) v
  | snd {Γ : Ctx} {a b : Ty} {ρ : Env Γ} {e : Tm Γ (.pair a b)} {v : Val b} :
      Derives ρ e (.pair .bot v) → Derives ρ (.snd e) v
  | caseZero {Γ : Ctx} {c : Ty} {ρ : Env Γ} {s : Tm Γ .bit} {t f : Tm Γ c} {v : Val c} :
      Derives ρ s .zero → Derives ρ t v → Derives ρ (.caseBit s t f) v
  | caseOne {Γ : Ctx} {c : Ty} {ρ : Env Γ} {s : Tm Γ .bit} {t f : Tm Γ c} {v : Val c} :
      Derives ρ s .one → Derives ρ f v → Derives ρ (.caseBit s t f) v
  | nzero {Γ : Ctx} {ρ : Env Γ} : Derives ρ .nzero .nzero
  | succ {Γ : Ctx} {ρ : Env Γ} {e : Tm Γ .nat} {v : Val .nat} :
      Derives ρ e v → Derives ρ (.succ e) (.succ v)
  | caseNZero {Γ : Ctx} {c : Ty} {ρ : Env Γ} {s : Tm Γ .nat} {z : Tm Γ c} {f : Tm (.nat :: Γ) c}
      {v : Val c} :
      Derives ρ s .nzero → Derives ρ z v → Derives ρ (.caseNat s z f) v
  | caseSucc {Γ : Ctx} {c : Ty} {ρ : Env Γ} {s : Tm Γ .nat} {z : Tm Γ c} {f : Tm (.nat :: Γ) c}
      {u : Val .nat} {v : Val c} :
      Derives ρ s (.succ u) → Derives (.cons u ρ) f v → Derives ρ (.caseNat s z f) v
  | free {Γ : Ctx} {a : Ty} {ρ : Env Γ} {v : Val a} : Derives ρ .free v
  | eq {Γ : Ctx} {a : Ty} {ρ : Env Γ} {e₁ e₂ : Tm Γ a} {w : Val a} :
      Total w → Derives ρ e₁ w → Derives ρ e₂ w → Derives ρ (.eq e₁ e₂) .one
  | guard {Γ : Ctx} {a : Ty} {ρ : Env Γ} {c : Tm Γ .bit} {e : Tm Γ a} {v : Val a} :
      Derives ρ c .one → Derives ρ e v → Derives ρ (.guard c e) v
  /-- A linear atom succeeds when its variables are total numbers and the relation holds
  (step C3d). It never derives `zero`, as `eq` doesn't. -/
  | atom {Γ : Ctx} {ρ : Env Γ} {rel : Rel} {ts : List (Int × Var Γ .nat)} {k s : Int} :
      linVal ρ ts = some s → rel.test (s + k) = true → Derives ρ (.atom rel ts k) .one

/-- Observations of a closed expression (S1e): total values derivable in the empty
environment. There is no fuel and no timeout in this layer, so neither can be an observation. -/
def Obs {a : Ty} (e : Tm [] a) (v : Val a) : Prop := Total v ∧ Derives .nil e v

/-! ## R3: monotonicity -/

/-- **R3.** If `e` derives `v`, it derives everything below `v`. -/
theorem Derives.mono {Γ : Ctx} {a : Ty} {ρ : Env Γ} {e : Tm Γ a} {v : Val a}
    (h : Derives ρ e v) : ∀ {v' : Val a}, v' ⊑ v → Derives ρ e v' := by
  induction h with
  | bot => intro v' hle; rw [Le.bot_iff.mp hle]; exact .bot
  | var hx => intro v' hle; exact .var (hle.trans hx)
  | let_ _ _ _ ih₂ => intro v' hle; exact .let_ ‹_› (ih₂ hle)
  | choiceL _ ih => intro v' hle; exact .choiceL (ih hle)
  | choiceR _ ih => intro v' hle; exact .choiceR (ih hle)
  | zero =>
    intro v' hle
    rcases Le.zero_iff.mp hle with rfl | rfl
    · exact .bot
    · exact .zero
  | one =>
    intro v' hle
    rcases Le.one_iff.mp hle with rfl | rfl
    · exact .bot
    · exact .one
  | pair _ _ ih₁ ih₂ =>
    intro v' hle
    rcases Le.pair_iff.mp hle with rfl | ⟨v₁, v₂, rfl, h₁, h₂⟩
    · exact .bot
    · exact .pair (ih₁ h₁) (ih₂ h₂)
  | fst _ ih => intro v' hle; exact .fst (ih (.pair hle .bot))
  | snd _ ih => intro v' hle; exact .snd (ih (.pair .bot hle))
  | caseZero hs _ _ ih => intro v' hle; exact .caseZero hs (ih hle)
  | caseOne hs _ _ ih => intro v' hle; exact .caseOne hs (ih hle)
  | nzero =>
    intro v' hle
    rcases Le.nzero_iff.mp hle with rfl | rfl
    · exact .bot
    · exact .nzero
  | succ _ ih =>
    intro v' hle
    rcases Le.succ_iff.mp hle with rfl | ⟨v'', rfl, h⟩
    · exact .bot
    · exact .succ (ih h)
  | caseNZero hs _ _ ih => intro v' hle; exact .caseNZero hs (ih hle)
  | caseSucc hs _ _ ih => intro v' hle; exact .caseSucc hs (ih hle)
  | free => intro v' _; exact .free
  | eq ht h₁ h₂ =>
    intro v' hle
    rcases Le.one_iff.mp hle with rfl | rfl
    · exact .bot
    · exact .eq ht h₁ h₂
  | guard hc _ _ ih => intro v' hle; exact .guard hc (ih hle)
  | atom hs hr =>
    intro v' hle
    rcases Le.one_iff.mp hle with rfl | rfl
    · exact .bot
    · exact .atom hs hr

/-! ## Inversion: one equation per term former

These characterise `Derives` on each former. They are what the examples and the renaming
theorem are proved with, so no proof below inspects a derivation tree directly. -/

namespace Derives

variable {Γ : Ctx} {ρ : Env Γ}

theorem var_iff {a : Ty} {x : Var Γ a} {v : Val a} : Derives ρ (.var x) v ↔ v ⊑ ρ.get x :=
  ⟨fun h => by cases h with | bot => exact .bot | var h => exact h, .var⟩

theorem let_iff {a b : Ty} {e₁ : Tm Γ a} {e₂ : Tm (a :: Γ) b} {v : Val b} :
    Derives ρ (.let_ e₁ e₂) v ↔ ∃ u, Derives ρ e₁ u ∧ Derives (.cons u ρ) e₂ v := by
  constructor
  · intro h
    cases h with
    | bot => exact ⟨.bot, .bot, .bot⟩
    | let_ h₁ h₂ => exact ⟨_, h₁, h₂⟩
  · rintro ⟨u, h₁, h₂⟩
    exact .let_ h₁ h₂

theorem choice_iff {a : Ty} {e₁ e₂ : Tm Γ a} {v : Val a} :
    Derives ρ (.choice e₁ e₂) v ↔ Derives ρ e₁ v ∨ Derives ρ e₂ v := by
  constructor
  · intro h
    cases h with
    | bot => exact .inl .bot
    | choiceL h => exact .inl h
    | choiceR h => exact .inr h
  · rintro (h | h)
    · exact .choiceL h
    · exact .choiceR h

theorem failed_iff {a : Ty} {v : Val a} : Derives ρ (.failed : Tm Γ a) v ↔ v = .bot :=
  ⟨fun h => by cases h; rfl, fun h => h ▸ .bot⟩

theorem zero_iff {v : Val .bit} : Derives ρ (.zero : Tm Γ .bit) v ↔ v ⊑ .zero := by
  constructor
  · intro h; cases h <;> constructor
  · intro h; rcases Le.zero_iff.mp h with rfl | rfl
    · exact .bot
    · exact .zero

theorem one_iff {v : Val .bit} : Derives ρ (.one : Tm Γ .bit) v ↔ v ⊑ .one := by
  constructor
  · intro h; cases h <;> constructor
  · intro h; rcases Le.one_iff.mp h with rfl | rfl
    · exact .bot
    · exact .one

theorem coin_iff {v : Val .bit} : Derives ρ (.coin : Tm Γ .bit) v ↔ v ⊑ .zero ∨ v ⊑ .one := by
  rw [Tm.coin, choice_iff, zero_iff, one_iff]

theorem pair_iff {a b : Ty} {e₁ : Tm Γ a} {e₂ : Tm Γ b} {v : Val (.pair a b)} :
    Derives ρ (.pair e₁ e₂) v ↔
      v = .bot ∨ ∃ v₁ v₂, v = .pair v₁ v₂ ∧ Derives ρ e₁ v₁ ∧ Derives ρ e₂ v₂ := by
  constructor
  · intro h
    cases h with
    | bot => exact .inl rfl
    | pair h₁ h₂ => exact .inr ⟨_, _, rfl, h₁, h₂⟩
  · rintro (rfl | ⟨v₁, v₂, rfl, h₁, h₂⟩)
    · exact .bot
    · exact .pair h₁ h₂

/-- On a pair value, the pair former is exactly field-wise. -/
theorem pair_pair_iff {a b : Ty} {e₁ : Tm Γ a} {e₂ : Tm Γ b} {v₁ : Val a} {v₂ : Val b} :
    Derives ρ (.pair e₁ e₂) (.pair v₁ v₂) ↔ Derives ρ e₁ v₁ ∧ Derives ρ e₂ v₂ := by
  rw [pair_iff]
  constructor
  · rintro (h | ⟨w₁, w₂, h, h₁, h₂⟩)
    · cases h
    · cases h; exact ⟨h₁, h₂⟩
  · rintro ⟨h₁, h₂⟩; exact .inr ⟨_, _, rfl, h₁, h₂⟩

theorem fst_iff {a b : Ty} {e : Tm Γ (.pair a b)} {v : Val a} :
    Derives ρ (.fst e) v ↔ v = .bot ∨ Derives ρ e (.pair v .bot) := by
  constructor
  · intro h
    cases h with
    | bot => exact .inl rfl
    | fst h => exact .inr h
  · rintro (rfl | h)
    · exact .bot
    · exact .fst h

theorem snd_iff {a b : Ty} {e : Tm Γ (.pair a b)} {v : Val b} :
    Derives ρ (.snd e) v ↔ v = .bot ∨ Derives ρ e (.pair .bot v) := by
  constructor
  · intro h
    cases h with
    | bot => exact .inl rfl
    | snd h => exact .inr h
  · rintro (rfl | h)
    · exact .bot
    · exact .snd h

theorem caseBit_iff {c : Ty} {s : Tm Γ .bit} {t f : Tm Γ c} {v : Val c} :
    Derives ρ (.caseBit s t f) v ↔
      v = .bot ∨ (Derives ρ s .zero ∧ Derives ρ t v) ∨ (Derives ρ s .one ∧ Derives ρ f v) := by
  constructor
  · intro h
    cases h with
    | bot => exact .inl rfl
    | caseZero hs ht => exact .inr (.inl ⟨hs, ht⟩)
    | caseOne hs hf => exact .inr (.inr ⟨hs, hf⟩)
  · rintro (rfl | ⟨hs, ht⟩ | ⟨hs, hf⟩)
    · exact .bot
    · exact .caseZero hs ht
    · exact .caseOne hs hf

theorem nzero_iff {v : Val .nat} : Derives ρ (.nzero : Tm Γ .nat) v ↔ v ⊑ .nzero := by
  constructor
  · intro h; cases h <;> constructor
  · intro h; rcases Le.nzero_iff.mp h with rfl | rfl
    · exact .bot
    · exact .nzero

theorem succ_iff {e : Tm Γ .nat} {v : Val .nat} :
    Derives ρ (.succ e) v ↔ v = .bot ∨ ∃ v', v = .succ v' ∧ Derives ρ e v' := by
  constructor
  · intro h
    cases h with
    | bot => exact .inl rfl
    | succ h => exact .inr ⟨_, rfl, h⟩
  · rintro (rfl | ⟨v', rfl, h⟩)
    · exact .bot
    · exact .succ h

theorem succ_succ_iff {e : Tm Γ .nat} {v : Val .nat} :
    Derives ρ (.succ e) (.succ v) ↔ Derives ρ e v := by
  rw [succ_iff]
  constructor
  · rintro (h | ⟨v', h, h'⟩)
    · cases h
    · cases h; exact h'
  · intro h; exact .inr ⟨_, rfl, h⟩

theorem caseNat_iff {c : Ty} {s : Tm Γ .nat} {z : Tm Γ c} {f : Tm (.nat :: Γ) c} {v : Val c} :
    Derives ρ (.caseNat s z f) v ↔
      v = .bot ∨ (Derives ρ s .nzero ∧ Derives ρ z v) ∨
        ∃ u, Derives ρ s (.succ u) ∧ Derives (.cons u ρ) f v := by
  constructor
  · intro h
    cases h with
    | bot => exact .inl rfl
    | caseNZero hs hz => exact .inr (.inl ⟨hs, hz⟩)
    | caseSucc hs hf => exact .inr (.inr ⟨_, hs, hf⟩)
  · rintro (rfl | ⟨hs, hz⟩ | ⟨u, hs, hf⟩)
    · exact .bot
    · exact .caseNZero hs hz
    · exact .caseSucc hs hf

/-- An unknown derives every approximate value of its type (G6). -/
theorem free_iff {a : Ty} {v : Val a} : Derives ρ (.free : Tm Γ a) v ↔ True :=
  ⟨fun _ => trivial, fun _ => .free⟩

theorem eq_iff {a : Ty} {e₁ e₂ : Tm Γ a} {v : Val .bit} :
    Derives ρ (.eq e₁ e₂) v ↔
      v = .bot ∨ (v = .one ∧ ∃ w, Total w ∧ Derives ρ e₁ w ∧ Derives ρ e₂ w) := by
  constructor
  · intro h
    cases h with
    | bot => exact .inl rfl
    | eq ht h₁ h₂ => exact .inr ⟨rfl, _, ht, h₁, h₂⟩
  · rintro (rfl | ⟨rfl, w, ht, h₁, h₂⟩)
    · exact .bot
    · exact .eq ht h₁ h₂

/-- Equality succeeds exactly on a common total value (G7). -/
theorem eq_one_iff {a : Ty} {e₁ e₂ : Tm Γ a} :
    Derives ρ (.eq e₁ e₂) .one ↔ ∃ w, Total w ∧ Derives ρ e₁ w ∧ Derives ρ e₂ w := by
  rw [eq_iff]
  constructor
  · rintro (h | ⟨_, h⟩)
    · cases h
    · exact h
  · intro h; exact .inr ⟨rfl, h⟩

theorem guard_iff {a : Ty} {c : Tm Γ .bit} {e : Tm Γ a} {v : Val a} :
    Derives ρ (.guard c e) v ↔ v = .bot ∨ (Derives ρ c .one ∧ Derives ρ e v) := by
  constructor
  · intro h
    cases h with
    | bot => exact .inl rfl
    | guard hc he => exact .inr ⟨hc, he⟩
  · rintro (rfl | ⟨hc, he⟩)
    · exact .bot
    · exact .guard hc he

/-- An atom derives success exactly when its terms have a value satisfying the relation
(step C3d). -/
theorem atom_iff {rel : Rel} {ts : List (Int × Var Γ .nat)} {k : Int} {v : Val .bit} :
    Derives ρ (.atom rel ts k) v ↔
      v = .bot ∨ (v = .one ∧ ∃ s, linVal ρ ts = some s ∧ rel.test (s + k) = true) := by
  constructor
  · intro h
    cases h with
    | bot => exact .inl rfl
    | atom hs hr => exact .inr ⟨rfl, _, hs, hr⟩
  · rintro (rfl | ⟨rfl, s, hs, hr⟩)
    · exact .bot
    · exact .atom hs hr

theorem atom_one_iff {rel : Rel} {ts : List (Int × Var Γ .nat)} {k : Int} :
    Derives ρ (.atom rel ts k) .one ↔ ∃ s, linVal ρ ts = some s ∧ rel.test (s + k) = true := by
  rw [atom_iff]
  constructor
  · rintro (h | ⟨_, h⟩)
    · cases h
    · exact h
  · intro h; exact .inr ⟨rfl, h⟩

end Derives

end Cleap.Source
