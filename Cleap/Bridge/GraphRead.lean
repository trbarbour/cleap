import Cleap.Source.Checked

/-!
# Cleap.Bridge.GraphRead: the readable graph of a guarded query (step U1.4)

doc/TASK-U1.md V4, V5. The graph requests state the user's graph over the source term with the input
substituted (`selGraph q.sel q.body u v`). For a body that is **a guard of atoms over the public
input and a result built from it**, the graph is a predicate in arithmetic: for
`qa := let p : N × N := free; atom!(1 ≤ p.1) &> p`, at the input `(k, j)` it holds exactly for
`v = (k, j)` when `1 ≤ k`. This module proves, once, the theorem the generator instantiates
(`readGuards`, `atom_le_iff`, `atom_eq_iff`); the generator (`Cleap.Bridge.GraphGen`) recognises the
shape and emits `q.graph_iff` as one application of them, checked by the kernel.

**Deterministic terms read by evaluation.** On the fragment without unknowns, choices, failure,
cases, recursion, unification and numerals (`Tm.det`: variables, `let`, pairs, projections, atoms and
guards), a term derives exactly the approximations of one partial value, computed by `dev` over an
environment of partial denotations (`PD`: numbers as `Nat`, so that no numeral `Val.ofNat k` with a
variable `k` blocks the computation): `derives_iff_dev`. A `let` stays lazy (a binding with no value
is `⊥`, `PD.bot`), a false atom derives only `⊥`, and a guard whose condition is not `one` makes the
whole term `⊥`.

**Not a normaliser** (V5). `readGuards` reads a list of guards over a deterministic result; the
generator accepts a body only when every guard is an atom whose operands are the public inputs or
fields of them, and the result is full (every leaf a number). The readable form of each atom is its
linear form with every coefficient moved to the side where it is positive, over `Nat`
(`posN ≤ negN`, `posN = negN`), with a coefficient `1` and a constant `0` left out.
-/

namespace Cleap.Bridge.GraphRead

open Cleap.Source

/-! ## Partial denotations -/

/-- **A partial denotation** of a source type: `⊥`, a bit, a number as a `Nat`, or a pair of partial
denotations. Its encoding (`PD.enc`) is the approximate value it stands for. -/
inductive PD : Ty → Type where
  | bot {a : Ty} : PD a
  | bit (b : Bool) : PD .bit
  | num (n : Nat) : PD .nat
  | pair {a b : Ty} : PD a → PD b → PD (.pair a b)

/-- The approximate value a partial denotation stands for. -/
def PD.enc : {a : Ty} → PD a → Val a
  | _, .bot => .bot
  | _, .bit false => .zero
  | _, .bit true => .one
  | _, .num n => Val.ofNat n
  | _, .pair x y => .pair x.enc y.enc

/-- The first field of a partial pair. -/
def PD.fst {a b : Ty} : PD (.pair a b) → PD a
  | .pair x _ => x
  | .bot => .bot

/-- The second field of a partial pair. -/
def PD.snd {a b : Ty} : PD (.pair a b) → PD b
  | .pair _ y => y
  | .bot => .bot

/-- The number of a partial number. -/
def PD.num? : PD .nat → Option Nat
  | .num n => some n
  | .bot => none

/-- Every leaf is defined: the encoding is total (`PD.total_of_full`). -/
def PD.full : {a : Ty} → PD a → Bool
  | _, .bot => false
  | _, .bit _ => true
  | _, .num _ => true
  | _, .pair x y => x.full && y.full

theorem PD.total_of_full : {a : Ty} → (x : PD a) → x.full = true → Total x.enc
  | _, .bot, h => by simp [PD.full] at h
  | _, .bit false, _ => .zero
  | _, .bit true, _ => .one
  | _, .num n, _ => Total.ofNat n
  | _, .pair x y, h => by
    simp only [PD.full, Bool.and_eq_true] at h
    exact .pair (PD.total_of_full x h.1) (PD.total_of_full y h.2)

theorem PD.num?_enc : (x : PD .nat) → x.enc.num? = x.num?
  | .num n => Checked.num_ofNat n
  | .bot => rfl

/-- An environment of partial denotations. -/
inductive PEnv : Ctx → Type where
  | nil : PEnv []
  | cons {Γ : Ctx} {a : Ty} : PD a → PEnv Γ → PEnv (a :: Γ)

/-- The denotation of a variable. -/
def PEnv.get : {Γ : Ctx} → {a : Ty} → PEnv Γ → Var Γ a → PD a
  | _, _, .cons d _, .here => d
  | _, _, .cons _ δ, .there x => δ.get x

/-- The environment of approximate values a partial environment stands for. -/
def PEnv.enc : {Γ : Ctx} → PEnv Γ → Env Γ
  | _, .nil => .nil
  | _, .cons d δ => .cons d.enc δ.enc

theorem PEnv.enc_get : {Γ : Ctx} → {a : Ty} → (δ : PEnv Γ) → (x : Var Γ a) →
    δ.enc.get x = (δ.get x).enc
  | _, _, .cons _ _, .here => rfl
  | _, _, .cons _ δ, .there x => PEnv.enc_get δ x

/-- The value `Σ c · x` of an atom's terms under `δ`, if every variable is a number (as `linVal`). -/
def linD {Γ : Ctx} (δ : PEnv Γ) : List (Int × Var Γ .nat) → Option Int
  | [] => some 0
  | (c, x) :: ts => match (δ.get x).num?, linD δ ts with
    | some n, some s => some (c * n + s)
    | _, _ => none

theorem linVal_enc {Γ : Ctx} (δ : PEnv Γ) : (ts : List (Int × Var Γ .nat)) →
    linVal δ.enc ts = linD δ ts
  | [] => rfl
  | (c, x) :: ts => by
    unfold linVal linD
    rw [PEnv.enc_get, PD.num?_enc, linVal_enc δ ts]
    cases (δ.get x).num? <;> cases linD δ ts <;> rfl

/-! ## Evaluation of deterministic terms -/

/-- **The fragment read by evaluation**: variables, `let`, pairs, projections, atoms and guards. -/
def Tm.det : {Γ : Ctx} → {a : Ty} → Tm Γ a → Bool
  | _, _, .var _ => true
  | _, _, .let_ e b => Tm.det e && Tm.det b
  | _, _, .pair e₁ e₂ => Tm.det e₁ && Tm.det e₂
  | _, _, .fst e => Tm.det e
  | _, _, .snd e => Tm.det e
  | _, _, .atom _ _ _ => true
  | _, _, .guard c e => Tm.det c && Tm.det e
  | _, _, _ => false

/-- **The partial value** of a term of the fragment (`⊥` outside it). A `let` binds the partial value
of its bound term, `⊥` included (laziness); a false atom is `⊥`, since an atom derives only success. -/
def dev : {Γ : Ctx} → {a : Ty} → Tm Γ a → PEnv Γ → PD a
  | _, _, .var x, δ => δ.get x
  | _, _, .let_ e b, δ => dev b (.cons (dev e δ) δ)
  | _, _, .pair e₁ e₂, δ => .pair (dev e₁ δ) (dev e₂ δ)
  | _, _, .fst e, δ => (dev e δ).fst
  | _, _, .snd e, δ => (dev e δ).snd
  | _, _, .atom rel ts k, δ => match linD δ ts with
    | some s => if rel.test (s + k) then .bit true else .bot
    | none => .bot
  | _, _, .guard c e, δ => match dev c δ with
    | .bit true => dev e δ
    | _ => .bot
  | _, _, _, _ => .bot

theorem pair_bot_le_fst {a b : Ty} {v : Val a} (x : PD (.pair a b)) :
    (v = .bot ∨ Val.pair v (.bot : Val b) ⊑ x.enc) ↔ v ⊑ x.fst.enc := by
  cases x with
  | bot =>
    show (v = .bot ∨ Val.pair v .bot ⊑ .bot) ↔ v ⊑ .bot
    exact ⟨fun h => h.elim (fun h => h ▸ .bot) (fun h => by cases h), fun h => .inl (Le.bot_iff.mp h)⟩
  | pair x y =>
    show (v = .bot ∨ Val.pair v .bot ⊑ .pair x.enc y.enc) ↔ v ⊑ x.enc
    exact ⟨fun h => h.elim (fun h => h ▸ .bot) (fun h => by cases h with | pair h₁ _ => exact h₁),
      fun h => .inr (.pair h .bot)⟩

theorem bot_pair_le_snd {a b : Ty} {v : Val b} (x : PD (.pair a b)) :
    (v = .bot ∨ Val.pair (.bot : Val a) v ⊑ x.enc) ↔ v ⊑ x.snd.enc := by
  cases x with
  | bot =>
    show (v = .bot ∨ Val.pair .bot v ⊑ .bot) ↔ v ⊑ .bot
    exact ⟨fun h => h.elim (fun h => h ▸ .bot) (fun h => by cases h), fun h => .inl (Le.bot_iff.mp h)⟩
  | pair x y =>
    show (v = .bot ∨ Val.pair .bot v ⊑ .pair x.enc y.enc) ↔ v ⊑ y.enc
    exact ⟨fun h => h.elim (fun h => h ▸ .bot) (fun h => by cases h with | pair _ h₂ => exact h₂),
      fun h => .inr (.pair .bot h)⟩

theorem one_le_enc (x : PD .bit) : (Val.one ⊑ x.enc) ↔ x = .bit true := by
  cases x with
  | bot => constructor <;> intro h <;> cases h
  | bit b =>
    cases b with
    | false => constructor <;> intro h <;> cases h
    | true => exact ⟨fun _ => rfl, fun _ => Le.one⟩

/-- **A deterministic term derives exactly the approximations of its partial value.** -/
theorem derives_iff_dev {Γ : Ctx} {a : Ty} (t : Tm Γ a) (ht : Tm.det t = true) :
    ∀ (δ : PEnv Γ) (v : Val a), Derives δ.enc t v ↔ v ⊑ (dev t δ).enc := by
  induction t with
  | var x =>
    intro δ v
    rw [Derives.var_iff, PEnv.enc_get]; rfl
  | let_ e b ihe ihb =>
    simp only [Tm.det, Bool.and_eq_true] at ht
    intro δ v
    rw [Derives.let_iff]
    constructor
    · rintro ⟨u, hu, hb⟩
      have hu' := (ihe ht.1 δ u).mp hu
      have hb' : Derives (PEnv.cons (dev e δ) δ).enc b v :=
        hb.env_mono (Env.Le.cons hu' (fun _ _ => Le.refl _))
      exact (ihb ht.2 _ v).mp hb'
    · intro h
      exact ⟨(dev e δ).enc, (ihe ht.1 δ _).mpr (Le.refl _), (ihb ht.2 (.cons (dev e δ) δ) v).mpr h⟩
  | pair e₁ e₂ ih₁ ih₂ =>
    simp only [Tm.det, Bool.and_eq_true] at ht
    intro δ v
    rw [Derives.pair_iff]
    show _ ↔ v ⊑ Val.pair (dev e₁ δ).enc (dev e₂ δ).enc
    rw [Le.pair_iff]
    constructor
    · rintro (rfl | ⟨v₁, v₂, rfl, h₁, h₂⟩)
      · exact .inl rfl
      · exact .inr ⟨v₁, v₂, rfl, (ih₁ ht.1 δ v₁).mp h₁, (ih₂ ht.2 δ v₂).mp h₂⟩
    · rintro (rfl | ⟨v₁, v₂, rfl, h₁, h₂⟩)
      · exact .inl rfl
      · exact .inr ⟨v₁, v₂, rfl, (ih₁ ht.1 δ v₁).mpr h₁, (ih₂ ht.2 δ v₂).mpr h₂⟩
  | fst e ih =>
    intro δ v
    rw [Derives.fst_iff, ih ht δ]
    exact pair_bot_le_fst (dev e δ)
  | snd e ih =>
    intro δ v
    rw [Derives.snd_iff, ih ht δ]
    exact bot_pair_le_snd (dev e δ)
  | atom rel ts k =>
    intro δ v
    rw [Derives.atom_iff, linVal_enc]
    show _ ↔ v ⊑ (match linD δ ts with
      | some s => if rel.test (s + k) then PD.bit true else .bot
      | none => .bot : PD .bit).enc
    cases hl : linD δ ts with
    | none =>
      show _ ↔ v ⊑ .bot
      rw [Le.bot_iff]
      exact ⟨fun h => h.elim id (fun ⟨_, s, hs, _⟩ => absurd hs (by simp)), .inl⟩
    | some s =>
      show _ ↔ v ⊑ (if rel.test (s + k) then PD.bit true else PD.bot).enc
      cases hr : rel.test (s + k) with
      | false =>
        show _ ↔ v ⊑ .bot
        rw [Le.bot_iff]
        refine ⟨fun h => h.elim id (fun ⟨_, s', hs, ht'⟩ => ?_), .inl⟩
        cases hs; rw [hr] at ht'; cases ht'
      | true =>
        show _ ↔ v ⊑ .one
        rw [Le.one_iff]
        exact ⟨fun h => h.elim .inl (fun ⟨h, _⟩ => .inr h),
          fun h => h.elim .inl (fun h => .inr ⟨h, s, rfl, hr⟩)⟩
  | guard c e ihc ihe =>
    simp only [Tm.det, Bool.and_eq_true] at ht
    intro δ v
    rw [Derives.guard_iff, ihc ht.1 δ, ihe ht.2 δ, one_le_enc]
    show _ ↔ v ⊑ (match dev c δ with | .bit true => dev e δ | _ => .bot : PD _).enc
    cases hc : dev c δ with
    | bot =>
      show _ ↔ v ⊑ .bot
      rw [Le.bot_iff]
      exact ⟨fun h => h.elim id (fun ⟨h, _⟩ => absurd h (by intro h; cases h)), .inl⟩
    | bit b =>
      cases b with
      | false =>
        show _ ↔ v ⊑ .bot
        rw [Le.bot_iff]
        exact ⟨fun h => h.elim id (fun ⟨h, _⟩ => absurd h (by intro h; cases h)), .inl⟩
      | true =>
        exact ⟨fun h => h.elim (fun h => h ▸ .bot) (fun ⟨_, h⟩ => h), fun h => .inr ⟨rfl, h⟩⟩
  | _ => exact absurd ht (by simp [Tm.det])

/-! ## A list of guards over a result -/

/-- `guard c₁ (guard c₂ (… r))`. -/
def guards {Γ : Ctx} {a : Ty} : List (Tm Γ .bit) → Tm Γ a → Tm Γ a
  | [], r => r
  | c :: cs, r => .guard c (guards cs r)

/-- Each guard is `one`, and then `P`: `dev c₁ δ = .bit true ∧ (dev c₂ δ = .bit true ∧ (… ∧ P))`. -/
def GuardsRead {Γ : Ctx} (δ : PEnv Γ) : List (Tm Γ .bit) → Prop → Prop
  | [], P => P
  | c :: cs, P => dev c δ = .bit true ∧ GuardsRead δ cs P

theorem det_guards {Γ : Ctx} {a : Ty} (r : Tm Γ a) :
    (cs : List (Tm Γ .bit)) → Tm.det (guards cs r) = (cs.all Tm.det && Tm.det r)
  | [] => by simp [guards]
  | c :: cs => by simp [guards, Tm.det, det_guards r cs, Bool.and_assoc]

/-- **The readable graph of a list of guards** over a full deterministic result: a total value is
derived exactly when every guard is `one` and the value is the result's. -/
theorem readGuards {Γ : Ctx} {a : Ty} (δ : PEnv Γ) (cs : List (Tm Γ .bit)) (r : Tm Γ a)
    (hdet : Tm.det (guards cs r) = true) (hfull : (dev r δ).full = true) (v : Val a) :
    (Total v ∧ Derives δ.enc (guards cs r) v) ↔ GuardsRead δ cs (v = (dev r δ).enc) := by
  rw [derives_iff_dev _ hdet]
  clear hdet
  induction cs with
  | nil =>
    show (Total v ∧ v ⊑ (dev r δ).enc) ↔ v = (dev r δ).enc
    exact ⟨fun ⟨ht, h⟩ => ht.le_eq h, fun h => by subst h; exact ⟨PD.total_of_full _ hfull, Le.refl _⟩⟩
  | cons c cs ih =>
    show (Total v ∧ v ⊑ (match dev c δ with | .bit true => dev (guards cs r) δ | _ => .bot : PD a).enc)
      ↔ (dev c δ = .bit true ∧ GuardsRead δ cs (v = (dev r δ).enc))
    cases hc : dev c δ with
    | bot =>
      exact ⟨fun ⟨ht, h⟩ => absurd (Le.bot_iff.mp h) ht.ne_bot, fun ⟨h, _⟩ => by cases h⟩
    | bit b =>
      cases b with
      | false =>
        exact ⟨fun ⟨ht, h⟩ => absurd (Le.bot_iff.mp h) ht.ne_bot, fun ⟨h, _⟩ => by cases h⟩
      | true => exact ⟨fun h => ⟨rfl, ih.mp h⟩, fun ⟨_, h⟩ => ih.mpr h⟩

/-! ## Atoms in arithmetic -/

/-- `Σ c · n` over a list of coefficients and numbers (the shape `linD` computes). -/
def sumI : List (Int × Nat) → Int
  | [] => 0
  | (c, n) :: ps => c * n + sumI ps

/-- `c · n`, written `n` when `c = 1`. -/
def term (c n : Nat) : Nat := if c = 1 then n else c * n

/-- `Σ c · n + m` over `Nat`, with a constant `0` left out after a term. -/
def sumN : List (Nat × Nat) → Nat → Nat
  | [], m => m
  | [(c, n)], 0 => term c n
  | (c, n) :: ps, m => term c n + sumN ps m

/-- The terms with a positive coefficient, and the positive part of the constant. -/
def posN (ps : List (Int × Nat)) (k : Int) : Nat :=
  sumN (ps.filterMap fun (c, n) => if 0 < c then some (c.toNat, n) else none)
    (if 0 < k then k.toNat else 0)

/-- The terms with a negative coefficient, negated, and the negative part of the constant. -/
def negN (ps : List (Int × Nat)) (k : Int) : Nat :=
  sumN (ps.filterMap fun (c, n) => if c < 0 then some ((-c).toNat, n) else none)
    (if k < 0 then (-k).toNat else 0)

theorem term_cast (c n : Nat) : (term c n : Int) = c * n := by
  unfold term
  split
  · subst_vars; simp
  · simp

theorem sumN_cast : (l : List (Nat × Nat)) → (m : Nat) →
    (sumN l m : Int) = (l.map fun (c, n) => (c : Int) * n).sum + m
  | [], m => by simp [sumN]
  | [(c, n)], 0 => by simp [sumN, term_cast]
  | [(c, n)], m + 1 => by simp [sumN, term_cast]
  | (c, n) :: (p :: ps), m => by
    rw [show sumN ((c, n) :: p :: ps) m = term c n + sumN (p :: ps) m from rfl]
    simp only [Int.natCast_add, term_cast, sumN_cast (p :: ps) m, List.map_cons, List.sum_cons,
      Int.add_assoc]

theorem toNat_of_pos {c : Int} (h : 0 < c) : (c.toNat : Int) = c := Int.toNat_of_nonneg (Int.le_of_lt h)

/-- The positive terms of a list, as `posN` selects them. -/
def posL (ps : List (Int × Nat)) : List (Nat × Nat) :=
  ps.filterMap fun (c, n) => if 0 < c then some (c.toNat, n) else none

/-- The negative terms of a list, negated, as `negN` selects them. -/
def negL (ps : List (Int × Nat)) : List (Nat × Nat) :=
  ps.filterMap fun (c, n) => if c < 0 then some ((-c).toNat, n) else none

/-- `Σ c · n` over `Int`. -/
def castSum (l : List (Nat × Nat)) : Int := (l.map fun (c, n) => (c : Int) * n).sum

theorem castSum_cons (c n : Nat) (l : List (Nat × Nat)) :
    castSum ((c, n) :: l) = (c : Int) * n + castSum l := by
  simp [castSum]

theorem pos_sub_neg : (ps : List (Int × Nat)) → castSum (posL ps) - castSum (negL ps) = sumI ps
  | [] => rfl
  | (c, n) :: ps => by
    have ih := pos_sub_neg ps
    have hs : sumI ((c, n) :: ps) = c * n + sumI ps := rfl
    rcases Int.lt_trichotomy c 0 with h | h | h
    · have h' : ¬ (0 < c) := Int.not_lt.mpr (Int.le_of_lt h)
      have e1 : posL ((c, n) :: ps) = posL ps := by simp [posL, h']
      have e2 : negL ((c, n) :: ps) = ((-c).toNat, n) :: negL ps := by
        simp [negL, h]
      rw [e1, e2, castSum_cons, hs, toNat_of_pos (Int.neg_pos_of_neg h), ← ih, Int.neg_mul]
      omega
    · subst h
      have e1 : posL ((0, n) :: ps) = posL ps := by simp [posL]
      have e2 : negL ((0, n) :: ps) = negL ps := by simp [negL]
      rw [e1, e2, hs, ← ih]; simp
    · have h' : ¬ (c < 0) := Int.not_lt.mpr (Int.le_of_lt h)
      have e1 : posL ((c, n) :: ps) = (c.toNat, n) :: posL ps := by
        simp [posL, h]
      have e2 : negL ((c, n) :: ps) = negL ps := by simp [negL, h']
      rw [e1, e2, castSum_cons, hs, toNat_of_pos h, ← ih]
      omega

theorem posN_sub_negN (ps : List (Int × Nat)) (k : Int) :
    (posN ps k : Int) - negN ps k = sumI ps + k := by
  show (sumN (posL ps) _ : Int) - sumN (negL ps) _ = _
  rw [sumN_cast, sumN_cast, ← pos_sub_neg ps]
  show castSum (posL ps) + _ - (castSum (negL ps) + _) = _
  rcases Int.lt_trichotomy k 0 with h | h | h
  · have h' : ¬ (0 < k) := Int.not_lt.mpr (Int.le_of_lt h)
    simp only [h, h', if_true, if_false]
    rw [toNat_of_pos (Int.neg_pos_of_neg h)]; omega
  · subst h; simp
  · have h' : ¬ (k < 0) := Int.not_lt.mpr (Int.le_of_lt h)
    simp only [h, h', if_true, if_false]
    rw [toNat_of_pos h]; omega

/-- **An atom `Σ c · x + k ≤ 0` in arithmetic**: `L ≤ R` over `Nat`, `L` the positive terms and `R`
the negated negative ones. The generator gives `ps` (the coefficients with the inputs' numbers), `L`,
`R`, and the three equations by `rfl`. -/
theorem atom_le_iff {Γ : Ctx} (c : Tm Γ .bit) (δ : PEnv Γ) (ps : List (Int × Nat)) (k : Int)
    (L R : Nat) (hc : dev c δ = if Rel.test .le (sumI ps + k) then .bit true else .bot)
    (hL : posN ps k = L) (hR : negN ps k = R) :
    dev c δ = .bit true ↔ L ≤ R := by
  rw [hc, ← hL, ← hR]
  have key : (sumI ps + k ≤ 0) ↔ posN ps k ≤ negN ps k := by
    rw [← posN_sub_negN]
    exact ⟨fun h => Int.ofNat_le.mp (Int.le_of_sub_nonpos h),
      fun h => Int.sub_nonpos_of_le (Int.ofNat_le.mpr h)⟩
  cases h : Rel.test .le (sumI ps + k) with
  | false =>
    refine ⟨fun h' => ?_, fun h' => absurd (key.mpr h') (of_decide_eq_false h)⟩
    change PD.bot = PD.bit true at h'
    cases h'
  | true => exact ⟨fun _ => key.mp (of_decide_eq_true h), fun _ => rfl⟩

/-- **An atom `Σ c · x + k = 0` in arithmetic**: `L = R` over `Nat`. -/
theorem atom_eq_iff {Γ : Ctx} (c : Tm Γ .bit) (δ : PEnv Γ) (ps : List (Int × Nat)) (k : Int)
    (L R : Nat) (hc : dev c δ = if Rel.test .eq (sumI ps + k) then .bit true else .bot)
    (hL : posN ps k = L) (hR : negN ps k = R) :
    dev c δ = .bit true ↔ L = R := by
  rw [hc, ← hL, ← hR]
  have key : (sumI ps + k = 0) ↔ posN ps k = negN ps k := by
    rw [← posN_sub_negN]
    exact ⟨fun h => Int.ofNat_inj.mp (Int.sub_eq_zero.mp h),
      fun h => Int.sub_eq_zero.mpr (Int.ofNat_inj.mpr h)⟩
  cases h : Rel.test .eq (sumI ps + k) with
  | false =>
    refine ⟨fun h' => ?_, fun h' => absurd (key.mpr h') (of_decide_eq_false h)⟩
    change PD.bot = PD.bit true at h'
    cases h'
  | true => exact ⟨fun _ => key.mp (of_decide_eq_true h), fun _ => rfl⟩

end Cleap.Bridge.GraphRead
