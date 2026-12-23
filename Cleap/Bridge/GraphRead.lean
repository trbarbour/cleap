import Cleap.Source.Checked
import Cleap.Source.Recursion
import Cleap.Category
import Cleap.Bridge.DetBind
library_module bridge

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
guards), a term derives exactly the approximations of one approximant, computed by `dev` over an
environment of approximants (`PD`: numbers as `Nat`, so that no numeral `Val.ofNat k` with a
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

/-- **An approximant** of a source type: `⊥`, a bit, a number as a `Nat`, or a pair of
approximants. Its encoding (`PD.enc`) is the approximate value it stands for. -/
inductive PD : Ty → Type where
  | bot {a : Ty} : PD a
  | bit (b : Bool) : PD .bit
  | num (n : Nat) : PD .nat
  | pair {a b : Ty} : PD a → PD b → PD (.pair a b)
  /-- The successor of an approximant that is not a number (`⊥`, or a successor of one): it stands
  for `succ ⊥`, `succ (succ ⊥)`, … (step U2, D3: `PD` extended rather than a totality premise). The
  successor of a number is a number (`PD.succD`). -/
  | suc : PD .nat → PD .nat

/-- The approximate value an approximant stands for. -/
def PD.enc : {a : Ty} → PD a → Val a
  | _, .bot => .bot
  | _, .bit false => .zero
  | _, .bit true => .one
  | _, .num n => Val.ofNat n
  | _, .pair x y => .pair x.enc y.enc
  | _, .suc x => .succ x.enc

/-- The first field of an approximant of a pair. -/
def PD.fst {a b : Ty} : PD (.pair a b) → PD a
  | .pair x _ => x
  | .bot => .bot

/-- The second field of an approximant of a pair. -/
def PD.snd {a b : Ty} : PD (.pair a b) → PD b
  | .pair _ y => y
  | .bot => .bot

/-- The number of an approximant of a number. -/
def PD.num? : {a : Ty} → PD a → Option Nat
  | _, .num n => some n
  | _, .suc x => x.num?.map (· + 1)
  | _, _ => none

/-- **The successor of an approximant** (step U2.2): a number's successor is a number; otherwise
the successor is kept as an observable constructor (`succ ⊥` is not `⊥`). -/
def PD.succD : PD .nat → PD .nat
  | .num n => .num (n + 1)
  | x => .suc x

theorem PD.enc_succD (x : PD .nat) : x.succD.enc = .succ x.enc := by
  cases x <;> rfl

/-- `a` successors of an approximant. -/
def PD.iterSucc : Nat → PD .nat → PD .nat
  | 0, z => z
  | a + 1, z => (PD.iterSucc a z).succD

/-- The number `a` plus an approximant: numbers add; otherwise `a` successors. -/
def PD.addNum (a : Nat) : PD .nat → PD .nat
  | .num b => .num (a + b)
  | .bot => PD.iterSucc a .bot
  | .suc x => PD.iterSucc a (.suc x)

/-- **The approximant of `R + z`** (step M4.3, X7: `Tm.add R z`, recursion on `R`): two numbers
add (written `a + b`, the recursion argument first, as the statement reads `y + lo`); otherwise the
recursion argument's successors are put on `z`'s approximant, and `⊥` gives `⊥`. Structural over
any index (over the fixed index `.nat` it would compile by well-founded recursion and not reduce). -/
def PD.addD : {a : Ty} → PD a → PD .nat → PD .nat
  | _, .num a, z => PD.addNum a z
  | _, .suc x, z => (PD.addD x z).succD
  | _, _, _ => .bot

theorem PD.iterSucc_num (b : Nat) : ∀ a, PD.iterSucc a (.num b) = .num (b + a)
  | 0 => rfl
  | a + 1 => by rw [PD.iterSucc, PD.iterSucc_num b a]; rfl

theorem PD.addD_num_enc (a : Nat) (z : PD .nat) : (PD.addD (.num a) z).enc = (PD.iterSucc a z).enc := by
  cases z with
  | num b => rw [PD.iterSucc_num, PD.addD, PD.addNum, Nat.add_comm]
  | bot => rw [PD.addD, PD.addNum]
  | suc x => rw [PD.addD, PD.addNum]

/-- Every leaf is defined: the encoding is total (`PD.total_of_full`). -/
def PD.full : {a : Ty} → PD a → Bool
  | _, .bot => false
  | _, .bit _ => true
  | _, .num _ => true
  | _, .pair x y => x.full && y.full
  | _, .suc x => x.full

theorem PD.total_of_full : {a : Ty} → (x : PD a) → x.full = true → Total x.enc
  | _, .bot, h => by simp [PD.full] at h
  | _, .bit false, _ => .zero
  | _, .bit true, _ => .one
  | _, .num n, _ => Total.ofNat n
  | _, .pair x y, h => by
    simp only [PD.full, Bool.and_eq_true] at h
    exact .pair (PD.total_of_full x h.1) (PD.total_of_full y h.2)
  | _, .suc x, h => .succ (PD.total_of_full x h)

theorem PD.num?_enc (x : PD .nat) : x.enc.num? = x.num? := by
  generalize ha : Ty.nat = a at x
  induction x with
  | num n => exact Checked.num_ofNat n
  | bot => subst ha; rfl
  | suc x ih =>
    show (Val.succ x.enc).num? = x.num?.map (· + 1)
    rw [← ih ha]; rfl
  | bit b => cases ha
  | pair x y => cases ha

/-- An environment of approximants. -/
inductive PEnv : Ctx → Type where
  | nil : PEnv []
  | cons {Γ : Ctx} {a : Ty} : PD a → PEnv Γ → PEnv (a :: Γ)

/-- The denotation of a variable. -/
def PEnv.get : {Γ : Ctx} → {a : Ty} → PEnv Γ → Var Γ a → PD a
  | _, _, .cons d _, .here => d
  | _, _, .cons _ δ, .there x => δ.get x

/-- The environment of approximate values an environment of approximants stands for. -/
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
  | _, _, .nzero => true
  | _, _, .succ e => Tm.det e
  -- Step M4.3 (X7): addition, `recNat R z (succ #0)`.
  | _, _, .recNat e z (.succ (.var .here)) => Tm.det e && Tm.det z
  -- Step G9 (T2): `failed` derives only `⊥`, the default approximant.
  | _, _, .failed => true
  | _, _, _ => false

/-- **The approximant** of a term of the fragment (`⊥` outside it). A `let` binds the approximant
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
  | _, _, .nzero, _ => .num 0
  | _, _, .succ e, δ => (dev e δ).succD
  | _, _, .recNat e z (.succ (.var .here)), δ => PD.addD (dev e δ) (dev z δ)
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

/-! ### Addition read on approximants (step M4.3, X7) -/

section AddRead

variable {Γ : Ctx} {ρ : Env Γ} {z : Tm Γ .nat}

/-- The successor step of `add`'s recursion, read on approximants. -/
theorem iter_succ_step {Y R : Val .nat}
    (ih : ∀ r, (∃ n, n ⊑ Y ∧ Iter ρ z (.succ (.var .here)) n r) ↔ r ⊑ R) (v : Val .nat) :
    (∃ n, n ⊑ .succ Y ∧ Iter ρ z (.succ (.var .here)) n v) ↔ v ⊑ .succ R := by
  rw [Le.succ_iff]
  constructor
  · rintro ⟨n, hn, hi⟩
    cases hi with
    | bot => exact .inl rfl
    | zero _ => rcases Le.succ_iff.mp hn with h | ⟨_, h, _⟩ <;> cases h
    | succ hu hf =>
      rename_i u r
      rcases Le.succ_iff.mp hn with h | ⟨n', h, hn'⟩
      · cases h
      · cases h
        rcases Derives.succ_iff.mp hf with rfl | ⟨v', rfl, hv'⟩
        · exact .inl rfl
        · have : v' ⊑ r := Derives.var_iff.mp hv'
          exact .inr ⟨v', rfl, Le.trans this ((ih r).mp ⟨_, hn', hu⟩)⟩
  · rintro (rfl | ⟨v', rfl, hv'⟩)
    · exact ⟨.bot, .bot, .bot⟩
    · obtain ⟨n', hn', hi⟩ := (ih v').mpr hv'
      exact ⟨.succ n', .succ hn',
        .succ hi (Derives.succ_iff.mpr (.inr ⟨v', rfl, Derives.var_iff.mpr (Le.refl _)⟩))⟩

/-- `a` successors on `z`'s approximant. -/
theorem iter_num {Z : PD .nat} (hz : ∀ w, Derives ρ z w ↔ w ⊑ Z.enc) :
    ∀ (a : Nat) (v : Val .nat),
      (∃ n, n ⊑ Val.ofNat a ∧ Iter ρ z (.succ (.var .here)) n v) ↔ v ⊑ (PD.iterSucc a Z).enc
  | 0, v => by
    show _ ↔ v ⊑ Z.enc
    constructor
    · rintro ⟨n, hn, hi⟩
      rcases Le.nzero_iff.mp hn with rfl | rfl
      · cases hi; exact .bot
      · cases hi with
        | bot => exact .bot
        | zero hz' => exact (hz v).mp hz'
    · intro h
      exact ⟨.nzero, Le.refl _, .zero ((hz v).mpr h)⟩
  | a + 1, v => by
    show _ ↔ v ⊑ (PD.iterSucc a Z).succD.enc
    rw [PD.enc_succD]
    exact iter_succ_step (iter_num hz a) v

/-- `iter_add_dev` over any index, so that it is proved by the recursor (structural: over the fixed
index `.nat` a recursive proof would compile by well-founded recursion, which the audit refuses). -/
theorem iter_add_dev_gen {Z : PD .nat} (hz : ∀ w, Derives ρ z w ↔ w ⊑ Z.enc) :
    ∀ {a : Ty} (X : PD a) (h : a = .nat) (v : Val .nat),
      (∃ n, n ⊑ (h ▸ X).enc ∧ Iter ρ z (.succ (.var .here)) n v) ↔ v ⊑ (PD.addD (h ▸ X) Z).enc := by
  intro a X
  induction X with
  | bot =>
    intro h v
    subst h
    show _ ↔ v ⊑ .bot
    rw [Le.bot_iff]
    constructor
    · rintro ⟨n, hn, hi⟩
      have hn : n = .bot := Le.bot_iff.mp hn
      subst hn
      cases hi; rfl
    · rintro rfl; exact ⟨.bot, .bot, .bot⟩
  | bit _ => intro h; cases h
  | pair _ _ _ _ => intro h; cases h
  | num a =>
    intro h v
    show (∃ n, n ⊑ (PD.num a).enc ∧ _) ↔ v ⊑ (PD.addD (PD.num a) Z).enc
    rw [PD.addD_num_enc]
    exact iter_num hz a v
  | suc x ih =>
    intro h v
    show (∃ n, n ⊑ (PD.suc x).enc ∧ _) ↔ v ⊑ (PD.addD (PD.suc x) Z).enc
    rw [PD.addD]
    show _ ↔ v ⊑ (PD.addD x Z).succD.enc
    rw [PD.enc_succD]
    exact iter_succ_step (ih rfl) v

/-- **`add`'s recursion read on approximants**: the values of `Tm.add R z` at a recursion argument
below `X` are those below `PD.addD X Z`. -/
theorem iter_add_dev {Z : PD .nat} (hz : ∀ w, Derives ρ z w ↔ w ⊑ Z.enc) (X : PD .nat)
    (v : Val .nat) :
    (∃ n, n ⊑ X.enc ∧ Iter ρ z (.succ (.var .here)) n v) ↔ v ⊑ (PD.addD X Z).enc :=
  iter_add_dev_gen hz X rfl v

end AddRead

/-- **A deterministic term derives exactly the approximations of its approximant.** -/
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
  | nzero =>
    intro δ v
    exact Derives.nzero_iff
  | failed =>
    intro δ v
    show _ ↔ v ⊑ .bot
    rw [Derives.failed_iff, Le.bot_iff]
  | succ e ih =>
    simp only [Tm.det] at ht
    intro δ v
    show _ ↔ v ⊑ (dev e δ).succD.enc
    rw [Derives.succ_iff, PD.enc_succD, Le.succ_iff]
    constructor
    · rintro (rfl | ⟨v', rfl, h⟩)
      · exact .inl rfl
      · exact .inr ⟨v', rfl, (ih ht δ v').mp h⟩
    · rintro (rfl | ⟨v', rfl, h⟩)
      · exact .inl rfl
      · exact .inr ⟨v', rfl, (ih ht δ v').mpr h⟩
  | recNat s z f ihs ihz _ =>
    -- Step M4.3 (X7): only addition, `recNat R z (succ #0)`, is in the fragment.
    rename_i c
    cases f with
    | succ g =>
      cases g with
      | var x =>
        cases x with
        | here =>
          simp only [Tm.det, Bool.and_eq_true] at ht
          intro δ v
          rw [Derives.recNat_iff]
          show _ ↔ v ⊑ (PD.addD (dev s δ) (dev z δ)).enc
          rw [← iter_add_dev (ihz ht.2 δ) (dev s δ) v]
          exact exists_congr fun n => and_congr_left fun _ => ihs ht.1 δ n
        | there _ => exact absurd ht (by simp [Tm.det])
      | _ => exact absurd ht (by simp [Tm.det])
    | _ => exact absurd ht (by simp [Tm.det])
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

/-! ## Step U2: a body read item by item; a private unknown; the one-point rule

doc/TASK-U2.md. U1 read `guards cs r` in one step (`readGuards`). U2's bodies interleave guards with
local bindings of values (`let t := succ x; atom!(t ≤ y) &> t`, step U2.2) and may start with one
private number unknown (`let y := free; …`, U2.3). The generator now proves the reading item by
item: `TRead t δ v` (a total `v` below `t`'s approximant) is unfolded by `read_guard` at a guard,
by `read_let` (definitional) at a binding, and by `read_leaf` at the result. -/

/-- **The reading of a deterministic term at an environment of approximants**: `v` is total and
below the term's approximant. -/
def TRead {Γ : Ctx} {a : Ty} (t : Tm Γ a) (δ : PEnv Γ) (v : Val a) : Prop :=
  Total v ∧ v ⊑ (dev t δ).enc

/-- The graph of a deterministic term is its reading (E1: `derives_iff_dev`). -/
theorem read_det {Γ : Ctx} {a : Ty} (t : Tm Γ a) (ht : Tm.det t = true) (δ : PEnv Γ) (v : Val a) :
    (Total v ∧ Derives δ.enc t v) ↔ TRead t δ v :=
  and_congr_right fun _ => derives_iff_dev t ht δ v

/-- A guard: its condition is `one`, then the guarded term's reading. -/
theorem read_guard {Γ : Ctx} {a : Ty} (c : Tm Γ .bit) (e : Tm Γ a) (δ : PEnv Γ) (v : Val a) :
    TRead (.guard c e) δ v ↔ (dev c δ = .bit true ∧ TRead e δ v) := by
  show (Total v ∧ v ⊑ (match dev c δ with | .bit true => dev e δ | _ => .bot : PD a).enc) ↔ _
  cases hc : dev c δ with
  | bit b =>
    cases b with
    | true => exact ⟨fun h => ⟨rfl, h⟩, fun ⟨_, h⟩ => h⟩
    | false => exact ⟨fun ⟨ht, h⟩ => absurd (Le.bot_iff.mp h) ht.ne_bot, fun ⟨h, _⟩ => by cases h⟩
  | _ => exact ⟨fun ⟨ht, h⟩ => absurd (Le.bot_iff.mp h) ht.ne_bot, fun ⟨h, _⟩ => by cases h⟩

/-- A local binding: the body's reading with the bound term's approximant (laziness: `⊥` too). -/
theorem read_let {Γ : Ctx} {a b : Ty} (e : Tm Γ a) (t : Tm (a :: Γ) b) (δ : PEnv Γ) (v : Val b) :
    TRead (.let_ e t) δ v ↔ TRead t (.cons (dev e δ) δ) v :=
  Iff.rfl

/-- The result: a full approximant is read as one value. -/
theorem read_leaf {Γ : Ctx} {a : Ty} (r : Tm Γ a) (δ : PEnv Γ) (hfull : (dev r δ).full = true)
    (v : Val a) : TRead r δ v ↔ v = (dev r δ).enc :=
  ⟨fun ⟨ht, h⟩ => ht.le_eq h, fun h => by subst h; exact ⟨PD.total_of_full _ hfull, Le.refl _⟩⟩

/-- Numbers are equal exactly when their numerals are. -/
theorem ofNat_eq_iff (m n : Nat) : Val.ofNat m = Val.ofNat n ↔ m = n := by
  constructor
  · intro h
    induction m generalizing n with
    | zero => cases n with | zero => rfl | succ n => cases h
    | succ m ih => cases n with
      | zero => cases h
      | succ n => exact congrArg (· + 1) (ih n (Val.succ.inj h))
  · intro h; subst h; rfl

/-! ### D5: a private unknown, from approximants to numbers (E2) -/

/-- Every source type has a total value. -/
theorem Ty.exists_total : (a : Ty) → ∃ w : Val a, Total w
  | .bit => ⟨.zero, .zero⟩
  | .nat => ⟨.nzero, .nzero⟩
  | .pair a b =>
    match Ty.exists_total a, Ty.exists_total b with
    | ⟨w₁, h₁⟩, ⟨w₂, h₂⟩ => ⟨.pair w₁ w₂, .pair h₁ h₂⟩

/-- Every approximate value has a total extension (`⊥` extended by any total value of its type). -/
theorem Val.exists_total_ext {a : Ty} (u : Val a) : ∃ w, Total w ∧ u ⊑ w := by
  induction u with
  | @bot a => obtain ⟨w, h⟩ := Ty.exists_total a; exact ⟨w, h, .bot⟩
  | zero => exact ⟨.zero, .zero, .zero⟩
  | one => exact ⟨.one, .one, .one⟩
  | pair _ _ ih₁ ih₂ =>
    obtain ⟨w₁, h₁, l₁⟩ := ih₁
    obtain ⟨w₂, h₂, l₂⟩ := ih₂
    exact ⟨.pair w₁ w₂, .pair h₁ h₂, .pair l₁ l₂⟩
  | nzero => exact ⟨.nzero, .nzero, .nzero⟩
  | succ _ ih =>
    obtain ⟨w, h, l⟩ := ih
    exact ⟨.succ w, .succ h, .succ l⟩

/-- **D5, forward**: a derivation of `t` with some approximant `u` bound is a derivation with a
total extension of `u` bound (monotonicity of `Derives` in the environment, R4). No premise on `v`
or on `t`: every approximant has a total extension. -/
theorem free_fwd {Γ : Ctx} {a b : Ty} {ρ : Env Γ} {t : Tm (a :: Γ) b} {v : Val b} {u : Val a}
    (h : Derives (.cons u ρ) t v) : ∃ w, Total w ∧ Derives (.cons w ρ) t v := by
  obtain ⟨w, hw, hl⟩ := Val.exists_total_ext u
  exact ⟨w, hw, h.env_mono (Env.Le.cons hl (fun _ _ => Le.refl _))⟩

/-- **D5, back**: `free` derives every value, a total one in particular. -/
theorem free_back {Γ : Ctx} {a b : Ty} {ρ : Env Γ} {t : Tm (a :: Γ) b} {v : Val b} {w : Val a}
    (h : Derives (.cons w ρ) t v) : Derives ρ (.let_ .free t) v :=
  Derives.let_ Derives.free h

/-- **D5 for a number** (E2): `let y := free; t` derives `v` exactly when `t` does with some
number bound to `y`. -/
theorem let_free_iff_nat {Γ : Ctx} {b : Ty} (ρ : Env Γ) (t : Tm (.nat :: Γ) b) (v : Val b) :
    Derives ρ (.let_ .free t) v ↔ ∃ n : Nat, Derives (.cons (Val.ofNat n) ρ) t v := by
  constructor
  · intro h
    obtain ⟨u, -, hu⟩ := Derives.let_iff.mp h
    obtain ⟨w, hw, hd⟩ := free_fwd hu
    obtain ⟨n, rfl⟩ := hw.exists_ofNat
    exact ⟨n, hd⟩
  · rintro ⟨n, h⟩
    exact free_back h

/-- **The reading of a body with one private number unknown** (U2.3): the graph of
`let y := free; t` holds exactly when, for some number `n`, `t`'s reading at `y := n` does. -/
theorem read_free {Γ : Ctx} {b : Ty} (t : Tm (.nat :: Γ) b) (ht : Tm.det t = true) (δ : PEnv Γ)
    (v : Val b) :
    (Total v ∧ Derives δ.enc (.let_ .free t) v) ↔ ∃ n : Nat, TRead t (.cons (.num n) δ) v := by
  rw [let_free_iff_nat]
  constructor
  · rintro ⟨hv, n, h⟩
    exact ⟨n, (read_det t ht (.cons (.num n) δ) v).mp ⟨hv, h⟩⟩
  · rintro ⟨n, h⟩
    have h' := (read_det t ht (.cons (.num n) δ) v).mpr h
    exact ⟨h'.1, n, h'.2⟩

/-! ### D6: the unknown eliminated when it is the result (the one-point rule) -/

/-- `p₁ ∧ (p₂ ∧ (… ∧ E))`: the conjunction the generator's chain produces. -/
def Conj : List Prop → Prop → Prop
  | [], E => E
  | p :: ps, E => p ∧ Conj ps E

/-- `p₁ ∧ (p₂ ∧ … pₙ)`, `True` for none: the readable statement after elimination. -/
def ConjE : List Prop → Prop
  | [] => True
  | [p] => p
  | p :: ps => p ∧ ConjE ps

theorem conj_iff_and (E : Prop) : (ps : List Prop) → Conj ps E ↔ (ConjE ps ∧ E)
  | [] => ⟨fun h => ⟨trivial, h⟩, fun h => h.2⟩
  | [p] => ⟨fun h => h, fun h => h⟩
  | p :: q :: ps => by
    show (p ∧ Conj (q :: ps) E) ↔ ((p ∧ ConjE (q :: ps)) ∧ E)
    rw [conj_iff_and E (q :: ps), and_assoc]

/-- **The one-point rule** (D6): when the private unknown is the result, the existential is
removed: `(∃ y, P₁ y ∧ … ∧ v = y) ↔ P₁ v ∧ …`. The generator instantiates `ps` with the guards'
arithmetic; no quantifier elimination beyond this. -/
theorem point_elim (ps : Nat → List Prop) (v : Nat) :
    (∃ y, Conj (ps y) (v = y)) ↔ ConjE (ps v) := by
  constructor
  · rintro ⟨y, h⟩
    obtain ⟨hp, rfl⟩ := (conj_iff_and _ _).mp h
    exact hp
  · intro h
    exact ⟨v, (conj_iff_and _ _).mpr ⟨h, rfl⟩⟩

/-- **A soundness claim read through a graph stated on numbers** (D7): if the graph `G` admits only
total values and agrees with `R` on numerals, a value in it is a numeral satisfying `R`. -/
theorem read_sound_nat {G : Val .nat → Prop} {R : Nat → Prop} (hT : ∀ w, G w → Total w)
    (hg : ∀ n, G (Val.ofNat n) ↔ R n) (w : Val .nat) (h : G w) : ∃ n, w = Val.ofNat n ∧ R n := by
  obtain ⟨n, rfl⟩ := (hT w h).exists_ofNat
  exact ⟨n, rfl, (hg n).mp h⟩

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
    simp only [h, h', ite_true, ite_false]
    rw [toNat_of_pos (Int.neg_pos_of_neg h)]; omega
  · subst h; simp
  · have h' : ¬ (k < 0) := Int.not_lt.mpr (Int.le_of_lt h)
    simp only [h, h', ite_true, ite_false]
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

/-! ## Step U3: two elimination laws, and a private pair

doc/TASK-U3.md. Each case is a proved law that the generator instantiates (L6); no simplifier of
source terms.

* **L1, the shift** (`shift_elim`): for a result `y + k`, `(∃ y, P y ∧ v = y + k) ↔ k ≤ v ∧ P (v - k)`.
  The lower bound is part of the law: without it, `v = k - 1`'s truncated `v - k = 0` would let
  `v` through (T1).
* **L2, substitution** (`subst_elim`, `subst_elim0`): a guard `y + A = B` (`A`, `B` free of `y`)
  fixes `y := B - A`, with the definedness premise `A ≤ B` kept (it says that `B - A` is a number);
  `y = B` substitutes `B` with no premise. An atom is put in that solved form by `atom_eq_solve`
  (coefficient `1`) or `atom_eq_solve_neg` (coefficient `-1`); any other coefficient, or `y` on both
  sides, is L3's case, not solved.
* **L5, a private pair of numbers** (`let_free_iff_pair`, `read_free_pair`): total extension is
  componentwise (`Val.exists_total_ext`), and the converse binds a permitted free value; the pair
  contributes two numbers, bound once in the environment, so every projection of it reads the same
  witness. `PD` is unchanged: it already had pairs. -/

/-- `ConjE` of a cons, as a conjunction. -/
theorem conjE_cons (p : Prop) (ps : List Prop) : ConjE (p :: ps) ↔ (p ∧ ConjE ps) := by
  cases ps with
  | nil => exact ⟨fun h => ⟨h, trivial⟩, fun h => h.1⟩
  | cons q qs => exact Iff.rfl

/-- **L1, the shift law** (D1): a result `y + k` is eliminated with its lower bound `k ≤ v`. -/
theorem shift_elim (ps : Nat → List Prop) (k v : Nat) :
    (∃ y, Conj (ps y) (v = y + k)) ↔ ConjE ((k ≤ v) :: ps (v - k)) := by
  rw [conjE_cons]
  constructor
  · rintro ⟨y, h⟩
    obtain ⟨hp, rfl⟩ := (conj_iff_and _ _).mp h
    rw [Nat.add_sub_cancel]
    exact ⟨Nat.le_add_left k y, hp⟩
  · rintro ⟨hk, hp⟩
    exact ⟨v - k, (conj_iff_and _ _).mpr ⟨hp, (Nat.sub_add_cancel hk).symm⟩⟩

/-- A conjunct at the end of a chain moved to the front. -/
theorem conj_and (A E : Prop) : (ps : List Prop) → Conj ps (A ∧ E) ↔ (A ∧ Conj ps E)
  | [] => Iff.rfl
  | p :: ps => by
    show (p ∧ Conj ps (A ∧ E)) ↔ (A ∧ p ∧ Conj ps E)
    rw [conj_and A E ps]
    exact ⟨fun ⟨hp, ha, he⟩ => ⟨ha, hp, he⟩, fun ⟨ha, hp, he⟩ => ⟨hp, ha, he⟩⟩

/-- **L2, substitution** (D2): a guard `y + A = B`, with `A`, `B` free of `y`, fixes
`y := B - A`; the definedness premise `A ≤ B` is kept, and so are the other guards. -/
theorem subst_elim (pre : Nat → List Prop) (R : Nat → Prop) (A B : Nat) :
    (∃ y, Conj (pre y) (y + A = B ∧ R y)) ↔ (A ≤ B ∧ Conj (pre (B - A)) (R (B - A))) := by
  constructor
  · rintro ⟨y, h⟩
    obtain ⟨rfl, hr⟩ := (conj_and _ _ _).mp h
    rw [Nat.add_sub_cancel]
    exact ⟨Nat.le_add_left A y, hr⟩
  · rintro ⟨hAB, h⟩
    exact ⟨B - A, (conj_and _ _ _).mpr ⟨Nat.sub_add_cancel hAB, h⟩⟩

/-- **L2 for `y = B`**: substitution with no premise (`B` is a number). -/
theorem subst_elim0 (pre : Nat → List Prop) (R : Nat → Prop) (B : Nat) :
    (∃ y, Conj (pre y) (y = B ∧ R y)) ↔ Conj (pre B) (R B) := by
  constructor
  · rintro ⟨y, h⟩
    obtain ⟨rfl, hr⟩ := (conj_and _ _ _).mp h
    exact hr
  · intro h
    exact ⟨B, (conj_and _ _ _).mpr ⟨rfl, h⟩⟩

/-- An atom's sum with one term taken out. -/
theorem sumI_split (c : Int) (y : Nat) (post : List (Int × Nat)) :
    (pre : List (Int × Nat)) → sumI (pre ++ (c, y) :: post) = c * y + sumI (pre ++ post)
  | [] => rfl
  | (c', n) :: pre => by
    show c' * n + sumI (pre ++ (c, y) :: post) = c * y + (c' * n + sumI (pre ++ post))
    rw [sumI_split c y post pre, Int.add_left_comm]

/-- **An equation atom solved for `y`** (coefficient `1`): `y + A = B`, `A` the other positive
terms and constant, `B` the negated negative ones. -/
theorem atom_eq_solve {Γ : Ctx} (c : Tm Γ .bit) (δ : PEnv Γ) (pre post : List (Int × Nat))
    (y : Nat) (k : Int) (A B : Nat)
    (hc : dev c δ = if Rel.test .eq (sumI (pre ++ (1, y) :: post) + k) then .bit true else .bot)
    (hA : posN (pre ++ post) k = A) (hB : negN (pre ++ post) k = B) :
    dev c δ = .bit true ↔ y + A = B := by
  have key : (sumI (pre ++ (1, y) :: post) + k = 0) ↔ y + A = B := by
    have h := posN_sub_negN (pre ++ post) k
    rw [hA, hB] at h
    rw [sumI_split, Int.one_mul, Int.add_assoc, ← h, ← Int.add_sub_assoc, Int.sub_eq_zero,
      ← Int.natCast_add, Int.ofNat_inj]
  rw [hc]
  cases h : Rel.test .eq (sumI (pre ++ (1, y) :: post) + k) with
  | false =>
    refine ⟨fun h' => ?_, fun h' => absurd (key.mpr h') (of_decide_eq_false h)⟩
    change PD.bot = PD.bit true at h'
    cases h'
  | true => exact ⟨fun _ => key.mp (of_decide_eq_true h), fun _ => rfl⟩

/-- **An equation atom solved for `y`** (coefficient `-1`): `y + B = A`. -/
theorem atom_eq_solve_neg {Γ : Ctx} (c : Tm Γ .bit) (δ : PEnv Γ) (pre post : List (Int × Nat))
    (y : Nat) (k : Int) (A B : Nat)
    (hc : dev c δ = if Rel.test .eq (sumI (pre ++ (-1, y) :: post) + k) then .bit true else .bot)
    (hA : posN (pre ++ post) k = A) (hB : negN (pre ++ post) k = B) :
    dev c δ = .bit true ↔ y + B = A := by
  have key : (sumI (pre ++ (-1, y) :: post) + k = 0) ↔ y + B = A := by
    have h := posN_sub_negN (pre ++ post) k
    rw [hA, hB] at h
    rw [sumI_split, Int.neg_one_mul, Int.add_assoc, ← h, Int.add_comm, ← Int.sub_eq_add_neg,
      Int.sub_sub, Int.sub_eq_zero, ← Int.natCast_add, Int.ofNat_inj, eq_comm, Nat.add_comm B y]
  rw [hc]
  cases h : Rel.test .eq (sumI (pre ++ (-1, y) :: post) + k) with
  | false =>
    refine ⟨fun h' => ?_, fun h' => absurd (key.mpr h') (of_decide_eq_false h)⟩
    change PD.bot = PD.bit true at h'
    cases h'
  | true => exact ⟨fun _ => key.mp (of_decide_eq_true h), fun _ => rfl⟩

/-- **L5 for a pair of numbers** (D3): `let p := free; t` derives `v` exactly when `t` does with
some pair of numbers bound to `p`. Forward: a total extension of the bound approximant
(`free_fwd`), componentwise numerals. Back: `free` permits the pair. -/
theorem let_free_iff_pair {Γ : Ctx} {b : Ty} (ρ : Env Γ) (t : Tm (.pair .nat .nat :: Γ) b)
    (v : Val b) : Derives ρ (.let_ .free t) v ↔
      ∃ n m : Nat, Derives (.cons (.pair (Val.ofNat n) (Val.ofNat m)) ρ) t v := by
  constructor
  · intro h
    obtain ⟨u, -, hu⟩ := Derives.let_iff.mp h
    obtain ⟨w, hw, hd⟩ := free_fwd hu
    cases hw with
    | pair h₁ h₂ =>
      obtain ⟨n, rfl⟩ := h₁.exists_ofNat
      obtain ⟨m, rfl⟩ := h₂.exists_ofNat
      exact ⟨n, m, hd⟩
  · rintro ⟨n, m, h⟩
    exact free_back h

/-- **The reading of a body with one private pair of numbers** (U3.3): two numbers, bound once
as one pair, so every projection of `p` reads the same witness. -/
theorem read_free_pair {Γ : Ctx} {b : Ty} (t : Tm (.pair .nat .nat :: Γ) b) (ht : Tm.det t = true)
    (δ : PEnv Γ) (v : Val b) :
    (Total v ∧ Derives δ.enc (.let_ .free t) v) ↔
      ∃ n m : Nat, TRead t (.cons (.pair (.num n) (.num m)) δ) v := by
  rw [let_free_iff_pair]
  constructor
  · rintro ⟨hv, n, m, h⟩
    exact ⟨n, m, (read_det t ht (.cons (.pair (.num n) (.num m)) δ) v).mp ⟨hv, h⟩⟩
  · rintro ⟨n, m, h⟩
    have h' := (read_det t ht (.cons (.pair (.num n) (.num m)) δ) v).mpr h
    exact ⟨h'.1, n, m, h'.2⟩

/-! ### G9.1: several private binders, nested in binding order (step G9, D1)

Step U3 reads one leading private binder (`read_free`, `read_free_pair`). With several, each is
peeled in turn at the **source** level (`SRead`: the graph of a term that need not be deterministic),
and the deterministic body is read once at the end (`read_det`). The readable theorem is the nested
existential in binding order; a private pair contributes one binder with two numbers, shared by
every projection of it. -/

/-- **The graph of a source term at an environment of approximants**: `v` is total and derived. Not
restricted to deterministic terms; `read_det` relates it to `TRead` on them. -/
def SRead {Γ : Ctx} {a : Ty} (t : Tm Γ a) (δ : PEnv Γ) (v : Val a) : Prop :=
  Total v ∧ Derives δ.enc t v

/-- **G9.1, a private number peeled** (D1): the graph of `let y := free; t` is, for some number `n`,
the graph of `t` at `y := n`. -/
theorem sread_free_nat {Γ : Ctx} {b : Ty} (t : Tm (.nat :: Γ) b) (δ : PEnv Γ) (v : Val b) :
    SRead (.let_ .free t) δ v ↔ ∃ n : Nat, SRead t (.cons (.num n) δ) v := by
  show (Total v ∧ Derives δ.enc (.let_ .free t) v) ↔ _
  rw [let_free_iff_nat]
  exact ⟨fun ⟨hv, n, h⟩ => ⟨n, hv, h⟩, fun ⟨n, hv, h⟩ => ⟨hv, n, h⟩⟩

/-- **G9.1, a private pair of numbers peeled** (D1): one binder, two numbers, bound once as one
pair, so every projection of it reads the same two numbers. -/
theorem sread_free_pair {Γ : Ctx} {b : Ty} (t : Tm (.pair .nat .nat :: Γ) b) (δ : PEnv Γ)
    (v : Val b) :
    SRead (.let_ .free t) δ v ↔ ∃ n m : Nat, SRead t (.cons (.pair (.num n) (.num m)) δ) v := by
  show (Total v ∧ Derives δ.enc (.let_ .free t) v) ↔ _
  rw [let_free_iff_pair]
  exact ⟨fun ⟨hv, n, m, h⟩ => ⟨n, m, hv, h⟩, fun ⟨n, m, hv, h⟩ => ⟨hv, n, m, h⟩⟩

/-- The deterministic body, read once the private binders are peeled (`read_det`). -/
theorem sread_det {Γ : Ctx} {a : Ty} (t : Tm Γ a) (ht : Tm.det t = true) (δ : PEnv Γ) (v : Val a) :
    SRead t δ v ↔ TRead t δ v :=
  read_det t ht δ v

/-! ### G10.2: a shared binary choice peeled (step G10, Y3)

`let z := ea ? eb; t` with two deterministic alternatives whose values at the environment are the
numbers `A` and `B`: its graph is, for some number `z` that is `A` or `B`, the graph of `t` at that
**one** `z`. Every read of `z` in `t` reads the same number, so `(z, z)` never gives a mixed pair. -/

/-- **What a term's alternatives are, as numbers** (step G11.4, Y6): `P` holds of exactly the numbers
the term `e` can be at `ρ`, and everything else `e` derives is `⊥` or below one of them. -/
structure AltsRead {Γ : Ctx} (ρ : Env Γ) (e : Tm Γ .nat) (P : Nat → Prop) : Prop where
  mem : ∀ z, P z → Derives ρ e (Val.ofNat z)
  le : ∀ u, Derives ρ e u → u = .bot ∨ ∃ z, P z ∧ u ⊑ Val.ofNat z

/-- A deterministic alternative whose value is the number `A`. -/
theorem AltsRead.num {Γ : Ctx} {ρ : Env Γ} {e : Tm Γ .nat} {f : Env Γ → Val .nat}
    (h : Cleap.Bridge.DetBind.DetT e f) {A : Nat} (hA : f ρ = Val.ofNat A) :
    AltsRead ρ e (fun z => z = A) where
  mem := fun _ hz => (h.derives _ _).mpr (hz ▸ hA ▸ Le.refl _)
  le := fun _ d => .inr ⟨A, rfl, hA ▸ (h.derives _ _).mp d⟩

/-- An alternative that fails: no number. -/
theorem AltsRead.failed {Γ : Ctx} {ρ : Env Γ} : AltsRead ρ (.failed : Tm Γ .nat) (fun _ => False) where
  mem := fun _ h => h.elim
  le := fun _ d => .inl (Derives.failed_iff.mp d)

/-- A choice: the numbers of either side, in the shape of the tree. -/
theorem AltsRead.choice {Γ : Ctx} {ρ : Env Γ} {ea eb : Tm Γ .nat} {P Q : Nat → Prop}
    (ha : AltsRead ρ ea P) (hb : AltsRead ρ eb Q) :
    AltsRead ρ (.choice ea eb) (fun z => P z ∨ Q z) where
  mem := fun z h => h.elim (fun h => .choiceL (ha.mem z h)) (fun h => .choiceR (hb.mem z h))
  le := fun u d => (Derives.choice_iff.mp d).elim
    (fun d => (ha.le u d).imp_right fun ⟨z, h, l⟩ => ⟨z, .inl h, l⟩)
    (fun d => (hb.le u d).imp_right fun ⟨z, h, l⟩ => ⟨z, .inr h, l⟩)

/-- A choice whose left side has no number: the right side's numbers. -/
theorem AltsRead.choiceFailL {Γ : Ctx} {ρ : Env Γ} {ea eb : Tm Γ .nat} {Q : Nat → Prop}
    (ha : AltsRead ρ ea (fun _ => False)) (hb : AltsRead ρ eb Q) : AltsRead ρ (.choice ea eb) Q where
  mem := fun z h => .choiceR (hb.mem z h)
  le := fun u d => (Derives.choice_iff.mp d).elim
    (fun d => .inl ((ha.le u d).elim id fun ⟨_, h, _⟩ => h.elim)) (hb.le u)

/-- A choice whose right side has no number: the left side's numbers. -/
theorem AltsRead.choiceFailR {Γ : Ctx} {ρ : Env Γ} {ea eb : Tm Γ .nat} {P : Nat → Prop}
    (ha : AltsRead ρ ea P) (hb : AltsRead ρ eb (fun _ => False)) : AltsRead ρ (.choice ea eb) P where
  mem := fun z h => .choiceL (ha.mem z h)
  le := fun u d => (Derives.choice_iff.mp d).elim (ha.le u)
    (fun d => .inl ((hb.le u d).elim id fun ⟨_, h, _⟩ => h.elim))

/-- **G11.4, a shared choice peeled** (Y3, Y6): the graph of `let z := e; t` is, for some number `z`
among the alternatives, the graph of `t` at that one `z`. Some alternative must be a number: with
none, a body that doesn't read `z` still has results, and `∃ z` over no numbers has none. -/
theorem sread_choice_alts {Γ : Ctx} {b : Ty} {e : Tm Γ .nat} (δ : PEnv Γ) {P : Nat → Prop}
    (h : AltsRead δ.enc e P) (hne : ∃ z, P z) (t : Tm (.nat :: Γ) b) (v : Val b) :
    SRead (.let_ e t) δ v ↔ ∃ z : Nat, P z ∧ SRead t (.cons (.num z) δ) v := by
  show (Total v ∧ Derives δ.enc (.let_ e t) v) ↔
    ∃ z : Nat, P z ∧ Total v ∧ Derives (.cons (Val.ofNat z) δ.enc) t v
  rw [Derives.let_iff]
  constructor
  · rintro ⟨hv, u, du, hu⟩
    rcases h.le u du with rfl | ⟨z, hz, hl⟩
    · obtain ⟨z, hz⟩ := hne
      exact ⟨z, hz, hv, hu.env_mono (Env.Le.cons .bot (fun _ _ => Le.refl _))⟩
    · exact ⟨z, hz, hv, hu.env_mono (Env.Le.cons hl (fun _ _ => Le.refl _))⟩
  · rintro ⟨z, hz, hv, hd⟩
    exact ⟨hv, _, h.mem z hz, hd⟩

/-- **G10.2, a shared choice of two numbers peeled** (Y3): the case of one binary choice. -/
theorem sread_choice_nat {Γ : Ctx} {b : Ty} {ea eb : Tm Γ .nat} {fa fb : Env Γ → Val .nat}
    (ha : Cleap.Bridge.DetBind.DetT ea fa) (hb : Cleap.Bridge.DetBind.DetT eb fb)
    (t : Tm (.nat :: Γ) b) (δ : PEnv Γ) (v : Val b) (A B : Nat) (hA : fa δ.enc = Val.ofNat A)
    (hB : fb δ.enc = Val.ofNat B) :
    SRead (.let_ (.choice ea eb) t) δ v ↔ ∃ z : Nat, (z = A ∨ z = B) ∧ SRead t (.cons (.num z) δ) v :=
  sread_choice_alts δ ((AltsRead.num ha hA).choice (.num hb hB)) ⟨A, .inl rfl⟩ t v

/-- **G10.2, a choice-bounded existential is a disjunction**: `z` is among the alternatives of the left
side or of the right (each side again bounded: step G11.4). -/
theorem exists_choice_iff (P Q R : Nat → Prop) :
    (∃ z : Nat, (P z ∨ Q z) ∧ R z) ↔ (∃ z, P z ∧ R z) ∨ (∃ z, Q z ∧ R z) :=
  ⟨fun ⟨z, hz, h⟩ => hz.elim (fun hz => .inl ⟨z, hz, h⟩) (fun hz => .inr ⟨z, hz, h⟩),
    fun h => h.elim (fun ⟨z, hz, h⟩ => ⟨z, .inl hz, h⟩) (fun ⟨z, hz, h⟩ => ⟨z, .inr hz, h⟩)⟩

/-- One alternative: `z` is that number. -/
theorem exists_alt_iff (A : Nat) (R : Nat → Prop) : (∃ z : Nat, z = A ∧ R z) ↔ R A :=
  ⟨fun ⟨_, hz, h⟩ => hz ▸ h, fun h => ⟨A, rfl, h⟩⟩

end Cleap.Bridge.GraphRead
