import Cleap.Bridge.NegTable
import Cleap.Bridge.PairSound
import Cleap.Bridge.M5Fibre

/-!
# Cleap.Bridge.WitnessLaw: a witness generated from a selection law (step R4.4)

doc/TASK-R4.md S8, S9, A3; Fable's ruling 1 on R4 (§2). A witness function is generated only from a
constructive selection law read from the opened body: one private number binder at the top
(`let y := free`), its leading atoms translated to bounds on `y` by step A1's `srcLin`, then a result
in the grammar `R ::= variable | zero | succ R`. The candidate is the lower endpoint of the meet of
the bounds (`(Lin.meetAll bs).lo`), and it is checked: the atoms hold there (`bounds_holds`,
`Lin.isEmpty_complete`) and the result evaluates to a total value derived at the input.

* `law`: the outcome, `found w` (checked), `empty` (the meet is empty: `jointEmpty_sound`) or
  `noLaw`.
* `applies`: where the law applies, a syntactic check; `law_decides`: there, at a total environment,
  the outcome is never `noLaw`.
* `lawTwo` (step M5.4, X6): two private numbers, no guard relating them: each at its own lower
  endpoint, and the result a recognised sum (`SumFibre.sumView?`).
* `witness?`, `witness?_sound`, `witness?_complete` (A3): sound, and where the law applies at a
  total environment it returns nothing iff no result exists.
* `source`: the law as a `WitnessSource`, what the generated `q.replyAny` passes.
-/

namespace Cleap.Bridge.WitnessLaw

open Cleap.Source (Ctx Ty Tm Var Val Env Total Derives Le)
open Cleap.Bridge.AbsRules (Atom leadAtoms leadAtoms_holds bounds bounds_holds srcLin split Excl AbsRuleA
  jointEmpty jointEmpty_sound)
open Cleap.Bridge.NEG3Complement (Lin)
open Cleap.Bridge.NegTable (EnvTotal isTotal isTotal_iff SelectionLaw)
open Cleap.Bridge.SumFibre (Two two sumView? sumView?_derives afterLead derives_of_lead)

/-- Whether a variable is public under the one private binder (the base of an offset must be). -/
def isThere {Γ : Ctx} {b : Ty} : (c : Ty) → Var (b :: Γ) c → Bool
  | _, .here => false
  | _, .there _ => true

/-- A result in the grammar `R ::= variable | zero | succ R | R + x`, evaluated; `R + x` (step M4.3,
X7: `Tm.add R (var x)`) only for a variable `isPub` accepts and only at numerals (`none` otherwise,
never a guess). -/
def resVal {Δ : Ctx} (isPub : (c : Ty) → Var Δ c → Bool) (σ : Env Δ) : {c : Ty} → Tm Δ c → Option (Val c)
  | _, .var x => some (σ.get x)
  | _, .nzero => some .nzero
  | _, .succ e => (resVal isPub σ e).map .succ
  | _, .recNat e₁ (.var x) (.succ (.var .here)) =>
    if isPub _ x then
      match (resVal isPub σ e₁).bind Val.num?, (σ.get x).num? with
      | some a, some b => some (Val.ofNat (b + a))
      | _, _ => none
    else none
  | _, _ => none

theorem resVal_derives {Δ : Ctx} {isPub : (c : Ty) → Var Δ c → Bool} {σ : Env Δ} {c : Ty} (t : Tm Δ c) :
    ∀ {w : Val c}, resVal isPub σ t = some w → Derives σ t w := by
  induction t with
  | var x => intro w h; cases h; exact Derives.var_iff.mpr (Le.refl _)
  | nzero => intro w h; cases h; exact Derives.nzero_iff.mpr (Le.refl _)
  | succ e ih =>
    intro w h
    cases he : resVal isPub σ e with
    | none => simp [resVal, he] at h
    | some w' =>
      simp only [resVal, he, Option.map_some, Option.some.injEq] at h
      subst h
      exact Derives.succ_iff.mpr (.inr ⟨w', rfl, ih he⟩)
  | recNat s z f ihs _ _ =>
    cases f with
    | succ g =>
      cases g with
      | var y =>
        cases y with
        | here =>
          cases z with
          | var x =>
            intro w h
            simp only [resVal] at h
            split at h
            · split at h
              · rename_i a b hs hx
                cases h
                cases hr : resVal isPub σ s with
                | none => rw [hr] at hs; cases hs
                | some u =>
                  rw [hr] at hs
                  have hu := PairSound.eq_ofNat_of_num? hs
                  subst hu
                  have hb := PairSound.eq_ofNat_of_num? hx
                  exact Cleap.Source.Recursion.add_derives (ihs hr)
                    (Derives.var_iff.mpr (hb ▸ Le.refl _))
              · cases h
            · cases h
          | _ => intro w h; simp [resVal] at h
        | there _ => intro w h; simp [resVal] at h
      | _ => intro w h; simp [resVal] at h
    | _ => intro w h; simp [resVal] at h
  | _ => intro w h; simp [resVal] at h

/-- **What the selection law gives** at the environment `ρ` (S8): a witness found by the lower
endpoint and checked, with the law that found it (step M6.4, X5); the empty interval, with its exclusion; or no law for this body. -/
inductive Outcome {Γ : Ctx} {a : Ty} (ρ : Env Γ) (e : Tm Γ a) : Type where
  | found (made : SelectionLaw) (w : Val a) (total : Total w) (mem : Derives ρ e w)
  | empty (h : Excl ρ e)
  | noLaw

/-- The empty meet of translated leading atoms excludes every value of the body. -/
theorem empty_excl {Γ : Ctx} {a : Ty} {ρ : Env Γ} {body : Tm (.nat :: Γ) a} {bs : List Lin}
    (hb : bounds ρ (leadAtoms body) = some bs) (he : (Lin.meetAll bs).isEmpty = true) :
    Excl ρ (.let_ .free body) := by
  have hj : jointEmpty ρ body = true := by
    unfold jointEmpty
    split
    · rename_i hl; rw [hl] at hb; cases hb; cases he
    · rename_i c cs hl; rw [hl] at hb; rw [hb]; exact he
  exact (AbsRuleA.letFree (c := .guardJoint) fun u => jointEmpty_sound hj u).excl

/-- At the meet's least element the leading atoms hold. -/
theorem lead_of_meet {Γ : Ctx} {a : Ty} {ρ : Env Γ} {body : Tm (.nat :: Γ) a} {bs : List Lin}
    (hb : bounds ρ (leadAtoms body) = some bs) (he : (Lin.meetAll bs).isEmpty = false) :
    ∀ c ∈ leadAtoms body, c.Holds (.cons (Val.ofNat (Lin.meetAll bs).lo) ρ) :=
  (bounds_holds (PairSound.num?_ofNat _) hb).mpr
    ((Lin.meetAll_holds bs _).mp (Lin.isEmpty_complete he))

/-- **The selection law** (S8; Fable's ruling 1 on R4 §2): for `let y := free; atoms; R` with one
private number binder, the leading atoms translated to bounds on `y` (`srcLin`), and `R` in the
grammar: the lower endpoint of the meet, checked; the empty meet; or no law. -/
def lawOne {Γ : Ctx} {a : Ty} (ρ : Env Γ) : (e : Tm Γ a) → Outcome ρ e
  | .let_ (a := .nat) .free body =>
    match hb : bounds ρ (leadAtoms body) with
    | none => .noLaw
    | some bs =>
      if he : (Lin.meetAll bs).isEmpty = true then .empty (empty_excl hb he)
      else
        match hr : resVal isThere (.cons (Val.ofNat (Lin.meetAll bs).lo) ρ) (afterLead body) with
        | none => .noLaw
        | some w =>
          if ht : isTotal w = true then
            .found .oneUnknown w ((isTotal_iff w).mp ht)
              (.let_ .free (derives_of_lead (lead_of_meet hb (Bool.eq_false_iff.mpr he))
                (resVal_derives _ hr)))
          else .noLaw
  | _ => .noLaw

/-! ## Where the law applies: a syntactic check (A3) -/

/-- The coefficient of `y` in an atom's terms. -/
def ycoeff {Γ : Ctx} : List (Int × Var (.nat :: Γ) .nat) → Int
  | [] => 0
  | (c, .here) :: ts => c + ycoeff ts
  | (_, .there _) :: ts => ycoeff ts

/-- Whether an atom's terms read `y`. -/
def yreads {Γ : Ctx} : List (Int × Var (.nat :: Γ) .nat) → Bool
  | [] => false
  | (_, .here) :: _ => true
  | (_, .there _) :: ts => yreads ts

theorem split_coeff {Γ : Ctx} (ρ : Env Γ) :
    ∀ ts : List (Int × Var (.nat :: Γ) .nat), (split ρ ts).coeff = ycoeff ts
  | [] => rfl
  | (c, .here) :: ts => by simp only [split, ycoeff, split_coeff ρ ts]
  | (_, .there _) :: ts => by simp only [split, ycoeff, split_coeff ρ ts]

theorem split_yreads {Γ : Ctx} (ρ : Env Γ) :
    ∀ ts : List (Int × Var (.nat :: Γ) .nat), (split ρ ts).reads = yreads ts
  | [] => rfl
  | (_, .here) :: _ => rfl
  | (_, .there _) :: ts => by simp only [split, yreads, split_yreads ρ ts]

/-- An atom the translation accepts at every environment: it reads `y`, with a nonzero
coefficient. -/
def atomOk {Γ : Ctx} (c : Atom (.nat :: Γ)) : Bool := yreads c.ts && ycoeff c.ts != 0

theorem boundRelS_ok (r : Cleap.Source.Rel) {c : Int} (k : Int) (hc : c ≠ 0) :
    ∃ b, Cleap.Bridge.AbsRules.boundRelS r c k = .ok b := by
  cases r <;> rcases c with (_ | n) | m <;> rcases k with (_ | j) | j <;>
    first | exact absurd rfl hc | exact ⟨_, rfl⟩

theorem srcLin_ok {Γ : Ctx} (ρ : Env Γ) {c : Atom (.nat :: Γ)} (h : atomOk c = true) :
    ∃ b, srcLin ρ c = .ok b := by
  simp only [atomOk, Bool.and_eq_true, bne_iff_ne, ne_eq] at h
  unfold srcLin
  cases hr : (split ρ c.ts).rest with
  | none => exact ⟨_, rfl⟩
  | some s =>
    simp only [split_yreads, h.1, ite_true, split_coeff]
    exact boundRelS_ok _ _ h.2

theorem bounds_ok {Γ : Ctx} (ρ : Env Γ) :
    ∀ {cs : List (Atom (.nat :: Γ))}, cs.all atomOk = true → ∃ bs, bounds ρ cs = some bs
  | [], _ => ⟨[], rfl⟩
  | c :: cs, h => by
    simp only [List.all_cons, Bool.and_eq_true] at h
    obtain ⟨b, hb⟩ := srcLin_ok ρ h.1
    obtain ⟨bs, hbs⟩ := bounds_ok ρ h.2
    exact ⟨b :: bs, by simp only [bounds, hb, hbs]⟩

/-- A result in the grammar, syntactically (an offset's base a variable `isPub` accepts). -/
def pureRes {Δ : Ctx} (isPub : (c : Ty) → Var Δ c → Bool) {c : Ty} : Tm Δ c → Bool
  | .var _ => true
  | .nzero => true
  | .succ e => pureRes isPub e
  | .recNat e₁ (.var x) (.succ (.var .here)) => isPub _ x && pureRes isPub e₁
  | _ => false

theorem envTotal_get {Δ : Ctx} : ∀ {σ : Env Δ} {c : Ty} (x : Var Δ c), EnvTotal σ → Total (σ.get x)
  | .cons _ _, _, .here, h => h.1
  | .cons _ _, _, .there x, h => envTotal_get x h.2

theorem resVal_total {Δ : Ctx} {isPub : (c : Ty) → Var Δ c → Bool} {σ : Env Δ} (hσ : EnvTotal σ)
    {c : Ty} (t : Tm Δ c) : pureRes isPub t = true → ∃ w, resVal isPub σ t = some w ∧ Total w := by
  induction t with
  | var x => intro _; exact ⟨_, rfl, envTotal_get x hσ⟩
  | nzero => intro _; exact ⟨_, rfl, .nzero⟩
  | succ e ih =>
    intro h
    obtain ⟨w, hw, ht⟩ := ih hσ h
    exact ⟨.succ w, by simp only [resVal, hw, Option.map_some], .succ ht⟩
  | recNat s z f ihs _ _ =>
    cases f with
    | succ g =>
      cases g with
      | var y =>
        cases y with
        | here =>
          cases z with
          | var x =>
            intro h
            simp only [pureRes, Bool.and_eq_true] at h
            obtain ⟨w, hw, ht⟩ := ihs hσ h.2
            obtain ⟨a, rfl⟩ := ht.exists_ofNat
            obtain ⟨b, hb⟩ := (envTotal_get x hσ).exists_ofNat
            refine ⟨Val.ofNat (b + a), ?_, Total.ofNat _⟩
            simp only [resVal, h.1, ite_true, hw, Option.bind_some, PairSound.num?_ofNat, hb]
          | _ => intro h; simp [pureRes] at h
        | there _ => intro h; simp [pureRes] at h
      | _ => intro h; simp [pureRes] at h
    | _ => intro h; simp [pureRes] at h
  | _ => intro h; simp [pureRes] at h

/-- **Where the law for one unknown applies** (syntactic): `let y := free` over a number, leading atoms the
translation accepts, then a result in the grammar. -/
def appliesOne {Γ : Ctx} {a : Ty} : Tm Γ a → Bool
  | .let_ (a := .nat) .free body => (leadAtoms body).all atomOk && pureRes isThere (afterLead body)
  | _ => false

/-- Whether an outcome is `noLaw`. -/
def Outcome.isNoLaw {Γ : Ctx} {a : Ty} {ρ : Env Γ} {e : Tm Γ a} : Outcome ρ e → Bool
  | .noLaw => true
  | _ => false

/-- **Where the law for one unknown applies, at a total environment, it decides**. -/
theorem lawOne_decides {Γ : Ctx} {a : Ty} {ρ : Env Γ} (hρ : EnvTotal ρ) :
    ∀ {e : Tm Γ a}, appliesOne e = true → (lawOne ρ e).isNoLaw = false := by
  intro e h
  unfold appliesOne at h
  split at h
  · rename_i body
    simp only [Bool.and_eq_true] at h
    obtain ⟨bs, hbs⟩ := bounds_ok ρ h.1
    obtain ⟨w, hw, ht⟩ := resVal_total (σ := .cons (Val.ofNat (Lin.meetAll bs).lo) ρ)
      ⟨Total.ofNat _, hρ⟩ _ h.2
    rw [lawOne.eq_1]
    split
    · rename_i hb; rw [hbs] at hb; cases hb
    · rename_i bs' hb
      rw [hbs] at hb; cases hb
      split
      · rfl
      · split
        · rename_i hr; rw [hw] at hr; cases hr
        · rename_i w' hr
          rw [hw] at hr; cases hr
          rw [dite_eq_left ((isTotal_iff w).mpr ht)]
          rfl
  · cases h

/-! ## Two private numbers (step M5.4, X6)

`let a := free; let b := free; atoms; R` where every leading atom reads exactly one of `a`, `b`: the
two selections are independent, each solved as above at its own lower endpoint, and `R` is a
recognised sum (`SumFibre.sumView?`, X7), evaluated there. An atom that reads both unknowns, or
neither, puts the body outside the law. -/

/-- An operand of the body read under `a` alone (`none` at `b`). -/
def underA {Γ : Ctx} : Var (Two Γ) .nat → Option (Var (.nat :: Γ) .nat)
  | .here => none
  | .there x => some x

/-- An operand of the body read under `b` alone (`none` at `a`). -/
def underB {Γ : Ctx} : Var (Two Γ) .nat → Option (Var (.nat :: Γ) .nat)
  | .here => some .here
  | .there .here => none
  | .there (.there x) => some (.there x)

theorem underA_get {Γ : Ctx} {ρ : Env Γ} {u w : Val .nat} :
    ∀ x x', underA x = some x' → (Env.cons u ρ).get x' = (two ρ u w).get x
  | .there _, _, h => by cases h; rfl

theorem underB_get {Γ : Ctx} {ρ : Env Γ} {u w : Val .nat} :
    ∀ x x', underB x = some x' → (Env.cons w ρ).get x' = (two ρ u w).get x
  | .here, _, h => by cases h; rfl
  | .there (.there _), _, h => by cases h; rfl

/-- The operands of an atom moved to another context. -/
def moveTs {Δ Δ' : Ctx} (f : Var Δ .nat → Option (Var Δ' .nat)) :
    List (Int × Var Δ .nat) → Option (List (Int × Var Δ' .nat))
  | [] => some []
  | (c, x) :: ts => match f x, moveTs f ts with
    | some x', some ts' => some ((c, x') :: ts')
    | _, _ => none

theorem moveTs_linVal {Δ Δ' : Ctx} {f : Var Δ .nat → Option (Var Δ' .nat)} {σ : Env Δ} {σ' : Env Δ'}
    (hf : ∀ x x', f x = some x' → σ'.get x' = σ.get x) :
    ∀ {ts ts'}, moveTs f ts = some ts' → Cleap.Source.linVal σ' ts' = Cleap.Source.linVal σ ts
  | [], _, h => by cases h; rfl
  | (c, x) :: ts, ts', h => by
    unfold moveTs at h
    split at h
    · rename_i x' ts'' hx ht
      cases h
      simp only [Cleap.Source.linVal, hf x x' hx, moveTs_linVal hf ht]
    · cases h

/-- An atom moved to another context. -/
def moveAtom {Δ Δ' : Ctx} (f : Var Δ .nat → Option (Var Δ' .nat)) (c : Atom Δ) : Option (Atom Δ') :=
  (moveTs f c.ts).map fun ts => ⟨c.rel, ts, c.k⟩

theorem moveAtom_holds {Δ Δ' : Ctx} {f : Var Δ .nat → Option (Var Δ' .nat)} {σ : Env Δ} {σ' : Env Δ'}
    (hf : ∀ x x', f x = some x' → σ'.get x' = σ.get x) {c : Atom Δ} {c' : Atom Δ'}
    (h : moveAtom f c = some c') : c'.Holds σ' ↔ c.Holds σ := by
  obtain ⟨ts, ht, rfl⟩ := Option.map_eq_some_iff.mp h
  unfold Atom.Holds Atom.tm
  rw [Derives.atom_one_iff, Derives.atom_one_iff, moveTs_linVal hf ht]

/-- The atom under one unknown, when it reads it with a nonzero coefficient. -/
def sideOf {Γ : Ctx} (f : Var (Two Γ) .nat → Option (Var (.nat :: Γ) .nat)) (c : Atom (Two Γ)) :
    Option (Atom (.nat :: Γ)) :=
  (moveAtom f c).filter atomOk

/-- **The atoms sorted by the unknown they read**; `none` where one relates the two or reads neither. -/
def sortAtoms {Γ : Ctx} : List (Atom (Two Γ)) →
    Option (List (Atom (.nat :: Γ)) × List (Atom (.nat :: Γ)))
  | [] => some ([], [])
  | c :: cs => match sortAtoms cs with
    | none => none
    | some (as, bs) => match sideOf underA c, sideOf underB c with
      | some a, _ => some (a :: as, bs)
      | none, some b => some (as, b :: bs)
      | none, none => none

theorem forall_cons {α : Type} {P : α → Prop} {x : α} {xs : List α} :
    (∀ y ∈ x :: xs, P y) ↔ P x ∧ ∀ y ∈ xs, P y :=
  ⟨fun h => ⟨h x (.head _), fun y hy => h y (.tail _ hy)⟩, fun h y hy => by
    cases hy with
    | head => exact h.1
    | tail _ hy => exact h.2 y hy⟩

/-- **The selections are independent**: the atoms hold together exactly when each side holds. -/
theorem sortAtoms_holds {Γ : Ctx} {ρ : Env Γ} {u w : Val .nat} :
    ∀ {cs as bs}, sortAtoms cs = some (as, bs) →
      ((∀ c ∈ cs, c.Holds (two ρ u w)) ↔
        (∀ c ∈ as, c.Holds (.cons u ρ)) ∧ ∀ c ∈ bs, c.Holds (.cons w ρ))
  | [], _, _, h => by
    cases h
    exact ⟨fun _ => ⟨(fun _ h => nomatch h), fun _ h => nomatch h⟩, fun _ _ h => nomatch h⟩
  | c :: cs, as, bs, h => by
    unfold sortAtoms at h
    split at h
    · cases h
    · rename_i as' bs' hs
      have ih := sortAtoms_holds (ρ := ρ) (u := u) (w := w) hs
      rw [forall_cons, ih]
      split at h
      · rename_i a _ ha
        cases h
        rw [forall_cons, moveAtom_holds underA_get (Option.filter_eq_some_iff.mp ha).1, and_assoc]
      · rename_i b _ hb
        cases h
        rw [forall_cons, moveAtom_holds underB_get (Option.filter_eq_some_iff.mp hb).1]
        exact and_left_comm
      · cases h

theorem sortAtoms_ok {Γ : Ctx} : ∀ {cs : List (Atom (Two Γ))} {as bs}, sortAtoms cs = some (as, bs) →
    as.all atomOk = true ∧ bs.all atomOk = true
  | [], _, _, h => by cases h; exact ⟨rfl, rfl⟩
  | c :: cs, as, bs, h => by
    unfold sortAtoms at h
    split at h
    · cases h
    · rename_i as' bs' hs
      have ih := sortAtoms_ok hs
      split at h
      · rename_i a _ ha
        cases h
        exact ⟨by rw [List.all_cons, (Option.filter_eq_some_iff.mp ha).2, ih.1]; rfl, ih.2⟩
      · rename_i b _ hb
        cases h
        exact ⟨ih.1, by rw [List.all_cons, (Option.filter_eq_some_iff.mp hb).2, ih.2]; rfl⟩
      · cases h

/-- An empty meet: the atoms hold at no value of the unknown. -/
theorem bounds_empty {Γ : Ctx} {ρ : Env Γ} {u : Val .nat} : ∀ {cs : List (Atom (.nat :: Γ))} {bs : List Lin},
    bounds ρ cs = some bs → (Lin.meetAll bs).isEmpty = true → ¬ ∀ c ∈ cs, c.Holds (.cons u ρ)
  | [], _, hb, he, _ => by cases hb; cases he
  | c :: cs, bs, hb, he, hall => by
    have hc := hb
    unfold bounds at hc
    cases hsc : srcLin ρ c with
    | error _ => rw [hsc] at hc; cases hc
    | ok b₀ =>
      obtain ⟨n, hn⟩ := Cleap.Bridge.AbsRules.num_of_holds hsc (hall c (.head _))
      exact Lin.isEmpty_sound he n ((Lin.meetAll_holds bs n).mpr ((bounds_holds hn hb).mp hall))

/-- At a nonempty meet's lower endpoint the atoms hold. -/
theorem bounds_endpoint {Γ : Ctx} {ρ : Env Γ} {cs : List (Atom (.nat :: Γ))} {bs : List Lin}
    (hb : bounds ρ cs = some bs) (he : (Lin.meetAll bs).isEmpty = false) :
    ∀ c ∈ cs, c.Holds (.cons (Val.ofNat (Lin.meetAll bs).lo) ρ) :=
  (bounds_holds (PairSound.num?_ofNat _) hb).mpr
    ((Lin.meetAll_holds bs _).mp (Lin.isEmpty_complete he))

/-- A recognised sum evaluated, at the type of numbers. -/
def sumVal {Δ : Ctx} (σ : Env Δ) : {c : Ty} → Tm Δ c → Option (Val c)
  | .nat, t => match sumView? t with
    | some d => (Cleap.Source.linVal σ d.ts).map fun s : Int => Val.ofNat (s + d.k).toNat
    | none => none
  | _, _ => none

theorem sumVal_derives {Δ : Ctx} {σ : Env Δ} {c : Ty} {t : Tm Δ c} {w : Val c}
    (h : sumVal σ t = some w) : Total w ∧ Derives σ t w := by
  cases c with
  | nat =>
    simp only [sumVal] at h
    split at h
    · rename_i d hd
      obtain ⟨s, hs, rfl⟩ := Option.map_eq_some_iff.mp h
      obtain ⟨n, v, hn, hv, ht, hdv⟩ := sumView?_derives t d s hd hs
      rw [← hn, Int.toNat_natCast, ← PairSound.eq_ofNat_of_num? hv]
      exact ⟨ht, hdv⟩
    · cases h
  | _ => cases h

/-- Whether a term is a recognised sum of numbers. -/
def isSum {Δ : Ctx} : {c : Ty} → Tm Δ c → Bool
  | .nat, t => (sumView? t).isSome
  | _, _ => false

theorem linVal_total {Δ : Ctx} {σ : Env Δ} (hσ : EnvTotal σ) :
    ∀ ts : List (Int × Var Δ .nat), ∃ s, Cleap.Source.linVal σ ts = some s
  | [] => ⟨0, rfl⟩
  | (c, x) :: ts => by
    obtain ⟨s, hs⟩ := linVal_total hσ ts
    obtain ⟨n, hn⟩ := (envTotal_get x hσ).exists_ofNat
    exact ⟨c * n + s, by simp only [Cleap.Source.linVal, hn, PairSound.num?_ofNat, hs]⟩

theorem sumVal_total {Δ : Ctx} {σ : Env Δ} (hσ : EnvTotal σ) {c : Ty} {t : Tm Δ c}
    (h : isSum t = true) : ∃ w, sumVal σ t = some w := by
  cases c with
  | nat =>
    obtain ⟨d, hd⟩ := Option.isSome_iff_exists.mp h
    obtain ⟨s, hs⟩ := linVal_total hσ d.ts
    exact ⟨_, by simp only [sumVal, hd, hs, Option.map_some]; rfl⟩
  | _ => cases h

/-- **The selection law for two unknowns** (step M5.4, X6). -/
def lawTwo {Γ : Ctx} {a : Ty} (ρ : Env Γ) : (e : Tm Γ a) → Outcome ρ e
  | .let_ (a := .nat) .free (.let_ (a := .nat) .free body) =>
    match hs : sortAtoms (leadAtoms body) with
    | none => .noLaw
    | some (as, bs) =>
      match ha : bounds ρ as, hb : bounds ρ bs with
      | some la, some lb =>
        if hea : (Lin.meetAll la).isEmpty = true then
          .empty fun v hv hd => by
            obtain ⟨u, -, hd⟩ := Derives.let_iff.mp hd
            obtain ⟨w, -, hd⟩ := Derives.let_iff.mp hd
            exact bounds_empty ha hea ((sortAtoms_holds hs).mp (leadAtoms_holds hv hd)).1
        else if heb : (Lin.meetAll lb).isEmpty = true then
          .empty fun v hv hd => by
            obtain ⟨u, -, hd⟩ := Derives.let_iff.mp hd
            obtain ⟨w, -, hd⟩ := Derives.let_iff.mp hd
            exact bounds_empty hb heb ((sortAtoms_holds hs).mp (leadAtoms_holds hv hd)).2
        else
          match hr : sumVal (two ρ (.ofNat (Lin.meetAll la).lo) (.ofNat (Lin.meetAll lb).lo))
              (afterLead body) with
          | none => .noLaw
          | some w => .found .twoUnknowns w (sumVal_derives hr).1
              (.let_ .free (.let_ .free (derives_of_lead ((sortAtoms_holds hs).mpr
                ⟨bounds_endpoint ha (Bool.eq_false_iff.mpr hea),
                  bounds_endpoint hb (Bool.eq_false_iff.mpr heb)⟩) (sumVal_derives hr).2)))
      | _, _ => .noLaw
  | _ => .noLaw

/-- **Where the law for two unknowns applies** (syntactic): each leading atom reads exactly one of
them, and the result is a recognised sum. -/
def appliesTwo {Γ : Ctx} {a : Ty} : Tm Γ a → Bool
  | .let_ (a := .nat) .free (.let_ (a := .nat) .free body) =>
    (sortAtoms (leadAtoms body)).isSome && isSum (afterLead body)
  | _ => false

theorem lawTwo_decides {Γ : Ctx} {a : Ty} {ρ : Env Γ} (hρ : EnvTotal ρ) :
    ∀ {e : Tm Γ a}, appliesTwo e = true → (lawTwo ρ e).isNoLaw = false := by
  intro e h
  unfold appliesTwo at h
  split at h
  · rename_i body
    simp only [Bool.and_eq_true] at h
    obtain ⟨⟨as, bs⟩, hs⟩ := Option.isSome_iff_exists.mp h.1
    obtain ⟨la, hla⟩ := bounds_ok ρ (sortAtoms_ok hs).1
    obtain ⟨lb, hlb⟩ := bounds_ok ρ (sortAtoms_ok hs).2
    obtain ⟨w, hw⟩ := sumVal_total (σ := two ρ (.ofNat (Lin.meetAll la).lo) (.ofNat (Lin.meetAll lb).lo))
      ⟨Total.ofNat _, Total.ofNat _, hρ⟩ h.2
    rw [lawTwo.eq_1]
    split
    · rename_i hn; rw [hs] at hn; cases hn
    · rename_i as' bs' hs'
      rw [hs] at hs'; cases hs'
      split
      · rename_i la' lb' ha hb
        rw [hla] at ha; cases ha
        rw [hlb] at hb; cases hb
        split
        · rfl
        · split
          · rfl
          · split
            · rename_i hr; rw [hw] at hr; cases hr
            · rfl
      · rename_i hn; exact (hn _ _ hla hlb).elim
  · cases h

/-- **The selection law** (S8; step M5.4): for one private number, or for two that no guard relates. -/
def law {Γ : Ctx} {a : Ty} (ρ : Env Γ) (e : Tm Γ a) : Outcome ρ e :=
  if appliesTwo e then lawTwo ρ e else lawOne ρ e

/-- **Where the law applies** (syntactic). -/
def applies {Γ : Ctx} {a : Ty} (e : Tm Γ a) : Bool := appliesTwo e || appliesOne e

/-- **Where the law applies, at a total environment, it decides** (A3's premise). -/
theorem law_decides {Γ : Ctx} {a : Ty} {ρ : Env Γ} (hρ : EnvTotal ρ) {e : Tm Γ a}
    (h : applies e = true) : (law ρ e).isNoLaw = false := by
  unfold law
  cases h2 : appliesTwo e with
  | true => exact lawTwo_decides hρ h2
  | false =>
    unfold applies at h
    rw [h2, Bool.false_or] at h
    exact lawOne_decides hρ h

/-! ## The witness function (A3) -/

/-- **The generated witness** at `ρ`: the law's checked witness, if it found one. -/
def witness? {Γ : Ctx} {a : Ty} (ρ : Env Γ) (e : Tm Γ a) : Option (Val a) :=
  match law ρ e with
  | .found _ w _ _ => some w
  | _ => none

/-- **A3, soundness**: a generated witness is a total value derived at `ρ`. -/
theorem witness?_sound {Γ : Ctx} {a : Ty} {ρ : Env Γ} {e : Tm Γ a} {w : Val a}
    (h : witness? ρ e = some w) : Total w ∧ Derives ρ e w := by
  unfold witness? at h
  split at h
  · rename_i _ w' ht hm _; cases h; exact ⟨ht, hm⟩
  · cases h

/-- **A3, completeness**: where the law applies, at a total environment, the witness function
returns nothing exactly when no total value is derived. -/
theorem witness?_complete {Γ : Ctx} {a : Ty} {ρ : Env Γ} {e : Tm Γ a} (ha : applies e = true)
    (hρ : EnvTotal ρ) : witness? ρ e = none ↔ ¬ ∃ v, Total v ∧ Derives ρ e v := by
  have hd := law_decides hρ ha
  unfold witness?
  split
  · rename_i _ w ht hm hl
    exact ⟨(fun h => nomatch h), fun h => absurd ⟨w, ht, hm⟩ h⟩
  · rename_i hl
    refine ⟨fun _ => ?_, fun _ => rfl⟩
    cases hlaw : law ρ e with
    | found l w ht hm => exact absurd hlaw (hl l w ht hm)
    | empty hx => exact fun ⟨v, hv, hdv⟩ => hx v hv hdv
    | noLaw => rw [hlaw] at hd; cases hd

/-- **The law as a source of witnesses** (S9: provenance *generated*). -/
def source {Γ : Ctx} {a : Ty} (body : Tm Γ a) : Cleap.Bridge.NegTable.WitnessSource body :=
  fun input => match law (Cleap.Bridge.NegTable.Inp.env input) body with
    | .found l w ht hm => some ⟨⟨w, ht, hm⟩, l⟩
    | _ => none

theorem source_value {Γ : Ctx} {a : Ty} (body : Tm Γ a) (input : Cleap.Bridge.NegTable.Inp Γ) :
    (source body input).map (·.v) = witness? (Cleap.Bridge.NegTable.Inp.env input) body := by
  unfold source witness?
  cases law (Cleap.Bridge.NegTable.Inp.env input) body <;> rfl

/-- **A3 for the source**: where the law applies, at a total input, the source returns nothing
exactly when no total value is derived there. -/
theorem source_complete {Γ : Ctx} {a : Ty} {body : Tm Γ a} (ha : applies body = true)
    {input : Cleap.Bridge.NegTable.Inp Γ} (hρ : EnvTotal (Cleap.Bridge.NegTable.Inp.env input)) :
    source body input = none ↔
      ¬ ∃ v, Total v ∧ Derives (Cleap.Bridge.NegTable.Inp.env input) body v := by
  rw [← witness?_complete ha hρ, ← source_value]
  cases source body input <;> simp

end Cleap.Bridge.WitnessLaw
