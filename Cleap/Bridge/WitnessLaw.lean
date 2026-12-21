import Cleap.Bridge.NegTable
import Cleap.Bridge.PairSound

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
* `witness?`, `witness?_sound`, `witness?_complete` (A3): sound, and where the law applies at a
  total environment it returns nothing iff no result exists.
* `source`: the law as a `WitnessSource`, what the generated `q.replyAny` passes.
-/

namespace Cleap.Bridge.WitnessLaw

open Cleap.Source (Ctx Ty Tm Var Val Env Total Derives Le)
open Cleap.Bridge.AbsRules (Atom leadAtoms leadAtoms_holds bounds bounds_holds srcLin split Excl AbsRuleA
  jointEmpty jointEmpty_sound)
open Cleap.Bridge.NEG3Complement (Lin)
open Cleap.Bridge.NegTable (EnvTotal isTotal isTotal_iff)

/-- The term after its leading atoms. -/
def afterLead {Γ : Ctx} {a : Ty} : Tm Γ a → Tm Γ a
  | .guard (.atom _ _ _) e => afterLead e
  | e => e

theorem derives_of_lead {Γ : Ctx} {a : Ty} {σ : Env Γ} {v : Val a} :
    ∀ {e : Tm Γ a}, (∀ c ∈ leadAtoms e, c.Holds σ) → Derives σ (afterLead e) v → Derives σ e v
  | .guard (.atom rel ts k) _, h, hd =>
    .guard (h ⟨rel, ts, k⟩ (.head _)) (derives_of_lead (fun c hc => h c (.tail _ hc)) hd)
  | .var _, _, hd | .let_ .., _, hd | .choice .., _, hd | .failed, _, hd | .zero, _, hd | .one, _, hd
  | .pair .., _, hd | .fst _, _, hd | .snd _, _, hd | .caseBit .., _, hd | .nzero, _, hd
  | .succ _, _, hd | .caseNat .., _, hd | .free, _, hd | .eq .., _, hd | .atom .., _, hd
  | .recNat .., _, hd | .checked .., _, hd => hd
  | .guard (.var _) _, _, hd | .guard (.let_ ..) _, _, hd | .guard (.choice ..) _, _, hd
  | .guard .failed _, _, hd | .guard .zero _, _, hd | .guard .one _, _, hd | .guard (.fst _) _, _, hd
  | .guard (.snd _) _, _, hd | .guard (.caseBit ..) _, _, hd | .guard (.caseNat ..) _, _, hd
  | .guard .free _, _, hd | .guard (.eq ..) _, _, hd | .guard (.guard ..) _, _, hd
  | .guard (.recNat ..) _, _, hd => hd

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
endpoint and checked; the empty interval, with its exclusion; or no law for this body. -/
inductive Outcome {Γ : Ctx} {a : Ty} (ρ : Env Γ) (e : Tm Γ a) : Type where
  | found (w : Val a) (total : Total w) (mem : Derives ρ e w)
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
def law {Γ : Ctx} {a : Ty} (ρ : Env Γ) : (e : Tm Γ a) → Outcome ρ e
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
            .found w ((isTotal_iff w).mp ht)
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
    simp only [split_yreads, h.1, if_true, split_coeff]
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
            simp only [resVal, h.1, if_true, hw, Option.bind_some, PairSound.num?_ofNat, hb]
          | _ => intro h; simp [pureRes] at h
        | there _ => intro h; simp [pureRes] at h
      | _ => intro h; simp [pureRes] at h
    | _ => intro h; simp [pureRes] at h
  | _ => intro h; simp [pureRes] at h

/-- **Where the law applies** (syntactic): `let y := free` over a number, leading atoms the
translation accepts, then a result in the grammar. -/
def applies {Γ : Ctx} {a : Ty} : Tm Γ a → Bool
  | .let_ (a := .nat) .free body => (leadAtoms body).all atomOk && pureRes isThere (afterLead body)
  | _ => false

/-- Whether an outcome is `noLaw`. -/
def Outcome.isNoLaw {Γ : Ctx} {a : Ty} {ρ : Env Γ} {e : Tm Γ a} : Outcome ρ e → Bool
  | .noLaw => true
  | _ => false

/-- **Where the law applies, at a total environment, it decides** (A3's premise). -/
theorem law_decides {Γ : Ctx} {a : Ty} {ρ : Env Γ} (hρ : EnvTotal ρ) :
    ∀ {e : Tm Γ a}, applies e = true → (law ρ e).isNoLaw = false := by
  intro e h
  unfold applies at h
  split at h
  · rename_i body
    simp only [Bool.and_eq_true] at h
    obtain ⟨bs, hbs⟩ := bounds_ok ρ h.1
    obtain ⟨w, hw, ht⟩ := resVal_total (σ := .cons (Val.ofNat (Lin.meetAll bs).lo) ρ)
      ⟨Total.ofNat _, hρ⟩ _ h.2
    rw [law.eq_1]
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
          rw [dif_pos ((isTotal_iff w).mpr ht)]
          rfl
  · cases h

/-! ## The witness function (A3) -/

/-- **The generated witness** at `ρ`: the law's checked witness, if it found one. -/
def witness? {Γ : Ctx} {a : Ty} (ρ : Env Γ) (e : Tm Γ a) : Option (Val a) :=
  match law ρ e with
  | .found w _ _ => some w
  | _ => none

/-- **A3, soundness**: a generated witness is a total value derived at `ρ`. -/
theorem witness?_sound {Γ : Ctx} {a : Ty} {ρ : Env Γ} {e : Tm Γ a} {w : Val a}
    (h : witness? ρ e = some w) : Total w ∧ Derives ρ e w := by
  unfold witness? at h
  split at h
  · rename_i w' ht hm _; cases h; exact ⟨ht, hm⟩
  · cases h

/-- **A3, completeness**: where the law applies, at a total environment, the witness function
returns nothing exactly when no total value is derived. -/
theorem witness?_complete {Γ : Ctx} {a : Ty} {ρ : Env Γ} {e : Tm Γ a} (ha : applies e = true)
    (hρ : EnvTotal ρ) : witness? ρ e = none ↔ ¬ ∃ v, Total v ∧ Derives ρ e v := by
  have hd := law_decides hρ ha
  unfold witness?
  split
  · rename_i w ht hm hl
    exact ⟨(fun h => nomatch h), fun h => absurd ⟨w, ht, hm⟩ h⟩
  · rename_i hl
    refine ⟨fun _ => ?_, fun _ => rfl⟩
    cases hlaw : law ρ e with
    | found w ht hm => exact absurd hlaw (hl w ht hm)
    | empty hx => exact fun ⟨v, hv, hdv⟩ => hx v hv hdv
    | noLaw => rw [hlaw] at hd; cases hd

/-- **The law as a source of witnesses** (S9: provenance *generated*). -/
def source {Γ : Ctx} {a : Ty} (body : Tm Γ a) : Cleap.Bridge.NegTable.WitnessSource body :=
  fun input => match law (Cleap.Bridge.NegTable.Inp.env input) body with
    | .found w ht hm => some ⟨w, ht, hm⟩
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
