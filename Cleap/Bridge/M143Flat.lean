import Cleap.Bridge.M117Early
import Cleap.Bridge.NegFindParts

/-!
# Cleap.Bridge.M143Flat: a result that adds any number of numbers, as one sum (step M143)

doc/TASK-LEAN-AFTER-1147.md M143; doc/reports/REPORT-M143.md. `a + b` is a plain sum in the source language, but `a + (b + c)` isn't: an argument that is itself a sum is bound first,
`let t := b + c; a + t`. The recogniser of step M5 (`SumFibre.sumView?`) reads the first and not the second, so nothing built on it reads a total of three numbers.

* `read`: reads both, with the sums that enclosing `let`s stand for.
* `flat`: the same query with its result as one plain sum. Where the result isn't one, it stays as it is.
* `flat_derives`, `flat_reaches`: **the query with the plain sum has the same results**, at every input, defined or not, and at the same private numbers.

So what is proved of plain sums holds of the others too, and no older reader changes.
-/

namespace Cleap.Bridge.M143Flat

open Cleap.Source (Ctx Ty Tm Var Val Env Total Derives Le)
open Cleap.Bridge.NegTable (Reaches)
open Cleap.Bridge.SumFibre (afterLead sumView?)
open Cleap.Bridge.AnyWitness (sumBody)
open Cleap.Bridge.WitnessLaw (isSum)
open Cleap.Bridge.PairSound (num?_ofNat eq_ofNat_of_num?)

/-! ## Sums of variables -/

/-- The variables that are added, each as often as it is, and a constant. -/
structure Sum (Γ : Ctx) where
  vars : List (Var Γ .nat)
  const : Nat

namespace Sum

variable {Γ : Ctx}

def add (d d' : Sum Γ) : Sum Γ := ⟨d.vars ++ d'.vars, d.const + d'.const⟩

/-- The total of the variables, where they are all numbers. -/
def total? (ρ : Env Γ) : List (Var Γ .nat) → Option Nat
  | [] => some 0
  | x :: xs => match (ρ.get x).num?, total? ρ xs with
    | some n, some s => some (n + s)
    | _, _ => none

def number? (d : Sum Γ) (ρ : Env Γ) : Option Nat := (total? ρ d.vars).map (· + d.const)

/-- A variable alone. -/
def var (x : Var Γ .nat) : Sum Γ := ⟨[x], 0⟩

/-- The sum as a term, without a `let`. -/
def term (d : Sum Γ) : Tm Γ .nat := d.vars.foldr (fun x t => .recNat (.var x) t (.succ (.var .here))) (d.const.repeat .succ .nzero)

theorem total?_append {ρ : Env Γ} {ys : List (Var Γ .nat)} : ∀ {xs : List (Var Γ .nat)} {n : Nat},
    total? ρ (xs ++ ys) = some n ↔ ∃ s t, total? ρ xs = some s ∧ total? ρ ys = some t ∧ n = s + t
  | [], n => ⟨fun h => ⟨0, n, rfl, h, (Nat.zero_add n).symm⟩, by rintro ⟨_, t, ⟨⟩, h, rfl⟩; rw [Nat.zero_add]; exact h⟩
  | x :: xs, n => by
    have ih := @total?_append ρ ys xs
    simp only [List.cons_append, total?]
    cases (ρ.get x).num? with
    | none => simp
    | some m =>
      cases h : total? ρ (xs ++ ys) with
      | none =>
        constructor
        · nofun
        · rintro ⟨s, t, hs, ht, -⟩
          cases hx : total? ρ xs with
          | none => rw [hx] at hs; cases hs
          | some s' => exact absurd (ih.mpr ⟨s', t, hx, ht, rfl⟩) (by rw [h]; nofun)
      | some r =>
        obtain ⟨s, t, hs, ht, rfl⟩ := ih.mp h
        rw [hs, ht]
        constructor
        · rintro ⟨⟩; exact ⟨m + s, t, rfl, rfl, by omega⟩
        · rintro ⟨_, _, ⟨⟩, ⟨⟩, rfl⟩; exact congrArg some (by omega)

theorem number?_add {ρ : Env Γ} {d d' : Sum Γ} {n : Nat} : (d.add d').number? ρ = some n ↔ ∃ s t, d.number? ρ = some s ∧ d'.number? ρ = some t ∧ n = s + t := by
  unfold number? add
  simp only [Option.map_eq_some_iff, total?_append]
  constructor
  · rintro ⟨_, ⟨s, t, hs, ht, rfl⟩, rfl⟩; exact ⟨_, _, ⟨s, hs, rfl⟩, ⟨t, ht, rfl⟩, by omega⟩
  · rintro ⟨_, _, ⟨s, hs, rfl⟩, ⟨t, ht, rfl⟩, rfl⟩; exact ⟨_, ⟨s, t, hs, ht, rfl⟩, by omega⟩

theorem number?_var {ρ : Env Γ} {x : Var Γ .nat} : (var x).number? ρ = (ρ.get x).num? := by
  unfold number? var total? total?
  cases (ρ.get x).num? <;> rfl

end Sum

/-! ## Reading a result -/

variable {Γ Δ : Ctx} {a c : Ty}

/-- What each number variable of `Δ` stands for, as a sum over `Γ`. -/
abbrev Meaning (Γ Δ : Ctx) : Type := Var Δ .nat → Sum Γ

/-- One more variable, the innermost. -/
def Meaning.cons (d : Sum Γ) (σ : Meaning Γ Δ) : Meaning Γ (.nat :: Δ)
  | .here => d
  | .there x => σ x

/-- **The reader**: `R ::= variable | zero | succ R | R + R | let x := R; R`. -/
def read : {Δ : Ctx} → {c : Ty} → Tm Δ c → Meaning Γ Δ → Option (Sum Γ)
  | _, .nat, .var x, σ => some (σ x)
  | _, _, .nzero, _ => some ⟨[], 0⟩
  | _, _, .succ e, σ => (read e σ).map fun d => { d with const := d.const + 1 }
  | _, _, .recNat e z (.succ (.var .here)), σ => match read e σ, read z σ with
    | some d, some d' => some (d.add d')
    | _, _ => none
  | _, _, .let_ (a := .nat) e body, σ => match read e σ with
    | some d => read body (Meaning.cons d σ)
    | none => none
  | _, _, _, _ => none

/-- **What is read is right**: a total value of the term is the number that the sum gives. -/
theorem read_sound {ρ : Env Γ} {Δ : Ctx} {c : Ty} (e : Tm Δ c) (σ : Meaning Γ Δ) : ∀ (ρ' : Env Δ) (d : Sum Γ) (v : Val c), read e σ = some d →
    (∀ x n, ρ'.get x = .ofNat n → (σ x).number? ρ = some n) → Total v → Derives ρ' e v → ∃ n, v.num? = some n ∧ d.number? ρ = some n := by
  fun_induction read e σ with
  | case1 Δ x σ =>
    intro ρ' d v h hσ hv hd
    cases h
    obtain ⟨n, rfl⟩ := hv.exists_ofNat
    exact ⟨n, num?_ofNat n, hσ x n (hv.le_eq (Derives.var_iff.mp hd)).symm⟩
  | case2 =>
    intro ρ' d v h _ hv hd
    cases h
    cases hv.le_eq (Derives.nzero_iff.mp hd)
    exact ⟨0, rfl, rfl⟩
  | case3 Δ e σ ih =>
    intro ρ' d v h hσ hv hd
    obtain ⟨d', hd', rfl⟩ := Option.map_eq_some_iff.mp h
    rcases Derives.succ_iff.mp hd with rfl | ⟨w, rfl, hw⟩
    · exact nomatch hv
    obtain ⟨n, h1, h2⟩ := ih ρ' d' w hd' hσ (Total.succ_iff.mp hv) hw
    obtain ⟨s, hs, rfl⟩ := Option.map_eq_some_iff.mp h2
    exact ⟨s + d'.const + 1, by show Option.map (· + 1) w.num? = _; rw [h1]; rfl, Option.map_eq_some_iff.mpr ⟨s, hs, by simp only; omega⟩⟩
  | case4 Δ e z σ d₁ d₂ hz he ihe ihz =>
    intro ρ' d v h hσ hv hd
    cases h
    obtain ⟨i, j, hi, hj, rfl⟩ := Cleap.Source.Recursion.add_total hd hv
    obtain ⟨n, h1, h2⟩ := ihe ρ' d₁ _ he hσ (Total.ofNat i) hi
    obtain ⟨m, h3, h4⟩ := ihz ρ' d₂ _ hz hσ (Total.ofNat j) hj
    rw [num?_ofNat] at h1 h3
    cases h1; cases h3
    exact ⟨j + i, num?_ofNat _, Sum.number?_add.mpr ⟨i, j, h2, h4, Nat.add_comm j i⟩⟩
  | case5 => intro _ _ _ h; cases h
  | case6 Δ b e body σ d₁ he ihe ihb =>
    intro ρ' d v h hσ hv hd
    obtain ⟨u, hu, hb⟩ := Derives.let_iff.mp hd
    refine ihb (.cons u ρ') d v h (fun x n hx => ?_) hv hb
    cases x with
    | here =>
      cases (show u = .ofNat n from hx)
      obtain ⟨m, h1, h2⟩ := ihe ρ' d₁ _ he hσ (Total.ofNat n) hu
      rw [num?_ofNat] at h1; cases h1
      exact h2
    | there x => exact hσ x n hx
  | case7 => intro _ _ _ h; cases h
  | case8 => intro _ _ _ h; cases h

/-- **And nothing is lost**: where the sum gives a number, the term has it as a value. -/
theorem read_derives {ρ : Env Γ} {Δ : Ctx} {c : Ty} (e : Tm Δ c) (σ : Meaning Γ Δ) : ∀ (ρ' : Env Δ) (d : Sum Γ) (n : Nat), read e σ = some d →
    (∀ x n, (σ x).number? ρ = some n → ρ'.get x = .ofNat n) → d.number? ρ = some n → ∃ v : Val c, v.num? = some n ∧ Derives ρ' e v := by
  fun_induction read e σ with
  | case1 Δ x σ =>
    intro ρ' d n h hσ hn
    cases h
    exact ⟨.ofNat n, num?_ofNat n, Derives.var_iff.mpr (hσ x n hn ▸ Le.refl _)⟩
  | case2 =>
    intro ρ' d n h _ hn
    cases h; cases hn
    exact ⟨.nzero, rfl, Derives.nzero_iff.mpr (Le.refl _)⟩
  | case3 Δ e σ ih =>
    intro ρ' d n h hσ hn
    obtain ⟨d', hd', rfl⟩ := Option.map_eq_some_iff.mp h
    obtain ⟨s, hs, rfl⟩ := Option.map_eq_some_iff.mp hn
    obtain ⟨v, h1, h2⟩ := ih ρ' d' (s + d'.const) hd' hσ (Option.map_eq_some_iff.mpr ⟨s, hs, rfl⟩)
    exact ⟨.succ v, by show Option.map (· + 1) v.num? = _; rw [h1]; rfl, Derives.succ_iff.mpr (.inr ⟨v, rfl, h2⟩)⟩
  | case4 Δ e z σ d₁ d₂ hz he ihe ihz =>
    intro ρ' d n h hσ hn
    cases h
    obtain ⟨s, t, hs, ht, rfl⟩ := Sum.number?_add.mp hn
    obtain ⟨_, h1, h2⟩ := ihe ρ' d₁ s he hσ hs
    obtain ⟨_, h3, h4⟩ := ihz ρ' d₂ t hz hσ ht
    cases eq_ofNat_of_num? h1; cases eq_ofNat_of_num? h3
    exact ⟨.ofNat (t + s), by rw [num?_ofNat, Nat.add_comm], Cleap.Source.Recursion.add_derives h2 h4⟩
  | case5 => intro _ _ _ h; cases h
  | case6 Δ b e body σ d₁ he ihe ihb =>
    intro ρ' d n h hσ hn
    -- The bound sum may have no value, where the result doesn't need it. Then it is left undefined.
    obtain ⟨u, hu, hi⟩ : ∃ u, Derives ρ' e u ∧ ∀ m, d₁.number? ρ = some m → u = .ofNat m := by
      cases h1 : d₁.number? ρ with
      | none => exact ⟨.bot, .bot, nofun⟩
      | some m =>
        obtain ⟨u, h2, h3⟩ := ihe ρ' d₁ m he hσ h1
        exact ⟨u, h3, fun _ h => by cases h; exact eq_ofNat_of_num? h2⟩
    obtain ⟨v, h1, h2⟩ := ihb (.cons u ρ') d n h (fun x m hx => match x with | .here => hi m hx | .there x => hσ x m hx) hn
    exact ⟨v, h1, Derives.let_iff.mpr ⟨u, hu, h2⟩⟩
  | case7 => intro _ _ _ h; cases h
  | case8 => intro _ _ _ h; cases h

/-- Each variable stands for itself. -/
theorem var_iff {ρ : Env Γ} {x : Var Γ .nat} {n : Nat} : (Sum.var x).number? ρ = some n ↔ ρ.get x = .ofNat n := by
  rw [Sum.number?_var]
  exact ⟨eq_ofNat_of_num?, fun h => h ▸ num?_ofNat n⟩

/-- The plain sum reads as itself. -/
theorem read_term : ∀ (d : Sum Γ), read d.term Sum.var = some d
  | ⟨[], k⟩ => by
    induction k with
    | zero => rfl
    | succ k ih => show (read (Sum.term ⟨[], k⟩) Sum.var).map _ = _; rw [ih]; rfl
  | ⟨x :: xs, k⟩ => by
    show (match some (Sum.var x), read (Sum.term ⟨xs, k⟩) Sum.var with | some d, some d' => some (d.add d') | _, _ => none) = _
    rw [read_term ⟨xs, k⟩]
    exact congrArg (fun k => some (Sum.mk (x :: xs) k)) (Nat.zero_add k)

/-- Two terms that read as the same sum have the same total values. -/
theorem same {ρ : Env Γ} {e e' : Tm Γ c} {d : Sum Γ} (h : read e Sum.var = some d) (h' : read e' Sum.var = some d) {v : Val c} (hv : Total v) (hd : Derives ρ e v) :
    Derives ρ e' v := by
  obtain ⟨n, h1, h2⟩ := read_sound e _ ρ d v h (fun _ _ => var_iff.mpr) hv hd
  obtain ⟨w, h3, h4⟩ := read_derives e' _ ρ d n h' (fun _ _ => var_iff.mp) h2
  exact SumFibre.num?_inj h3 h1 ▸ h4

/-! ## The query with a plain sum -/

/-- **The same private numbers and guards, and the result as one sum**, if it is one. -/
def flat : {Γ : Ctx} → {a : Ty} → Tm Γ a → Tm Γ a
  | _, _, .let_ (a := .nat) .free body => .let_ .free (flat body)
  | _, _, .guard (.atom r ts k) e => .guard (.atom r ts k) (flat e)
  | _, .nat, e => match read e Sum.var with
    | some d => d.term
    | none => e
  | _, _, e => e

/-- **The same results.** -/
theorem flat_derives {Γ : Ctx} {a : Ty} (e : Tm Γ a) : ∀ {ρ : Env Γ} {v : Val a}, Total v → (Derives ρ (flat e) v ↔ Derives ρ e v) := by
  fun_induction flat e with
  | case1 _ _ body ih =>
    intro ρ v hv
    rw [Derives.let_iff, Derives.let_iff]
    exact exists_congr fun u => and_congr_right fun _ => ih hv
  | case2 _ _ r ts k e ih =>
    intro ρ v hv
    rw [Derives.guard_iff, Derives.guard_iff, ih hv]
  | case3 _ d _ _ _ hd => exact fun hv => ⟨same (read_term d) hd hv, same hd (read_term d) hv⟩
  | case4 => exact fun _ => .rfl
  | case5 => exact fun _ => .rfl

/-- **The same results at the same private numbers.** -/
theorem flat_reaches {Γ : Ctx} {a : Ty} (e : Tm Γ a) : ∀ {us : List Nat} {ρ : Env Γ} {v : Val a}, Total v → Reaches us ρ (flat e) v → Reaches us ρ e v := by
  intro us
  cases us with
  | nil => exact fun hv h => (flat_derives e hv).mp h
  | cons u us =>
    revert u us
    fun_induction flat e with
    | case1 _ _ body ih =>
      intro u us ρ v hv h
      cases us with
      | nil => exact (flat_derives body hv).mp h
      | cons u' us => exact ih u' us hv h
    | case2 => exact fun _ _ _ _ _ h => h.elim
    | case3 _ d _ _ _ _ =>
      intro _ _ _ _ _ h
      obtain ⟨_ | _, k⟩ := d
      · cases k <;> exact h.elim
      · exact h.elim
    | case4 => exact fun _ _ _ _ _ h => h
    | case5 => exact fun _ _ _ _ _ h => h

/-! ## Nothing that was a sum is lost -/

theorem sumView?_term : ∀ (d : Sum Γ), (sumView? d.term).isSome = true
  | ⟨[], k⟩ => by
    induction k with
    | zero => rfl
    | succ k ih => show ((sumView? (Sum.term ⟨[], k⟩)).map _).isSome = true; rw [Option.isSome_map]; exact ih
  | ⟨x :: xs, k⟩ => by
    obtain ⟨d, hd⟩ := Option.isSome_iff_exists.mp (sumView?_term ⟨xs, k⟩)
    have hd : sumView? (xs.foldr (fun x t => Tm.recNat (.var x) t (.succ (.var .here))) (k.repeat .succ .nzero)) = some d := hd
    simp only [Sum.term, List.foldr_cons, sumView?, hd, Option.isSome_some]

/-- No guard leads a plain sum. -/
theorem afterLead_term : ∀ (d : Sum Γ), afterLead d.term = d.term
  | ⟨[], 0⟩ | ⟨[], _ + 1⟩ | ⟨_ :: _, _⟩ => rfl

theorem isSum_flat {Γ : Ctx} {a : Ty} (e : Tm Γ a) : isSum (afterLead e) = true → isSum (afterLead (flat e)) = true := by
  fun_induction flat e with
  | case1 Γ b body =>
    intro h
    cases b with
    | nat => cases h
    | _ => cases h
  | case2 _ _ r ts k e ih => exact ih
  | case3 _ d _ _ _ hd => rw [afterLead_term]; exact fun _ => sumView?_term d
  | case4 => exact id
  | case5 => exact id

theorem sumBody_flat {Γ : Ctx} {a : Ty} (e : Tm Γ a) : sumBody e = true → sumBody (flat e) = true := by
  fun_induction flat e with
  | case1 _ _ body ih => exact ih
  | case2 _ _ r ts k e _ => exact isSum_flat e
  | case3 _ d _ _ _ hd =>
    intro _
    have h : isSum (afterLead d.term) = true := by rw [afterLead_term]; exact sumView?_term d
    match d, h with
    | ⟨[], 0⟩, h | ⟨[], _ + 1⟩, h | ⟨_ :: _, _⟩, h => exact h
  | case4 => exact id
  | case5 => exact id

end Cleap.Bridge.M143Flat
