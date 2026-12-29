import Cleap.Bridge.M143Flat

/-!
# Cleap.Bridge.M154Named: a query that gives names to sums, as frees, guards and one sum (step M154)

doc/TASK-LEAN-AFTER-1201.md M154; doc/reports/REPORT-M154.md. Step M143's `flat` reads the `let`s of a result. A query can also name a sum before its guards, `let t := a + b; atom!(t ≤ hi) &> …`, and use the
name in them. Here every such name is replaced by what it stands for, in the guards and in the result, and the private numbers that are bound later come to the front:

`body ::= let x := free; body | let x := R; body | guard on numbers &> body | R`, with step M143's sums `R`.

* `plain`: the same query as private numbers, guards and one plain sum, or `none` if it isn't of this form.
* `plain_derives`: **the two have the same results**, at every input, defined or not.
* `At`, `plain_at`: and at the same private numbers, in the order in which the query binds them.
* `plain_of_flat`: **whatever `flat` makes readable, `plain` reads.**

The variables are positions, so a name that is used twice, or hides an earlier one, needs no care of its own. `Cleap.Tests.M154Tests` has queries with both.
-/

namespace Cleap.Bridge.M154Named

open Cleap.Source (Ctx Ty Tm Var Val Env Total Derives Le linVal)
open Cleap.Bridge.NegTable (Reaches)
open Cleap.Bridge.AbsRules (Atom)
open Cleap.Bridge.M143Flat (Sum Meaning flat read read_sound read_derives read_term var_iff)
open Cleap.Bridge.PairSound (num?_ofNat eq_ofNat_of_num?)
open Cleap.Bridge.AnyWitness (sumBody)

variable {Γ Δ : Ctx} {a : Ty}

/-! ## Sums in guards -/

/-- The same sum under one more private number. -/
def lift (d : Sum Γ) : Sum (.nat :: Γ) := ⟨d.vars.map .there, d.const⟩

/-- One more private number on both sides. -/
def under (σ : Meaning Γ Δ) : Meaning (.nat :: Γ) (.nat :: Δ)
  | .here => .var .here
  | .there x => lift (σ x)

/-- The terms `c · x` with each `x` replaced by its sum, and the constant that this leaves. -/
def expand (σ : Meaning Γ Δ) : List (Int × Var Δ .nat) → List (Int × Var Γ .nat) × Int
  | [] => ([], 0)
  | (c, x) :: ts => ((σ x).vars.map (c, ·) ++ (expand σ ts).1, c * (σ x).const + (expand σ ts).2)

theorem total?_lift {ρ : Env Γ} {u : Val .nat} : ∀ xs : List (Var Γ .nat), Sum.total? (.cons u ρ) (xs.map .there) = Sum.total? ρ xs
  | [] => rfl
  | x :: xs => by simp only [List.map_cons, Sum.total?, total?_lift xs]; rfl

theorem number?_lift {ρ : Env Γ} {u : Val .nat} (d : Sum Γ) : (lift d).number? (.cons u ρ) = d.number? ρ := congrArg (Option.map _) (total?_lift d.vars)

theorem linVal_cons {ρ : Env Δ} {c : Int} {x : Var Δ .nat} {ts : List (Int × Var Δ .nat)} {s : Int} :
    linVal ρ ((c, x) :: ts) = some s ↔ ∃ (n : Nat) (r : Int), ρ.get x = .ofNat n ∧ linVal ρ ts = some r ∧ s = c * n + r := by
  rw [show linVal ρ ((c, x) :: ts) = (match (ρ.get x).num?, linVal ρ ts with | some n, some s => some (c * n + s) | _, _ => none) from rfl]
  constructor
  · intro h
    split at h
    · rename_i n r hn hr; cases h; exact ⟨n, r, eq_ofNat_of_num? hn, hr, rfl⟩
    · cases h
  · rintro ⟨n, r, hx, hr, rfl⟩
    rw [hx, num?_ofNat, hr]

theorem linVal_each {ρ : Env Γ} {c : Int} {ts : List (Int × Var Γ .nat)} : ∀ {xs : List (Var Γ .nat)} {s : Int},
    linVal ρ (xs.map (c, ·) ++ ts) = some s ↔ ∃ (n : Nat) (r : Int), Sum.total? ρ xs = some n ∧ linVal ρ ts = some r ∧ s = c * n + r
  | [], s => by simp [Sum.total?]
  | x :: xs, s => by
    rw [List.map_cons, List.cons_append, linVal_cons]
    constructor
    · rintro ⟨n, r, hx, hr, rfl⟩
      obtain ⟨m, r', hm, hr', rfl⟩ := linVal_each.mp hr
      refine ⟨n + m, r', ?_, hr', by rw [Int.natCast_add, Int.mul_add, Int.add_assoc]⟩
      unfold Sum.total?; rw [hx, num?_ofNat, hm]
    · rintro ⟨n, r, hn, hr, rfl⟩
      unfold Sum.total? at hn
      split at hn
      · rename_i i j hi hj; cases hn
        exact ⟨i, c * j + r, eq_ofNat_of_num? hi, linVal_each.mpr ⟨j, r, hj, hr, rfl⟩, by rw [Int.natCast_add, Int.mul_add, Int.add_assoc]⟩
      · cases hn

/-- What a variable of the query is, the sum gives. -/
def Tells (ρ : Env Γ) (ρ' : Env Δ) (σ : Meaning Γ Δ) : Prop := ∀ x n, ρ'.get x = .ofNat n → (σ x).number? ρ = some n
/-- What the sum gives, the variable of the query is. -/
def Gives (ρ : Env Γ) (ρ' : Env Δ) (σ : Meaning Γ Δ) : Prop := ∀ x n, (σ x).number? ρ = some n → ρ'.get x = .ofNat n

theorem Tells.under {ρ : Env Γ} {ρ' : Env Δ} {σ : Meaning Γ Δ} (h : Tells ρ ρ' σ) (u : Val .nat) : Tells (.cons u ρ) (.cons u ρ') (under σ)
  | .here, _, hx => var_iff.mpr hx
  | .there x, n, hx => (number?_lift _).trans (h x n hx)

theorem Gives.under {ρ : Env Γ} {ρ' : Env Δ} {σ : Meaning Γ Δ} (h : Gives ρ ρ' σ) (u : Val .nat) : Gives (.cons u ρ) (.cons u ρ') (under σ)
  | .here, _, hx => var_iff.mp hx
  | .there x, n, hx => h x n ((number?_lift _).symm.trans hx)

theorem Tells.expand {ρ : Env Γ} {ρ' : Env Δ} {σ : Meaning Γ Δ} (h : Tells ρ ρ' σ) : ∀ {ts : List (Int × Var Δ .nat)} {s : Int},
    linVal ρ' ts = some s → ∃ r, linVal ρ (expand σ ts).1 = some r ∧ r + (expand σ ts).2 = s
  | [], _, hs => ⟨0, rfl, Option.some.inj hs⟩
  | (c, x) :: ts, s, hs => by
    obtain ⟨n, r, hx, hr, rfl⟩ := linVal_cons.mp hs
    obtain ⟨r', hr', rfl⟩ := Tells.expand h hr
    obtain ⟨m, hm, rfl⟩ := Option.map_eq_some_iff.mp (h x n hx)
    exact ⟨_, linVal_each.mpr ⟨m, r', hm, hr', rfl⟩, by simp only [M154Named.expand]; rw [Int.natCast_add, Int.mul_add]; omega⟩

theorem Gives.expand {ρ : Env Γ} {ρ' : Env Δ} {σ : Meaning Γ Δ} (h : Gives ρ ρ' σ) : ∀ {ts : List (Int × Var Δ .nat)} {r : Int},
    linVal ρ (expand σ ts).1 = some r → linVal ρ' ts = some (r + (expand σ ts).2)
  | [], _, hr => by cases hr; rfl
  | (c, x) :: ts, _, hr => by
    obtain ⟨m, r', hm, hr', rfl⟩ := linVal_each.mp hr
    refine linVal_cons.mpr ⟨m + (σ x).const, _, h x _ (Option.map_eq_some_iff.mpr ⟨m, hm, rfl⟩), Gives.expand h hr', ?_⟩
    simp only [M154Named.expand]; rw [Int.natCast_add, Int.mul_add]; omega

/-- A guard with the names replaced. -/
def named (σ : Meaning Γ Δ) (c : Atom Δ) : Atom Γ := ⟨c.rel, (expand σ c.ts).1, c.k + (expand σ c.ts).2⟩

theorem Tells.holds {ρ : Env Γ} {ρ' : Env Δ} {σ : Meaning Γ Δ} (h : Tells ρ ρ' σ) {c : Atom Δ} (hc : c.Holds ρ') : (named σ c).Holds ρ := by
  obtain ⟨s, hs, ht⟩ := Derives.atom_one_iff.mp hc
  obtain ⟨r, hr, rfl⟩ := h.expand hs
  exact Derives.atom_one_iff.mpr ⟨r, hr, by rwa [show r + (named σ c).k = r + (M154Named.expand σ c.ts).2 + c.k by simp only [named]; omega]⟩

theorem Gives.holds {ρ : Env Γ} {ρ' : Env Δ} {σ : Meaning Γ Δ} (h : Gives ρ ρ' σ) {c : Atom Δ} (hc : (named σ c).Holds ρ) : c.Holds ρ' := by
  obtain ⟨r, hr, ht⟩ := Derives.atom_one_iff.mp hc
  exact Derives.atom_one_iff.mpr ⟨_, h.expand hr, by rwa [show r + (M154Named.expand σ c.ts).2 + c.k = r + (named σ c).k by simp only [named]; omega]⟩

/-! ## A guard behind the private numbers -/

/-- The guard under one more private number. -/
def liftAtom (c : Atom Γ) : Atom (.nat :: Γ) := ⟨c.rel, c.ts.map fun t => (t.1, .there t.2), c.k⟩

theorem holds_lift {ρ : Env Γ} {u : Val .nat} {c : Atom Γ} : (liftAtom c).Holds (.cons u ρ) ↔ c.Holds ρ := by
  have h : ∀ ts : List (Int × Var Γ .nat), linVal (.cons u ρ) (ts.map fun t => (t.1, .there t.2)) = linVal ρ ts := by
    intro ts
    induction ts with
    | nil => rfl
    | cons t ts ih => simp only [List.map_cons, linVal, ih]; rfl
  exact Derives.atom_one_iff.trans ((exists_congr fun s => by rw [show linVal _ (liftAtom c).ts = _ from h c.ts]; rfl).trans Derives.atom_one_iff.symm)

/-- `c &> e`, with the guard behind the private numbers that `e` binds first. -/
def guarded : {Γ : Ctx} → {a : Ty} → Atom Γ → Tm Γ a → Tm Γ a
  | _, _, c, .let_ (a := .nat) .free body => .let_ .free (guarded (liftAtom c) body)
  | _, _, c, e => .guard c.tm e

theorem guarded_derives {Γ : Ctx} {a : Ty} (c : Atom Γ) (e : Tm Γ a) : ∀ {ρ : Env Γ} {v : Val a}, Total v →
    (Derives ρ (guarded c e) v ↔ c.Holds ρ ∧ Derives ρ e v) := by
  fun_induction guarded c e with
  | case1 _ _ c body ih =>
    intro ρ v hv
    simp only [Derives.let_iff, ih hv, holds_lift]
    exact ⟨fun ⟨u, h1, h2, h3⟩ => ⟨h2, u, h1, h3⟩, fun ⟨h2, u, h1, h3⟩ => ⟨u, h1, h2, h3⟩⟩
  | case2 _ _ c e _ =>
    intro ρ v hv
    rw [Derives.guard_iff]
    exact ⟨fun h => h.resolve_left (by rintro rfl; cases hv), .inr⟩

theorem guarded_reaches {Γ : Ctx} {a : Ty} (c : Atom Γ) (e : Tm Γ a) : ∀ {us : List Nat} {ρ : Env Γ} {v : Val a}, Total v →
    Reaches us ρ (guarded c e) v → c.Holds ρ ∧ Reaches us ρ e v := by
  fun_induction guarded c e with
  | case1 _ _ c body ih =>
    intro us ρ v hv h
    cases us with
    | nil => exact (guarded_derives c (.let_ .free body) hv).mp h
    | cons u us => exact (ih hv h).imp_left holds_lift.mp
  | case2 _ _ c e hne =>
    intro us ρ v hv h
    cases us with
    | nil => exact (Derives.guard_iff.mp h).resolve_left (by rintro rfl; cases hv)
    | cons => exact h.elim

/-! ## The query without names -/

/-- **The same query as private numbers, guards and one plain sum.** `σ` says what each variable stands for. -/
def plain : {Δ : Ctx} → {a : Ty} → Tm Δ a → {Γ : Ctx} → Meaning Γ Δ → Option (Tm Γ a)
  | _, _, .let_ (a := .nat) .free body, _, σ => (plain body (under σ)).map (.let_ .free)
  | _, _, .let_ (a := .nat) e body, _, σ => match read e σ with
    | some d => plain body (Meaning.cons d σ)
    | none => none
  | _, _, .guard (.atom r ts k) e, _, σ => (plain e σ).map (guarded (named σ ⟨r, ts, k⟩))
  | _, .nat, e, _, σ => (read e σ).map Sum.term
  | _, _, _, _, _ => none

/-- A result of the query is one of the plain query. -/
theorem plain_of {Δ : Ctx} {a : Ty} (e : Tm Δ a) {Γ : Ctx} (σ : Meaning Γ Δ) : ∀ {e' : Tm Γ a} {ρ : Env Γ} {ρ' : Env Δ} {v : Val a}, plain e σ = some e' → Tells ρ ρ' σ →
    Total v → Derives ρ' e v → Derives ρ e' v := by
  fun_induction plain e σ with
  | case1 _ _ body σ ih =>
    intro e' ρ ρ' v h hσ hv hd
    obtain ⟨b, hb, rfl⟩ := Option.map_eq_some_iff.mp h
    obtain ⟨u, hu, hd⟩ := Derives.let_iff.mp hd
    exact Derives.let_iff.mpr ⟨u, .free, ih hb (hσ.under u) hv hd⟩
  | case2 _ _ e body hne σ d hr ih =>
    intro e' ρ ρ' v h hσ hv hd
    obtain ⟨u, hu, hd⟩ := Derives.let_iff.mp hd
    refine ih h (fun x n hx => ?_) hv hd
    cases x with
    | here =>
      cases (show u = .ofNat n from hx)
      obtain ⟨m, h1, h2⟩ := read_sound e σ ρ' d _ hr hσ (Total.ofNat n) hu
      rw [num?_ofNat] at h1; cases h1
      exact h2
    | there x => exact hσ x n hx
  | case3 => intro _ _ _ _ h; cases h
  | case4 _ _ r ts k e σ ih =>
    intro e' ρ ρ' v h hσ hv hd
    obtain ⟨b, hb, rfl⟩ := Option.map_eq_some_iff.mp h
    obtain ⟨hc, hd⟩ := (Derives.guard_iff.mp hd).resolve_left (by rintro rfl; cases hv)
    exact (guarded_derives _ b hv).mpr ⟨hσ.holds (c := ⟨r, ts, k⟩) hc, ih hb hσ hv hd⟩
  | case5 _ e σ =>
    intro e' ρ ρ' v h hσ hv hd
    obtain ⟨d, hr, rfl⟩ := Option.map_eq_some_iff.mp h
    obtain ⟨n, h1, h2⟩ := read_sound e σ ρ' d v hr hσ hv hd
    obtain ⟨w, h3, h4⟩ := read_derives d.term _ ρ d n (read_term d) (fun _ _ => var_iff.mp) h2
    exact SumFibre.num?_inj h3 h1 ▸ h4
  | case6 => intro _ _ _ _ h; cases h

/-! ## At given private numbers -/

/-- **The value at given private numbers**, in the order in which the query binds them. As `NegTable.Reaches`, but guards and named terms may stand between them. -/
def At : (us : List Nat) → {Γ : Ctx} → {a : Ty} → Env Γ → Tm Γ a → Val a → Prop
  | [], _, _, ρ, e, v => Derives ρ e v
  | u :: us, _, _, ρ, .let_ (a := .nat) .free body, v => At us (.cons (.ofNat u) ρ) body v
  | u :: us, _, _, ρ, .let_ e body, v => ∃ w, Derives ρ e w ∧ At (u :: us) (.cons w ρ) body v
  | u :: us, _, _, ρ, .guard c e, v => Derives ρ c .one ∧ At (u :: us) ρ e v
  | _ :: _, _, _, _, _, _ => False

theorem at_let {u : Nat} {us : List Nat} {Γ : Ctx} {a : Ty} {ρ : Env Γ} {e : Tm Γ .nat} {body : Tm (.nat :: Γ) a} {v : Val a} (hne : e = .free → False) {w : Val .nat}
    (hw : Derives ρ e w) (h : At (u :: us) (.cons w ρ) body v) : At (u :: us) ρ (.let_ e body) v := by
  rw [At.eq_3 _ _ _ _ _ _ _ _ _ fun _ _ h _ => hne (eq_of_heq h)]
  exact ⟨w, hw, h⟩

theorem At.derives {us : List Nat} {Γ : Ctx} {a : Ty} {ρ : Env Γ} {e : Tm Γ a} {v : Val a} : At us ρ e v → Derives ρ e v := by
  fun_induction At us ρ e v with
  | case1 => exact id
  | case2 _ _ _ _ _ _ _ ih => exact fun h => .let_ .free (ih h)
  | case3 _ _ _ _ _ _ _ _ _ _ ih => exact fun ⟨w, hw, h⟩ => .let_ hw (ih w h)
  | case4 _ _ _ _ _ _ _ _ ih => exact fun ⟨hc, h⟩ => .guard hc (ih h)
  | case5 => exact False.elim

/-- **A result of the plain query is one of the query, at the same private numbers.** -/
theorem at_of {Δ : Ctx} {a : Ty} (e : Tm Δ a) {Γ : Ctx} (σ : Meaning Γ Δ) : ∀ {us : List Nat} {e' : Tm Γ a} {ρ : Env Γ} {ρ' : Env Δ} {v : Val a}, plain e σ = some e' → Gives ρ ρ' σ →
    Total v → Reaches us ρ e' v → At us ρ' e v := by
  fun_induction plain e σ with
  | case1 _ _ body σ ih =>
    intro us e' ρ ρ' v h hσ hv hd
    obtain ⟨b, hb, rfl⟩ := Option.map_eq_some_iff.mp h
    cases us with
    | nil =>
      obtain ⟨u, hu, hd⟩ := Derives.let_iff.mp hd
      exact Derives.let_iff.mpr ⟨u, .free, (ih (us := []) hb (hσ.under u) hv hd).derives⟩
    | cons u us => exact ih hb (hσ.under _) hv hd
  | case2 _ _ e body hne σ d hr ih =>
    intro us e' ρ ρ' v h hσ hv hd
    -- As in step M143: a named sum without a value that the rest doesn't need is left undefined.
    obtain ⟨u, hu, hi⟩ : ∃ u, Derives ρ' e u ∧ ∀ m, d.number? ρ = some m → u = .ofNat m := by
      cases h1 : d.number? ρ with
      | none => exact ⟨.bot, .bot, nofun⟩
      | some m =>
        obtain ⟨u, h2, h3⟩ := read_derives e σ ρ' d m hr hσ h1
        exact ⟨u, h3, fun _ h => by cases h; exact eq_ofNat_of_num? h2⟩
    have := ih h (ρ' := .cons u ρ') (fun x m hx => match x with | .here => hi m hx | .there x => hσ x m hx) hv hd
    cases us with
    | nil => exact Derives.let_iff.mpr ⟨u, hu, this.derives⟩
    | cons w us => exact at_let hne hu this
  | case3 => intro _ _ _ _ _ h; cases h
  | case4 _ _ r ts k e σ ih =>
    intro us e' ρ ρ' v h hσ hv hd
    obtain ⟨b, hb, rfl⟩ := Option.map_eq_some_iff.mp h
    obtain ⟨hc, hd⟩ := guarded_reaches _ b hv hd
    have hc := hσ.holds (c := ⟨r, ts, k⟩) hc
    cases us with
    | nil => exact .guard hc (ih (us := []) hb hσ hv hd).derives
    | cons => exact ⟨hc, ih hb hσ hv hd⟩
  | case5 _ e σ =>
    intro us e' ρ ρ' v h hσ hv hd
    obtain ⟨d, hr, rfl⟩ := Option.map_eq_some_iff.mp h
    cases us with
    | cons => obtain ⟨_ | _, k⟩ := d <;> first | exact hd.elim | (cases k <;> exact hd.elim)
    | nil =>
      obtain ⟨n, h1, h2⟩ := read_sound d.term _ ρ d v (read_term d) (fun _ _ => var_iff.mpr) hv hd
      obtain ⟨w, h3, h4⟩ := read_derives e σ ρ' d n hr hσ h2
      cases SumFibre.num?_inj h3 h1
      unfold At
      exact h4
  | case6 => intro _ _ _ _ _ h; cases h

/-! ## The whole query -/

theorem tells_var (ρ : Env Γ) : Tells ρ ρ Sum.var := fun _ _ => var_iff.mpr
theorem gives_var (ρ : Env Γ) : Gives ρ ρ Sum.var := fun _ _ => var_iff.mp

/-- **The same results.** -/
theorem plain_derives {e e' : Tm Γ a} (h : plain e Sum.var = some e') {ρ : Env Γ} {v : Val a} (hv : Total v) : Derives ρ e' v ↔ Derives ρ e v :=
  ⟨fun hd => (at_of e _ (us := []) h (gives_var ρ) hv hd).derives, plain_of e _ h (tells_var ρ) hv⟩

/-- **The same results at the same private numbers.** -/
theorem plain_at {e e' : Tm Γ a} (h : plain e Sum.var = some e') {us : List Nat} {ρ : Env Γ} {v : Val a} (hv : Total v) : Reaches us ρ e' v → At us ρ e v :=
  at_of e _ h (gives_var ρ) hv

/-! ## Nothing that step M143 reads is lost -/

/-- Whether a term is a sum doesn't depend on what its variables stand for. -/
theorem read_isSome {Γ Γ' : Ctx} {Δ : Ctx} {c : Ty} (e : Tm Δ c) (σ : Meaning Γ Δ) : ∀ σ' : Meaning Γ' Δ, (M143Flat.read e σ).isSome = true → (M143Flat.read e σ').isSome = true := by
  fun_induction M143Flat.read e σ with
  | case1 => exact fun _ _ => rfl
  | case2 => exact fun _ _ => rfl
  | case3 _ e σ ih =>
    intro σ' h
    rw [Option.isSome_map] at h
    rw [M143Flat.read, Option.isSome_map]
    exact ih σ' h
  | case4 _ e z σ d d' hz he ihe ihz =>
    intro σ' _
    obtain ⟨_, h1⟩ := Option.isSome_iff_exists.mp (ihe σ' (by rw [he]; rfl))
    obtain ⟨_, h2⟩ := Option.isSome_iff_exists.mp (ihz σ' (by rw [hz]; rfl))
    rw [M143Flat.read, h1, h2]; rfl
  | case5 => intro _ h; cases h
  | case6 _ _ e body σ d he ihe ihb =>
    intro σ' h
    obtain ⟨d', h1⟩ := Option.isSome_iff_exists.mp (ihe σ' (by rw [he]; rfl))
    rw [M143Flat.read, h1]
    exact ihb _ h
  | case7 => intro _ h; cases h
  | case8 => intro _ h; cases h

/-- A plain sum is read. -/
theorem read_of_sumView {Γ Δ : Ctx} {c : Ty} (e : Tm Δ c) : ∀ σ : Meaning Γ Δ, (SumFibre.sumView? e).isSome = true → (M143Flat.read e σ).isSome = true := by
  fun_induction SumFibre.sumView? e with
  | case1 => exact fun _ _ => rfl
  | case2 => exact fun _ _ => rfl
  | case3 _ e ih =>
    intro σ h
    rw [Option.isSome_map] at h
    rw [M143Flat.read, Option.isSome_map]
    exact ih σ h
  | case4 _ e z d d' hz he ihe ihz =>
    intro σ _
    obtain ⟨_, h1⟩ := Option.isSome_iff_exists.mp (ihe σ (by rw [he]; rfl))
    obtain ⟨_, h2⟩ := Option.isSome_iff_exists.mp (ihz σ (by rw [hz]; rfl))
    rw [M143Flat.read, h1, h2]; rfl
  | case5 => intro _ h; cases h
  | case6 => intro _ h; cases h

/-- Only a number is a sum. -/
theorem read_nat {Γ Δ : Ctx} {c : Ty} (e : Tm Δ c) (σ : Meaning Γ Δ) : (M143Flat.read e σ).isSome = true → c = .nat := by
  fun_induction M143Flat.read e σ with
  | case1 => exact fun _ => rfl
  | case2 => exact fun _ => rfl
  | case3 => exact fun _ => rfl
  | case4 => exact fun _ => rfl
  | case5 => intro h; cases h
  | case6 _ _ e body σ d he ihe ihb => exact ihb
  | case7 => intro h; cases h
  | case8 => intro h; cases h

/-- What step M143 reads as a result, `plain` reads as a query. -/
theorem plain_of_read {Δ : Ctx} {a : Ty} (e : Tm Δ a) {Γ : Ctx} (σ : Meaning Γ Δ) : (M143Flat.read e σ).isSome = true → (plain e σ).isSome = true := by
  fun_induction plain e σ with
  | case1 => intro h; rw [M143Flat.read] at h; cases h
  | case2 _ _ e body σ hne d hr ih =>
    intro h
    rw [M143Flat.read, hr] at h
    exact ih h
  | case3 _ _ e body σ hne hr =>
    intro h
    rw [M143Flat.read, hr] at h
    cases h
  | case4 => intro h; rw [M143Flat.read] at h <;> first | cases h | nofun
  | case5 => intro h; rw [Option.isSome_map]; exact h
  | case6 _ a e _ _ _ hne σ =>
    intro h
    obtain rfl := read_nat e σ h
    exact (hne e rfl HEq.rfl).elim

/-- **Whatever `flat` makes readable, `plain` reads.** -/
theorem plain_of_flat {Δ : Ctx} {a : Ty} (e : Tm Δ a) : ∀ {Γ : Ctx} (σ : Meaning Γ Δ), sumBody (flat e) = true → (plain e σ).isSome = true := by
  -- A term that is no sum of step M143 is no plain sum either.
  have leaf : ∀ {Δ : Ctx} {a : Ty} (e : Tm Δ a) {Γ : Ctx} (σ : Meaning Γ Δ), WitnessLaw.isSum e = true → (plain e σ).isSome = true := by
    intro Δ a e Γ σ h
    cases a with
    | nat => exact plain_of_read e σ (read_of_sumView e σ h)
    | _ => cases h
  have front : ∀ {Δ : Ctx} {a : Ty} (e : Tm Δ a) {Γ : Ctx} (σ : Meaning Γ Δ), (∀ r k ts e', e = .guard (.atom r ts k) e' → False) → WitnessLaw.isSum (SumFibre.afterLead e) = true → (plain e σ).isSome = true := by
    intro Δ a e Γ σ hg h
    unfold SumFibre.afterLead at h
    split at h
    · exact (hg _ _ _ _ rfl).elim
    · exact leaf e σ h
  -- Under guards alone, and then under the unknowns before them.
  have lead : ∀ {Δ : Ctx} {a : Ty} (e : Tm Δ a) {Γ : Ctx} (σ : Meaning Γ Δ), WitnessLaw.isSum (SumFibre.afterLead (flat e)) = true → (plain e σ).isSome = true := by
    intro Δ a e
    fun_induction flat e with
    | case1 _ a body _ => intro _ _ h; cases a <;> cases h
    | case2 _ _ r ts k e ih =>
      intro _ σ h
      rw [plain, Option.isSome_map]
      exact ih σ h
    | case3 _ d e _ _ hd => intro _ σ _; exact plain_of_read e σ (read_isSome e Sum.var σ (by rw [hd]; rfl))
    | case4 _ e _ hg _ => exact fun σ => front e σ hg
    | case5 _ _ e _ hg _ => exact fun σ => front e σ hg
  have rest : ∀ {Δ : Ctx} {a : Ty} (e : Tm Δ a), (∀ body : Tm (.nat :: Δ) a, e = .let_ .free body → False) → sumBody e = true → WitnessLaw.isSum (SumFibre.afterLead e) = true := by
    intro Δ a e hne h
    unfold sumBody at h
    split at h
    · exact (hne _ rfl).elim
    · exact h
  fun_induction flat e with
  | case1 _ _ body ih =>
    intro _ σ h
    rw [plain, Option.isSome_map]
    exact ih _ h
  | case2 _ _ r ts k e _ => intro _ σ h; exact lead (.guard (.atom r ts k) e) σ h
  | case3 _ d e _ _ hd => intro _ σ _; exact plain_of_read e σ (read_isSome e Sum.var σ (by rw [hd]; rfl))
  | case4 _ e hf hg _ => exact fun σ h => front e σ hg (rest e hf h)
  | case5 _ _ e hf hg _ => exact fun σ h => front e σ hg (rest e hf h)

end Cleap.Bridge.M154Named
