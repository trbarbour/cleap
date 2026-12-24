import Cleap.Bridge.NegTable
import Cleap.Bridge.M5Fibre
import Cleap.Bridge.M7One
import Cleap.Bridge.M10Edges
import Cleap.Bridge.M9Cases
import Cleap.Bridge.M7Fixed
import Cleap.Bridge.M7Alts
import Cleap.Bridge.AbsCases

/-!
# Cleap.Bridge.ValRule: value exclusion by inversion (steps R3.3, R4.3)

doc/TASK-R3.md R3.3, Q7, A3; Fable's ruling 1 on R3 (P2). The first rule of scope *this value*
(`Scope.valueExcluded`): at `let y := free; guard c₁; …; guard cₙ; y`, a requested total output
`v` is excluded when some atom `cᵢ` is false with `v` for `y`.

**The inverse relation (Q7).** Substituting the output for the private variable is licensed only by
a lemma about every preimage. Until step R4 that lemma was "the result is the variable" (`resVar?`).
Since step R4.3 (S5-S7; Fable's ruling 1 on R4) the image reader `img?` reads the result through
the guard chain in the grammar `R ::= variable | zero | succ R` against the requested value, and
`img?_sound` proves what it reads for every environment deriving a total value: a successor at
zero, or a constant other than the value, is outside the image; a successor at a successor peels
one (U3's shift law); a variable holds the value. `pre?` reads it under the private binder: the
binder's preimage is a point, a public variable says nothing or puts the value outside. A constant
equal to the value says nothing (R3's T3: for `let y := free; guard (y = 0); 1` the value 1 is a
result, though the guard fails with 1 for `y`).

Restricted to one private binder at the top; anything else is refused by name in
`#logic_neg_table` (`readsImage`) when the table enables a value root.

* `valGuard`, `valGuard_excl` (R3's A3, R4's A2): the preimage is a point where a guard fails.
* `outImage`, `outImage_excl` (R4's A2): the value is outside the image (S6: a second reason, a
  second certificate).
* `SumFibre.coverOk` (step M5, X3): two private numbers whose sum is the result; a cover of the
  value's fibre by failing guards excludes it. `outImage` also reads a value below every such sum.
* `imgOne?` (step M7.1): where `img?` reads nothing, a sum that reads the one private number any number
  of times (`SumOne.oneRead?`): a point, or outside with the reason.
* `fixedAt?`, `valueClash` (step M7.1): with several private numbers of which the result reads one, the value
  fixes that one, and the guards clash with it in place.
* `alternatives` (step M7.3): a term with choices, one certificate for each line of `Alts.lines`.
* `guardsTree`, `valueTree` (step M9): a guard that pushes up two private numbers is shared out, and each way
  refuted. Their search has a budget, so the library's search is exact only where `ValRoot.findExact` says.
* `guardsClash` (step M7.2, X4): the guards have no common solution (`LeastPoint.clash?`). The one rule of
  this library with scope *no result*.
* `libVal`, `valRootSearch`: the rules as a library with roots `valueGuard`, `outsideImage`,
  `fibreCover` (scope
  *this value*) and its checker by root (no absence certificate: the scope is not *no result*).
* `libXV`, `libXVChecker` (step A4): the extended absence library beside it (`RuleLib.sum`), the
  library of `#logic_neg_table`; its checker is `TableChecker.ofRootSearch`, so search, listing and
  absence search cohere (Q8) and list one tree per root (Q9). Step R3's `libAV` (step A1's library
  beside it) was retired in step A5.
-/

namespace Cleap.Bridge.ValRule

open Cleap.Source (Ctx Ty Tm Var Val Env Total Derives Le)
open Cleap.Bridge.NEG4Absence (AbsRule atomFalse atomFalse_spec)
open Cleap.Bridge.NegTable (RuleLib RootSearch TableChecker Scope)
open Cleap.Bridge.LeastPoint (Step treeCheck treeCheck_excl tree? tree?_ok tree?_exact treeSettled valueTreeCheck
  valueTreeCheck_excl valueTree? valueTree?_ok valueTree?_exact valueTreeSettled)
open Cleap.Bridge.SumFibre (End Fibre FibRead Piece fibre? readTwo readTwo_empty cover? cover?_ok
  cover?_of_coverOk coverOk coverOk_excl)

/-- Whether some atom of the guard chain is false in `σ`. -/
def chainFalse {Δ : Ctx} {τ : Ty} (σ : Env Δ) : Tm Δ τ → Bool
  | .guard (.atom rel ts k) e => atomFalse σ rel ts k || chainFalse σ e
  | .guard _ e => chainFalse σ e
  | _ => false

/-- A false atom in the guard chain excludes every total value. -/
theorem chainFalse_excl {Δ : Ctx} {τ : Ty} {σ : Env Δ} :
    ∀ {t : Tm Δ τ} {v : Val τ}, chainFalse σ t = true → Total v → ¬ Derives σ t v := by
  intro t
  induction t with
  | guard c e _ ih =>
    intro v h hv hd
    cases c with
    | atom rel ts k =>
      simp only [chainFalse, Bool.or_eq_true] at h
      rcases h with h | h
      · exact (AbsRule.guardAtom (e := e) (atomFalse_spec h)).excl hv hd
      · rcases Derives.guard_iff.mp hd with rfl | ⟨_, he⟩
        · exact nomatch hv
        · exact ih h hv he
    | _ =>
      rcases Derives.guard_iff.mp hd with rfl | ⟨_, he⟩
      · exact nomatch hv
      · exact ih h hv he
  | _ => intro v h; simp [chainFalse] at h

/-- What the image rule learns about the private binder `y : b` from a requested output. -/
inductive Pre (b : Ty) where
  | outside
  | point (u : Val b)
  | any
  deriving DecidableEq, Repr

/-- What a `Pre` says about the binder's value. -/
def Pre.Holds {b : Ty} : Pre b → Val b → Prop
  | .outside, _ => False
  | .point u, w => w = u
  | .any, _ => True

/-- **Why a value is outside the image** (step M4.1, X2): every total result is at least `n`
(`below n`), the one total result is `w` (`only w`), or it is off the grid of the results (`grid`). It is the evidence a reply renders;
`img?_out` proves it. -/
inductive OutWhy : Ty → Type where
  | below (n : Nat) : OutWhy .nat
  | only {c : Ty} (w : Val c) : OutWhy c
  /-- Every total result is `least` more than a multiple of `step` (step M7.1). -/
  | grid (least step : Nat) : OutWhy .nat
  deriving DecidableEq

/-- Whether a value is one the bound admits. -/
def OutWhy.Admits : {c : Ty} → OutWhy c → Val c → Prop
  | _, .below n, w => ∃ k, w = Val.ofNat k ∧ n ≤ k
  | _, .only u, w => w = u
  | _, .grid l st, w => ∃ j, w = Val.ofNat (l + st * j)

/-- The bound one successor up. -/
def OutWhy.succ : OutWhy .nat → OutWhy .nat
  | .below n => .below (n + 1)
  | .only u => .only (.succ u)
  | .grid l st => .grid (l + 1) st

/-- The bound `n` successors up (an offset by the number `n`). -/
def OutWhy.plus : Nat → OutWhy .nat → OutWhy .nat
  | 0, o => o
  | n + 1, o => (OutWhy.plus n o).succ

theorem num_ofNat : ∀ k : Nat, (Val.ofNat k).num? = some k
  | 0 => rfl
  | k + 1 => by show Option.map (· + 1) _ = _; rw [num_ofNat k]; rfl

theorem ofNat_inj {a b : Nat} (h : Val.ofNat a = Val.ofNat b) : a = b := by
  have := congrArg Val.num? h
  rw [num_ofNat, num_ofNat] at this
  exact Option.some.inj this

theorem eq_ofNat_of_num : ∀ {w : Val .nat} {n : Nat}, w.num? = some n → w = Val.ofNat n := by
  intro w
  induction w using Cleap.Source.Val.nat_ind with
  | bot => intro n h; cases h
  | nzero => intro n h; cases h; rfl
  | succ u ih =>
    intro n h
    change Option.map (· + 1) u.num? = some n at h
    cases hu : u.num? with
    | none => rw [hu] at h; cases h
    | some m =>
      rw [hu] at h; cases h
      rw [ih hu]; rfl

theorem OutWhy.admits_succ : ∀ (o : OutWhy .nat) (w : Val .nat), o.succ.Admits (.succ w) ↔ o.Admits w
  | .below n, w => by
    show (∃ k, Val.succ w = Val.ofNat k ∧ n + 1 ≤ k) ↔ ∃ k, w = Val.ofNat k ∧ n ≤ k
    constructor
    · rintro ⟨k, hk, hn⟩
      cases k with
      | zero => cases hk
      | succ k => exact ⟨k, Cleap.Source.Val.succ.inj hk, Nat.le_of_succ_le_succ hn⟩
    · rintro ⟨k, rfl, hn⟩; exact ⟨k + 1, rfl, Nat.succ_le_succ hn⟩
  | .only u, w => ⟨Cleap.Source.Val.succ.inj, congrArg _⟩
  | .grid l st, w => by
    show (∃ j, Val.succ w = Val.ofNat (l + 1 + st * j)) ↔ ∃ j, w = Val.ofNat (l + st * j)
    constructor
    · rintro ⟨j, hj⟩
      rw [Nat.add_right_comm] at hj
      exact ⟨j, Cleap.Source.Val.succ.inj hj⟩
    · rintro ⟨j, rfl⟩
      exact ⟨j, by rw [Nat.add_right_comm]; rfl⟩

theorem OutWhy.admits_plus (o : OutWhy .nat) :
    ∀ (n a : Nat), (o.plus n).Admits (Val.ofNat (n + a)) ↔ o.Admits (Val.ofNat a)
  | 0, a => by rw [Nat.zero_add]; rfl
  | n + 1, a => by
    rw [Nat.add_right_comm n 1 a]
    exact (OutWhy.admits_succ (o.plus n) _).trans (OutWhy.admits_plus o n a)

/-- What the image reader learns in any context: nothing is a preimage (`outside`, with the
evidence why), anything may be (`any`), or the variable `x` holds the value `w` in every
environment deriving the output. -/
inductive ImgRes (Δ : Ctx) (c : Ty) where
  | outside (why : OutWhy c)
  | any
  | var {c' : Ty} (x : Var Δ c') (w : Val c')

/-- What an `ImgRes` says about an environment. -/
def ImgRes.Holds {Δ : Ctx} {c : Ty} (σ : Env Δ) : ImgRes Δ c → Prop
  | .outside _ => False
  | .any => True
  | .var x w => w = σ.get x

/-- A reading one successor up. -/
def ImgRes.succ {Δ : Ctx} : ImgRes Δ .nat → ImgRes Δ .nat
  | .outside o => .outside o.succ
  | r => r

/-- A reading `n` successors up. -/
def ImgRes.plus {Δ : Ctx} (n : Nat) : ImgRes Δ .nat → ImgRes Δ .nat
  | .outside o => .outside (o.plus n)
  | r => r

/-- **The public values the reader may use** (step M4.3, X7): `some` at a public variable, with
its value in the request's environment; `none` at the private binder. -/
abbrev Pub (Δ : Ctx) : Type := (c : Ty) → Var Δ c → Option (Val c)

/-- A lookup agrees with an environment. -/
def Pub.OK {Δ : Ctx} (σ : Env Δ) (pub : Pub Δ) : Prop :=
  ∀ (c : Ty) (x : Var Δ c) (w : Val c), pub c x = some w → σ.get x = w

/-- **The image reader** (S5, S7; steps M4.1, M4.3): the result read through its guards, in the
grammar `R ::= variable | zero | succ R | R + public variable`, against the requested value.
A successor at zero is outside; a constant, or a public variable, other than the value is outside;
a successor at a successor peels one (U3's shift law); the offset `R + x` by a public variable
holding the numeral `n` (`Tm.add R (var x)`, recursion on `R`) puts a numeral below `n` outside and
peels `n` from the others (X7: the offset law with a public `k`; its applicability, the base being
a public variable, is the lookup's `some`; its decision, at numerals, the rest). `Tm.addM` (the
mutant whose step drops the successor) and `y + y` (the base is the private binder) are not read.
`none` where the shape is not read. Structural on the term, so it reduces in the kernel. -/
def img? {Δ : Ctx} (pub : Pub Δ) : {c : Ty} → Tm Δ c → Val c → Option (ImgRes Δ c)
  | _, .guard _ e, v => img? pub e v
  | _, .var x, v => some (match pub _ x with
    | some w => if v = w then .any else .outside (.only w)
    | none => .var x v)
  | _, .nzero, v => some (if v = .nzero then .any else .outside (.only .nzero))
  | _, .succ e, .succ v => (img? pub e v).map ImgRes.succ
  | _, .succ _, .nzero => some (.outside (.below 1))
  | _, .recNat e₁ (.var x) (.succ (.var .here)), v =>
    match pub .nat x with
    | some w => match w.num?, v.num? with
      | some n, some m =>
        if m < n then some (.outside (.below n))
        else (img? pub e₁ (Val.ofNat (m - n))).map (ImgRes.plus n)
      | _, _ => none
    | none => none
  | _, _, _ => none

/-- The image reader reads no binder below the first. -/
theorem img?_let {Δ : Ctx} (pub : Pub Δ) {b c : Ty} (e : Tm Δ b) (t : Tm (b :: Δ) c) (v : Val c) :
    img? pub (.let_ e t) v = none := by
  unfold img?
  cases v <;> rfl

/-- **The evidence of `outside` is checked** (step M4.1, X2): the requested value violates the
bound, and every total value the term derives satisfies it. -/
theorem img?_out {Δ : Ctx} (pub : Pub Δ) {c : Ty} (t : Tm Δ c) (v : Val c) :
    ∀ (σ : Env Δ), pub.OK σ → ∀ (o : OutWhy c), img? pub t v = some (.outside o) →
      ¬ o.Admits v ∧ ∀ w, Total w → Derives σ t w → o.Admits w := by
  fun_induction img? pub t v with
  | case1 Δ pub c' g e v ih =>
    intro σ hp o h
    obtain ⟨h1, h2⟩ := ih σ hp o h
    refine ⟨h1, fun w hw hd => ?_⟩
    rcases Derives.guard_iff.mp hd with rfl | ⟨_, he⟩
    · exact nomatch hw
    · exact h2 w hw he
  | case2 Δ pub c' x v =>
    intro σ hp o h
    split at h
    · rename_i w hx
      split at h
      · cases h
      · rename_i hne
        cases h
        exact ⟨hne, fun w' hw hd => (hw.le_eq (Derives.var_iff.mp hd)).trans (hp _ x w hx)⟩
    · cases h
  | case3 Δ pub v =>
    intro σ hp o h
    split at h
    · cases h
    · rename_i hne
      cases h
      exact ⟨hne, fun w hw hd => hw.le_eq (Derives.nzero_iff.mp hd)⟩
  | case4 Δ pub e v ih =>
    intro σ hp o h
    cases hr : img? pub e v with
    | none => rw [hr] at h; cases h
    | some r =>
      rw [hr] at h
      cases r with
      | outside o' =>
        cases h
        obtain ⟨h1, h2⟩ := ih σ hp o' hr
        refine ⟨fun ha => h1 ((OutWhy.admits_succ o' v).mp ha), fun w hw hd => ?_⟩
        rcases Derives.succ_iff.mp hd with rfl | ⟨w', rfl, he⟩
        · exact nomatch hw
        · exact (OutWhy.admits_succ o' w').mpr (h2 w' (Total.succ_iff.mp hw) he)
      | any => cases h
      | var _ _ => cases h
  | case5 Δ pub e =>
    intro σ hp o h
    cases h
    refine ⟨fun ⟨k, hk, hn⟩ => ?_, fun w hw hd => ?_⟩
    · cases k with
      | zero => exact Nat.not_succ_le_zero 0 hn
      | succ k => cases hk
    · rcases Derives.succ_iff.mp hd with rfl | ⟨w', rfl, he⟩
      · exact nomatch hw
      · obtain ⟨k, rfl⟩ := (Total.succ_iff.mp hw).exists_ofNat
        exact ⟨k + 1, rfl, Nat.succ_le_succ (Nat.zero_le k)⟩
  | case6 Δ pub e₁ x v w hx n m hm hn hlt =>
    intro σ hp o h
    cases h
    refine ⟨fun ⟨k, hk, hk'⟩ => ?_, fun w' hw hd => ?_⟩
    · rw [eq_ofNat_of_num hm] at hk
      have := ofNat_inj hk
      subst this
      exact Nat.lt_irrefl _ (Nat.lt_of_lt_of_le hlt hk')
    · obtain ⟨a, b, -, hb, rfl⟩ := Cleap.Source.Recursion.add_total hd hw
      have e1 : Val.ofNat b = w :=
        ((Total.ofNat b).le_eq (Derives.var_iff.mp hb)).trans (hp _ x w hx)
      rw [eq_ofNat_of_num hn] at e1
      have := ofNat_inj e1
      subst this
      exact ⟨b + a, rfl, Nat.le_add_right b a⟩
  | case7 Δ pub e₁ x v w hx n m hm hn hlt ih =>
    intro σ hp o h
    cases hr : img? pub e₁ (Val.ofNat (m - n)) with
    | none => rw [hr] at h; cases h
    | some r =>
      rw [hr] at h
      cases r with
      | outside o' =>
        cases h
        obtain ⟨h1, h2⟩ := ih σ hp o' hr
        have hv : v = Val.ofNat (n + (m - n)) := by
          rw [eq_ofNat_of_num hm, Nat.add_sub_of_le (Nat.le_of_not_lt hlt)]
        refine ⟨fun ha => h1 ((OutWhy.admits_plus o' n (m - n)).mp (hv ▸ ha)), fun w' hw hd => ?_⟩
        obtain ⟨a, b, ha, hb, rfl⟩ := Cleap.Source.Recursion.add_total hd hw
        have e1 : Val.ofNat b = w :=
          ((Total.ofNat b).le_eq (Derives.var_iff.mp hb)).trans (hp _ x w hx)
        rw [eq_ofNat_of_num hn] at e1
        have := ofNat_inj e1
        subst this
        exact (OutWhy.admits_plus o' b a).mpr (h2 _ (Total.ofNat a) ha)
      | any => cases h
      | var _ _ => cases h
  | case8 => intro σ hp o h; cases h
  | case9 => intro σ hp o h; cases h
  | case10 => intro σ hp o h; cases h

/-- **A variable read by the image reader holds the value** at a total derived value. -/
theorem img?_var {Δ : Ctx} (pub : Pub Δ) {c : Ty} (t : Tm Δ c) (v : Val c) :
    ∀ (σ : Env Δ), pub.OK σ → ∀ {c' : Ty} (x : Var Δ c') (w : Val c'), img? pub t v = some (.var x w) →
      Total v → Derives σ t v → w = σ.get x := by
  fun_induction img? pub t v with
  | case1 Δ pub c' g e v ih =>
    intro σ hp _ x w h hv hd
    rcases Derives.guard_iff.mp hd with rfl | ⟨_, he⟩
    · exact nomatch hv
    · exact ih σ hp x w h hv he
  | case2 Δ pub c' y v =>
    intro σ _ _ x w h hv hd
    split at h
    · split at h <;> cases h
    · cases h; exact hv.le_eq (Derives.var_iff.mp hd)
  | case3 Δ pub v =>
    intro σ _ _ x w h
    split at h <;> cases h
  | case4 Δ pub e v ih =>
    intro σ hp _ x w h hv hd
    rcases Derives.succ_iff.mp hd with h0 | ⟨v', h', he⟩
    · cases h0
    · cases h'
      cases hr : img? pub e v with
      | none => rw [hr] at h; cases h
      | some r =>
        rw [hr] at h
        cases r with
        | outside _ => cases h
        | any => cases h
        | var _ _ => cases h; exact ih σ hp x w hr (Total.succ_iff.mp hv) he
  | case5 => intro σ _ _ x w h; cases h
  | case6 => intro σ _ _ x w h; cases h
  | case7 Δ pub e₁ y v w' hx n m hm hn hlt ih =>
    intro σ hp _ x w h hv hd
    obtain ⟨a, b, ha, hb, hab⟩ := Cleap.Source.Recursion.add_total hd hv
    have hb' : b = n := by
      have e1 := ((Total.ofNat b).le_eq (Derives.var_iff.mp hb)).trans (hp _ y w' hx)
      rw [eq_ofNat_of_num hn] at e1
      exact ofNat_inj e1
    have hma : m - n = a := by
      rw [eq_ofNat_of_num hm] at hab
      have := ofNat_inj hab
      rw [this, hb']
      exact Nat.add_sub_cancel_left n a
    cases hr : img? pub e₁ (Val.ofNat (m - n)) with
    | none => rw [hr] at h; cases h
    | some r =>
      rw [hr] at h
      cases r with
      | outside _ => cases h
      | any => cases h
      | var _ _ => cases h; exact ih σ hp x w hr (Total.ofNat _) (hma ▸ ha)
  | case8 => intro σ _ _ x w h; cases h
  | case9 => intro σ _ _ x w h; cases h
  | case10 => intro σ _ _ x w h; cases h

/-- **The image reader is sound**: at a total derived value, what it reads holds of the
environment (a derived value is below the variable's, and equal at a total value). -/
theorem img?_sound {Δ : Ctx} {σ : Env Δ} {pub : Pub Δ} (hp : pub.OK σ) {c : Ty} (t : Tm Δ c)
    {v : Val c} {r : ImgRes Δ c} (h : img? pub t v = some r) (hv : Total v) (hd : Derives σ t v) :
    r.Holds σ :=
  match r, h with
  | .outside o, h =>
    (img?_out pub t v σ hp o h).1 ((img?_out pub t v σ hp o h).2 v hv hd)
  | .any, _ => trivial
  | .var x w, h => img?_var pub t v σ hp x w h hv hd

/-- The public values of `ρ` under the private binder. -/
def pubOf {Γ : Ctx} {b : Ty} (ρ : Env Γ) : Pub (b :: Γ)
  | _, .here => none
  | _, .there x => some (ρ.get x)

theorem pubOf_ok {Γ : Ctx} {b : Ty} (ρ : Env Γ) (u : Val b) : (pubOf ρ).OK (Env.cons u ρ)
  | _, .here, _, h => nomatch h
  | _, .there _, _, h => Option.some.inj h

/-- The public values of a whole environment (a body with no private binder, step M4.2). -/
def pubAll {Γ : Ctx} (ρ : Env Γ) : Pub Γ := fun _ x => some (ρ.get x)

theorem pubAll_ok {Γ : Ctx} (ρ : Env Γ) : (pubAll ρ).OK ρ := fun _ _ _ h => Option.some.inj h

/-! ### One private number with a coefficient (step M7.1) -/

open Cleap.Bridge.SumOne (oneRead? oneRead?_point oneRead?_below oneRead?_offGrid) in
/-- **The second reading** (step M7.1, X1), for one private number: a sum that reads it any number of
times has one preimage or none. -/
def imgOne? {Γ : Ctx} (ρ : Env Γ) : {b c : Ty} → Tm (b :: Γ) c → Val c → Option (ImgRes (b :: Γ) c)
  | .nat, .nat, t, v =>
    match oneRead? ρ t v with
    | .unreadable => none
    | .below l => some (.outside (.below l))
    | .offGrid l st => some (.outside (.grid l st))
    | .point a => some (.var .here (Val.ofNat a))
  | _, _, _, _ => none

/-- **The image reader under one private binder**: step R4's reading, else the second. -/
def imgU? {Γ : Ctx} {b c : Ty} (ρ : Env Γ) (t : Tm (b :: Γ) c) (v : Val c) : Option (ImgRes (b :: Γ) c) :=
  match img? (pubOf ρ) t v with
  | some r => some r
  | none => imgOne? ρ t v

open Cleap.Bridge.SumOne (oneRead? oneRead?_point oneRead?_below oneRead?_offGrid) in
theorem imgOne?_out {Γ : Ctx} {ρ : Env Γ} {b c : Ty} {t : Tm (b :: Γ) c} {v : Val c} {o : OutWhy c}
    (h : imgOne? ρ t v = some (.outside o)) :
    ¬ o.Admits v ∧ ∀ (u : Val b) (w : Val c), Total w → Derives (.cons u ρ) t w → o.Admits w := by
  unfold imgOne? at h
  split at h
  · split at h
    · cases h
    · rename_i l hr
      cases h
      obtain ⟨h1, h2⟩ := oneRead?_below hr
      refine ⟨fun ⟨k, hk, hn⟩ => ?_, fun u w hw hd => ?_⟩
      · subst hk
        exact Nat.lt_irrefl _ (Nat.lt_of_lt_of_le (h1 k (num_ofNat k)) hn)
      · obtain ⟨m, hm, hl⟩ := h2 u w hw hd
        exact ⟨m, eq_ofNat_of_num hm, hl⟩
    · rename_i l st hr
      cases h
      obtain ⟨h1, h2⟩ := oneRead?_offGrid hr
      refine ⟨fun ⟨j, hj⟩ => ?_, fun u w hw hd => ?_⟩
      · subst hj
        exact h1 _ (num_ofNat _) j rfl
      · obtain ⟨j, hj⟩ := h2 u w hw hd
        exact ⟨j, eq_ofNat_of_num hj⟩
    · cases h
  · cases h

/-- **The evidence of `outside` is checked**, for both readings. -/
theorem imgU?_out {Γ : Ctx} {ρ : Env Γ} {b c : Ty} {t : Tm (b :: Γ) c} {v : Val c} {o : OutWhy c}
    (h : imgU? ρ t v = some (.outside o)) :
    ¬ o.Admits v ∧ ∀ (u : Val b) (w : Val c), Total w → Derives (.cons u ρ) t w → o.Admits w := by
  unfold imgU? at h
  split at h
  · rename_i r hr
    cases h
    exact ⟨(img?_out _ t v _ (pubOf_ok ρ .bot) o hr).1,
      fun u w hw hd => (img?_out _ t v _ (pubOf_ok ρ u) o hr).2 w hw hd⟩
  · exact imgOne?_out h

open Cleap.Bridge.SumOne (oneRead?_point) in
/-- **The reader is sound**: at a total derived value, what it reads holds of the environment. -/
theorem imgU?_sound {Γ : Ctx} {ρ : Env Γ} {b c : Ty} {u : Val b} {t : Tm (b :: Γ) c} {v : Val c}
    {r : ImgRes (b :: Γ) c} (h : imgU? ρ t v = some r) (hv : Total v) (hd : Derives (.cons u ρ) t v) :
    r.Holds (.cons u ρ) := by
  cases r with
  | outside o => exact (imgU?_out h).1 ((imgU?_out h).2 u v hv hd)
  | any => trivial
  | var x w =>
    unfold imgU? at h
    split at h
    · rename_i r hr
      cases h
      exact img?_sound (pubOf_ok ρ u) t hr hv hd
    · unfold imgOne? at h
      split at h
      · split at h
        · cases h
        · cases h
        · cases h
        · rename_i a hr
          cases h
          exact (oneRead?_point hr hv hd).symm
      · cases h

/-- The second reading reads no binder below the first either. -/
theorem imgU?_let {Γ : Ctx} (ρ : Env Γ) {b c d : Ty} (e : Tm (b :: Γ) d) (t : Tm (d :: b :: Γ) c) (v : Val c) :
    imgU? ρ (.let_ e t) v = none := by
  unfold imgU?
  rw [img?_let]
  unfold imgOne?
  cases b <;> cases c <;> rfl

/-- A variable of `b :: Γ` read at output `v`: the private binder gets the point `v`; a public
variable says nothing (`any`) where it holds `v`, and puts `v` outside otherwise (the reader
decides public variables itself since step M4.3; this case stays for a lookup that leaves one
open). -/
def varPre {Γ : Ctx} {b c : Ty} (ρ : Env Γ) : Var (b :: Γ) c → Val c → Pre b
  | .here, v => .point v
  | .there x, v => if v = ρ.get x then .any else .outside

/-- What a reading says about the private binder. -/
def ImgRes.pre {Γ : Ctx} {b c : Ty} (ρ : Env Γ) : ImgRes (b :: Γ) c → Pre b
  | .outside _ => .outside
  | .any => .any
  | .var x w => varPre ρ x w

/-- **The image rule's reading** of the body `t` under `let y := free`, at the value `v`. -/
def pre? {Γ : Ctx} {b c : Ty} (ρ : Env Γ) (t : Tm (b :: Γ) c) (v : Val c) : Option (Pre b) :=
  (imgU? ρ t v).map (ImgRes.pre ρ)

/-- **A2's core**: every preimage `u` of a total requested value satisfies what `pre?` reads. -/
theorem pre?_sound {Γ : Ctx} {b c : Ty} {ρ : Env Γ} {u : Val b} (t : Tm (b :: Γ) c) {v : Val c}
    {p : Pre b} (h : pre? ρ t v = some p) (hv : Total v) (hd : Derives (Env.cons u ρ) t v) :
    p.Holds u := by
  unfold pre? at h
  cases hr : imgU? ρ t v with
  | none => rw [hr] at h; cases h
  | some r =>
    rw [hr] at h
    cases h
    have hh := imgU?_sound hr hv hd
    cases r with
    | outside _ => exact hh
    | any => trivial
    | var x w =>
      cases x with
      | here => exact (hh : w = u).symm
      | there x =>
        have hw : w = ρ.get x := hh
        simp [ImgRes.pre, varPre, hw, Pre.Holds]

/-- Whether a variable is public under one private binder. -/
def isThere {Γ : Ctx} {b : Ty} : (c : Ty) → Var (b :: Γ) c → Bool
  | _, .here => false
  | _, .there _ => true

/-- The shape the image reader reads, whatever the value: a result in the grammar
`R ::= y | public variable | zero | succ R | R + public variable` behind guards (`isPub` says
which variables are public: the base of an offset must be one). -/
def resShape {Δ : Ctx} (isPub : (c : Ty) → Var Δ c → Bool) {c : Ty} : Tm Δ c → Bool
  | .guard _ e => resShape isPub e
  | .var _ => true
  | .nzero => true
  | .succ e => resShape isPub e
  | .recNat e₁ (.var x) (.succ (.var .here)) => isPub _ x && resShape isPub e₁
  | _ => false

/-- Whether the value rules read the body at all: `let y := free; guards; R` with `R` in the
grammar or (step M7.1) a sum that reads the number `y`, or (step M4.2) a body with no private binder in the grammar (`#logic_neg_table` refuses
value roots by name otherwise). -/
def readsImage {Γ : Ctx} {a : Ty} : Tm Γ a → Bool
  | .let_ (a := .nat) .free t => resShape isThere t || Cleap.Bridge.SumOne.readsOne t
  | .let_ .free t => resShape isThere t
  | e => resShape (fun _ _ => true) e


/-- Whether the fibre reader reads the body at all (step M5): `let a := free; let b := free; atoms; R`
with R a sum that reads each of a and b once. -/
def readsFibre {Γ : Ctx} {a : Ty} : Tm Γ a → Bool
  | .let_ (a := .nat) .free (.let_ (a := .nat) .free t) =>
    match Cleap.Bridge.SumFibre.sumView? (Cleap.Bridge.SumFibre.afterLead t) with
    | some d => decide ((Cleap.Bridge.SumFibre.aff d.ts).ca = 1) &&
        decide ((Cleap.Bridge.SumFibre.aff d.ts).cb = 1)
    | none => false
  | _ => false

/-- **The value guard** (Q7; generalised in step R4, S5/S6): `let y := free; guards; R`, where
the image reader fixes the preimage `y := u` of the requested value (`pre?` gives `point u`) and an
atom of the guards is false at `y := u`. For `R = y` this is step R3's rule. -/
def valGuard {Γ : Ctx} {a : Ty} (ρ : Env Γ) : Tm Γ a → Val a → Bool
  | .let_ .free t, v =>
    match pre? ρ t v with
    | some (.point u) => chainFalse (.cons u ρ) t
    | _ => false
  | _, _ => false

/-- **A3 of step R3, A2 of step R4**: the value guard excludes its (total) value. -/
theorem valGuard_excl {Γ : Ctx} {a : Ty} {ρ : Env Γ} {e : Tm Γ a} {v : Val a}
    (h : valGuard ρ e v = true) (hv : Total v) : ¬ Derives ρ e v := by
  intro hd
  unfold valGuard at h
  split at h
  · rename_i b t
    obtain ⟨w, -, hw⟩ := Derives.let_iff.mp hd
    split at h
    · rename_i u hp
      have hwu : w = u := pre?_sound t hp hv hw
      subst hwu
      exact chainFalse_excl h hv hw
    · cases h
  · cases h

/-- Whether a reading is `outside`. -/
def ImgRes.isOutside {Δ : Ctx} {c : Ty} : Option (ImgRes Δ c) → Bool
  | some (.outside _) => true
  | _ => false

theorem ImgRes.isOutside_iff {Δ : Ctx} {c : Ty} {r : Option (ImgRes Δ c)} :
    ImgRes.isOutside r = true ↔ ∃ o, r = some (.outside o) := by
  constructor
  · intro h
    match r, h with
    | some (.outside o), _ => exact ⟨o, rfl⟩
  · rintro ⟨o, rfl⟩; rfl

/-- Whether a reading of two private numbers says that there is no preimage. -/
def _root_.Cleap.Bridge.SumFibre.FibRead.isEmpty : FibRead → Bool
  | .empty _ => true
  | _ => false

/-! ### Several private numbers, one read by the result (step M7.1)

These are read only where the readers above read nothing, so the reasons of the rules never compete. -/

/-- What the third reader says of a value. -/
def fixedAt? {Γ : Ctx} {a : Ty} (ρ : Env Γ) (e : Tm Γ a) (v : Val a) : Cleap.Bridge.SumOne.OneRead :=
  match readTwo ρ e v with
  | .unreadable => (Cleap.Bridge.LeastPoint.fixed? ρ e v).2
  | _ => .unreadable

/-- Whether the third reader reads the body at all: two private numbers or more, and a sum that reads
exactly one of them. -/
def readsFixed {Γ : Ctx} {a : Ty} : Tm Γ a → Bool
  | .let_ (a := .nat) .free (.let_ (a := .nat) .free t) =>
    match Cleap.Bridge.LeastPoint.equation (fun _ => 0) 2 t with
    | some (cs, _) => match Cleap.Bridge.LeastPoint.single? cs with
      | some (_, c) => decide (0 < c)
      | none => false
    | none => false
  | _ => false

/-- **The one result of a body whose sum reads no private number** (step M7.3: a side of a choice may be a
constant), where the value is another number. -/
def constOut? {Γ : Ctx} (ρ : Env Γ) : {a : Ty} → Tm Γ a → Val a → Option (OutWhy a)
  | .nat, e, v => match Cleap.Bridge.LeastPoint.equation (Cleap.Bridge.SumFibre.numIx ρ) 0 e, v.num? with
    | some (cs, k), some n =>
      if cs.all (fun d => decide (d = 0)) = true ∧ k ≠ n then some (.only (.ofNat k.toNat)) else none
    | _, _ => none
  | _, _, _ => none

theorem constOut?_out {Γ : Ctx} {ρ : Env Γ} {a : Ty} {e : Tm Γ a} {v : Val a} {o : OutWhy a}
    (h : constOut? ρ e v = some o) (hv : Total v) :
    (Derives ρ e v → False) ∧ ∀ w, Total w → Derives ρ e w → o.Admits w := by
  cases a with
  | nat =>
    simp only [constOut?] at h
    split at h
    · rename_i cs k n he hn
      split at h
      · rename_i hc
        cases h
        have key : ∀ w, Total w → Derives ρ e w → w.num? = some k.toNat ∧ 0 ≤ k := fun w hw hd => by
          obtain ⟨y, m, -, -, -, hm, hk⟩ := Cleap.Bridge.LeastPoint.equation_sol
            (Cleap.Bridge.LeastPoint.Under.zero ρ) hw hd he
          rw [Cleap.Bridge.LeastPoint.dot_allZero hc.1] at hk
          exact ⟨by rw [hm]; congr 1; omega, by omega⟩
        refine ⟨fun hd => ?_, fun w hw hd => eq_ofNat_of_num (key w hw hd).1⟩
        obtain ⟨h1, h2⟩ := key v hv hd
        rw [hn] at h1; cases h1
        exact hc.2 (by omega)
      · cases h
    · cases h
  | _ => cases h

/-- The bound a value violates, where there is no preimage. -/
def fixedOut? {Γ : Ctx} (ρ : Env Γ) : {a : Ty} → Tm Γ a → Val a → Option (OutWhy a)
  | .nat, e, v => match fixedAt? ρ e v with
    | .below l => some (.below l)
    | .offGrid l st => some (.grid l st)
    | .point _ => none
    | .unreadable => match readTwo ρ e v with
      | .unreadable => constOut? ρ e v
      | _ => none
  | _, _, _ => none

theorem fixedAt?_eq {Γ : Ctx} {a : Ty} {ρ : Env Γ} {e : Tm Γ a} {v : Val a} {r : Cleap.Bridge.SumOne.OneRead}
    (h : fixedAt? ρ e v = r) (hr : r ≠ .unreadable) : (Cleap.Bridge.LeastPoint.fixed? ρ e v).2 = r := by
  unfold fixedAt? at h
  split at h
  · exact h
  · exact absurd h.symm hr

/-- **The evidence is checked**: the value violates the bound, and every result satisfies it. -/
theorem fixedOut?_out {Γ : Ctx} {ρ : Env Γ} {a : Ty} {e : Tm Γ a} {v : Val a} {o : OutWhy a}
    (h : fixedOut? ρ e v = some o) (hv : Total v) :
    (Derives ρ e v → False) ∧ ∀ w, Total w → Derives ρ e w → o.Admits w := by
  cases a with
  | nat =>
    simp only [fixedOut?] at h
    split at h
    · rename_i l hr
      cases h
      obtain ⟨h1, h2⟩ := Cleap.Bridge.LeastPoint.fixed?_below
        (Prod.ext rfl (fixedAt?_eq hr (by exact nofun)))
      refine ⟨fun hd => ?_, fun w hw hd => ?_⟩
      · obtain ⟨m, hm, hl⟩ := h2 v hv hd
        exact Nat.lt_irrefl _ (Nat.lt_of_lt_of_le (h1 m hm) hl)
      · obtain ⟨m, hm, hl⟩ := h2 w hw hd
        exact ⟨m, eq_ofNat_of_num hm, hl⟩
    · rename_i l st hr
      cases h
      obtain ⟨h1, h2⟩ := Cleap.Bridge.LeastPoint.fixed?_offGrid
        (Prod.ext rfl (fixedAt?_eq hr (by exact nofun)))
      refine ⟨fun hd => ?_, fun w hw hd => ?_⟩
      · obtain ⟨j, hj⟩ := h2 v hv hd
        exact h1 _ hj j rfl
      · obtain ⟨j, hj⟩ := h2 w hw hd
        exact ⟨j, eq_ofNat_of_num hj⟩
    · cases h
    · split at h
      · exact constOut?_out h hv
      · cases h
  | _ => cases h

/-- **The guards clash at the value** (step M7.1), where the readers of one unknown read nothing: the guard
that can't be met with the fixed number in place, and the numbers reached. -/
def valClash? {Γ : Ctx} {a : Ty} (ρ : Env Γ) : Tm Γ a → Val a → Option (Nat × List Nat)
  | .let_ .free t, v =>
    match imgU? ρ t v, readTwo ρ (.let_ .free t) v with
    | none, .unreadable => Cleap.Bridge.LeastPoint.clashAt? ρ (.let_ .free t) v
    | _, _ => none
  | _, _ => none

theorem valClash?_let {Γ : Ctx} {a b : Ty} (ρ : Env Γ) (t : Tm (b :: Γ) a) (v : Val a) :
    valClash? ρ (.let_ .free t) v = match imgU? ρ t v, readTwo ρ (.let_ .free t) v with
      | none, .unreadable => Cleap.Bridge.LeastPoint.clashAt? ρ (.let_ .free t) v
      | _, _ => none := rfl

theorem valClash?_excl {Γ : Ctx} {a : Ty} {ρ : Env Γ} {e : Tm Γ a} {v : Val a} {p : Nat × List Nat}
    (h : valClash? ρ e v = some p) (hv : Total v) : ¬ Derives ρ e v := by
  unfold valClash? at h
  split at h
  · split at h
    · exact Cleap.Bridge.LeastPoint.clashAt?_excl h hv
    · cases h
  · cases h

/-- A clash is found only at a value that fixes a number. -/
theorem valClash?_fixed {Γ : Ctx} {a : Ty} {ρ : Env Γ} {e : Tm Γ a} {v : Val a} {p : Nat × List Nat}
    (h : valClash? ρ e v = some p) : fixedOut? ρ e v = none := by
  unfold valClash? at h
  split at h
  · split at h
    · rename_i h2
      unfold Cleap.Bridge.LeastPoint.clashAt? at h
      split at h
      · rename_i hf
        cases a with
        | nat => simp only [fixedOut?, fixedAt?, h2, hf]
        | _ => rfl
      · cases h
    · cases h
  · cases h

/-- **Outside the image** (step R4, S5-S7; step M4.2, X4): `let y := free; guards; R` where the
image reader finds that no value of `y` gives the requested value: a successor at zero, a constant
or public variable other than the value, a value below a public offset, or (step M7.1) one off the grid
of a sum that reads `y` more than once, also where other private numbers are not read. Since step M4.2 also a
body with no private binder in the grammar (REPORT-R4 P1): a public variable other than the value
excludes it. Since step M5 also a sum of two private numbers, below its public part. -/
def outImage {Γ : Ctx} {a : Ty} (ρ : Env Γ) : Tm Γ a → Val a → Bool
  | .let_ .free t, v =>
    match imgU? ρ t v with
    | some r => ImgRes.isOutside (some r)
    | none => (readTwo ρ (.let_ .free t) v).isEmpty || (fixedOut? ρ (.let_ .free t) v).isSome
  | e, v => ImgRes.isOutside (img? (pubAll ρ) e v) || (constOut? ρ e v).isSome

/-- **A2 of step R4**: a value outside the image is excluded (when total). -/
theorem outImage_excl {Γ : Ctx} {a : Ty} {ρ : Env Γ} {e : Tm Γ a} {v : Val a}
    (h : outImage ρ e v = true) (hv : Total v) : ¬ Derives ρ e v := by
  intro hd
  unfold outImage at h
  split at h
  · rename_i b t
    split at h
    · rename_i r hr
      obtain ⟨w, -, hw⟩ := Derives.let_iff.mp hd
      obtain ⟨o, ho⟩ := ImgRes.isOutside_iff.mp h
      exact imgU?_sound (hr.trans ho) hv hw
    · rcases (Bool.or_eq_true _ _).mp h with h | h
      · cases hr : readTwo ρ (.let_ .free t) v with
        | empty m => exact (readTwo_empty hr hv).2 hd
        | unreadable => rw [hr] at h; cases h
        | line F => rw [hr] at h; cases h
      · obtain ⟨o, ho⟩ := Option.isSome_iff_exists.mp h
        exact (fixedOut?_out ho hv).1 hd
  · rcases (Bool.or_eq_true _ _).mp h with h | h
    · obtain ⟨o, ho⟩ := ImgRes.isOutside_iff.mp h
      exact img?_sound (pubAll_ok ρ) e ho hv hd
    · obtain ⟨o, ho⟩ := Option.isSome_iff_exists.mp h
      exact (constOut?_out ho hv).1 hd

/-! ## The reason of a value exclusion, as data (step M4.1, X2, X3)

A reply renders its content from the evidence: no preimage, with the checked bound on the image
(`OutWhy`, `img?_out`), or the one preimage with the first guard that fails at it, as the atom with
its environment's values. The kind is data (`Reason.kind`), so tests compare kinds, never text.
`reason` agrees with the two rules (`reason_noPreimage_iff`, `reason_preimageFails`,
`preimageFails_of_valGuard`): it reads the same reader. -/

/-- An atom `Σ cᵢ · xᵢ + k rel 0` at an environment: each coefficient with its variable's value
(`none` where the variable is not a total number). -/
structure AtomAt where
  rel : Cleap.Source.Rel
  terms : List (Int × Option Nat)
  /-- The operands in the source (step M5.5, X8): for each term, the position of its variable in the
  body's context, counted from the innermost binder. A message names them by position. -/
  ops : List Nat
  k : Int
  deriving DecidableEq, Repr

/-- The atom at `σ`. -/
def atomAt {Δ : Ctx} (σ : Env Δ) (rel : Cleap.Source.Rel) (ts : List (Int × Var Δ .nat)) (k : Int) :
    AtomAt :=
  ⟨rel, ts.map fun p => (p.1, (σ.get p.2).num?), ts.map fun p => Cleap.Bridge.SumFibre.vix p.2, k⟩

/-- The first false atom of the guard chain, with its position (counted from `i`). -/
def chainFail? {Δ : Ctx} {τ : Ty} (σ : Env Δ) : Tm Δ τ → Nat → Option (Nat × AtomAt)
  | .guard (.atom rel ts k) e, i =>
    if atomFalse σ rel ts k then some (i, atomAt σ rel ts k) else chainFail? σ e (i + 1)
  | .guard _ e, i => chainFail? σ e (i + 1)
  | _, _ => none

/-- **The first false atom is found exactly when some atom is false.** -/
theorem chainFail?_isSome {Δ : Ctx} {τ : Ty} (σ : Env Δ) (t : Tm Δ τ) (i : Nat) :
    (chainFail? σ t i).isSome = chainFalse σ t := by
  fun_induction chainFail? σ t i <;> simp_all [chainFalse]

/-- The kind of a reason (X3; step M5, X4): "no preimage", "the one preimage fails guard g", or
"every preimage fails", with the pieces of a cover. -/
inductive ReasonKind where
  | noPreimage
  | preimageFails
  | preimagesFail
  | valueClash
  deriving DecidableEq, Repr

/-- **A piece of a cover at an environment** (step M5, X3, X4): the parameters it holds, the unknowns
at its two ends (outermost binder first), its symbolic ends, and the failing guard with its atom
(the unknowns' values open: `none`). -/
structure PieceAt where
  lo : Int
  hi : Int
  unknowns : List (Int × Int)
  loE : End
  hiE : End
  guard : Nat
  atom : AtomAt
  deriving DecidableEq, Repr

/-- **The reason of a value exclusion** (X2, X3; step M5, X4). -/
inductive Reason where
  /-- No value of the private unknown gives the value: the bound on the image it violates. -/
  | noPreimage {c : Ty} (why : OutWhy c)
  /-- The one preimage `u` (every preimage is `u`: `pre?_sound`) fails guard `guard` (counted
  from 1 along the chain), the atom `atom` at the environment with `y := u`. -/
  | preimageFails {b : Ty} (u : Val b) (guard : Nat) (atom : AtomAt)
  /-- Every preimage (the parameters `lo` to `hi` of the fibre, `SumFibre.fibre?_represents`) fails a
  guard: the pieces of a checked cover. -/
  | preimagesFail (lo hi : Int) (pieces : List PieceAt)
  /-- The value fixes one private number, and the guards clash with it in place (step M7.1): the guard
  that can't be met, and the numbers reached, outermost first. -/
  | valueClash (guard : Nat) (reached : List Nat)
  deriving DecidableEq

/-- The kind of a reason, as data. -/
def Reason.kind : Reason → ReasonKind
  | .noPreimage _ => .noPreimage
  | .preimageFails .. => .preimageFails
  | .preimagesFail .. => .preimagesFail
  | .valueClash .. => .valueClash

/-- The one failing guard's position, if any (a cover names one for each piece). -/
def Reason.guard? : Reason → Option Nat
  | .preimagesFail .. => none
  | .noPreimage _ => none
  | .valueClash g _ => some g
  | .preimageFails _ g _ => some g

/-- A piece at an environment. -/
def pieceAt {Γ : Ctx} {a : Ty} (ρ : Env Γ) (F : Fibre) (n : Nat) (body : Tm (.nat :: .nat :: Γ) a)
    (p : Piece) : Option PieceAt :=
  (Cleap.Bridge.SumFibre.entry? (Cleap.Bridge.AbsRules.leadAtoms body) p.guard).map fun g =>
    { lo := p.lo.eval ρ n, hi := p.hi.eval ρ n,
      unknowns := F.maps.map fun m =>
        (m.1 * p.lo.eval ρ n + m.2.eval ρ n, m.1 * p.hi.eval ρ n + m.2.eval ρ n),
      loE := p.lo, hiE := p.hi, guard := p.guard,
      atom := atomAt (.cons .bot (.cons .bot ρ)) g.rel g.ts g.k }

/-- The reason over two private numbers (step M5, X4): no preimage, or the cover. -/
def reasonTwo {Γ : Ctx} {a : Ty} (ρ : Env Γ) (e : Tm Γ a) (v : Val a) : Option Reason :=
  match readTwo ρ e v with
  | .empty m => some (.noPreimage (.below m))
  | .line F => (cover? ρ e v).map fun ps =>
    .preimagesFail (F.lo.eval ρ (Cleap.Bridge.SumFibre.numOf v)) (F.hi.eval ρ (Cleap.Bridge.SumFibre.numOf v))
      (match e with
        | .let_ (a := .nat) .free (.let_ (a := .nat) .free body) =>
          ps.filterMap (pieceAt ρ F (Cleap.Bridge.SumFibre.numOf v) body)
        | _ => [])
  | .unreadable => none

/-- The reason where the value fixes one of several private numbers (step M7.1). -/
def reasonFixed {Γ : Ctx} {a : Ty} (ρ : Env Γ) (e : Tm Γ a) (v : Val a) : Option Reason :=
  match fixedOut? ρ e v with
  | some o => some (.noPreimage o)
  | none => (valClash? ρ e v).map fun p => .valueClash p.1 p.2

/-- The reason where the readers of one unknown read nothing: over two private numbers, else step M7.1's. -/
def reasonMany {Γ : Ctx} {a : Ty} (ρ : Env Γ) (e : Tm Γ a) (v : Val a) : Option Reason :=
  match readTwo ρ e v with
  | .unreadable => reasonFixed ρ e v
  | _ => reasonTwo ρ e v

/-- **The reason of a value exclusion**, read by the rules' own readers. -/
def reason {Γ : Ctx} {a : Ty} (ρ : Env Γ) : Tm Γ a → Val a → Option Reason
  | .let_ .free t, v =>
    match imgU? ρ t v with
    | some (.outside o) => some (.noPreimage o)
    | some r =>
      match r.pre ρ with
      | .point u => (chainFail? (.cons u ρ) t 1).map fun p => .preimageFails u p.1 p.2
      | _ => none
    | none => reasonMany ρ (.let_ .free t) v
  | e, v =>
    match img? (pubAll ρ) e v with
    | some (.outside o) => some (.noPreimage o)
    | _ => (constOut? ρ e v).map .noPreimage

/-- The text of a coefficient times a value (`?` where the value is not a total number). -/
def AtomAt.termText (p : Int × Option Nat) : String :=
  let v := match p.2 with
    | some n => toString n
    | none => "?"
  if p.1 = 1 then v else if p.1 = -1 then s!"-{v}" else s!"{p.1}*{v}"

/-- One side of an inequality: the terms and a constant, `0` for none. -/
def sideText (ts : List String) (k : Nat) : String :=
  match ts, k with
  | [], k => toString k
  | ts, 0 => " + ".intercalate ts
  | ts, k => s!"{" + ".intercalate ts} + {k}"

/-- **An atom as its source writes it** (step M5.5, X8): the terms with a negative coefficient moved to
the right, so `lo - y ≤ 0` reads `lo ≤ y`. `term` gives an operand's text from its position and value;
`none` where it has none. Moving a term over is exact on integers, so the two forms are the same
inequality; no natural subtraction is written. -/
def AtomAt.sides (a : AtomAt) (term : Nat → Option Nat → Option String) : Option String := do
  let ts ← (a.terms.zip a.ops).mapM fun ((c, v), i) => (term i v).map fun t => (c, t)
  let one (c : Nat) (t : String) := if c = 1 then t else s!"{c} * {t}"
  let l := ts.filterMap fun (c, t) => if 0 < c then some (one c.toNat t) else none
  let r := ts.filterMap fun (c, t) => if c < 0 then some (one (-c).toNat t) else none
  let rel := match a.rel with
    | .le => "≤"
    | .eq => "="
  pure s!"{sideText l a.k.toNat} {rel} {sideText r (-a.k).toNat}"

/-- The atom with its operands' names (by position, innermost first). -/
def AtomAt.source (names : List String) (a : AtomAt) : Option String := a.sides fun i _ => names[i]?

/-- The atom with its operands' values. -/
def AtomAt.values (a : AtomAt) : Option String := a.sides fun _ v => v.map toString

/-- **The text of an atom at an environment**: `Σ cᵢ · vᵢ + k rel 0`, with its sum. -/
def AtomAt.normalText (a : AtomAt) : String :=
  let ts := a.terms.map AtomAt.termText
  let body := match ts with
    | [] => "0"
    | t :: rest => rest.foldl (fun (acc s : String) =>
        if s.startsWith "-" then s!"{acc} - {s.drop 1}" else s!"{acc} + {s}") t
  let kTxt := if a.k > 0 then s!" + {a.k}" else if a.k < 0 then s!" - {a.k.natAbs}" else ""
  let rel := match a.rel with
    | .le => "≤"
    | .eq => "="
  let sum : Option Int := a.terms.foldr (fun p acc => match p.2, acc with
    | some n, some s => some (p.1 * n + s)
    | _, _ => none) (some 0)
  let sumTxt := match sum with
    | some s => s!" (the sum is {s + a.k})"
    | none => " (a variable is not a total number)"
  s!"{body}{kTxt} {rel} 0{sumTxt}"

/-- **The text of an atom in a reason** (step M5.5, X8): the source's inequality with its values, where
every operand has a name and a value; the normal form otherwise. -/
def AtomAt.render (names : List String) (a : AtomAt) : String :=
  match a.source names, a.values with
  | some s, some t => s!"{s} ({t})"
  | _, _ => a.normalText

/-- The text of a value below the image's bound `n`. -/
def textBelow (n : Nat) : String :=
  s!"no preimage: every result at this input is at least {n}"

/-- The text of a value other than the one result `w`. -/
def textOnly (w : String) : String :=
  s!"no preimage: the one result at this input is {w}"

/-- The text of a value off the grid of the results (step M7.1). -/
def textGrid (l st : Nat) : String :=
  s!"no preimage: every result at this input is {if l = 0 then "" else s!"{l} more than "}a multiple of {st}"

/-- The text of a preimage failing a guard. -/
def textFails (u : String) (g : Nat) (atom : String) : String :=
  s!"the one preimage {u} of the private unknown fails guard {g}: {atom} is false"

/-- A list of texts as `x and y`. -/
def andText : List String → String := " and ".intercalate

/-- The name of the requested value in a cover's ends: `v`, unless a public input has that name. -/
def valueName (names : List String) : String := if names.contains "v" then "value" else "v"

/-- The text of an end (X3), over the requested value and the public inputs' names. -/
def endText (names : List String) (e : End) : String :=
  let ts := (e.cv, valueName names) :: e.ts.map fun p => (p.1, names[p.2]?.getD s!"input {p.2}")
  let ts := ts.filter fun p => p.1 ≠ 0
  let one (c : Nat) (t : String) := if c = 1 then t else s!"{c} * {t}"
  let pos := ts.filterMap fun (c, t) => if 0 < c then some (one c.toNat t) else none
  let neg := ts.filterMap fun (c, t) => if c < 0 then some (one (-c).toNat t) else none
  let start := match pos with
    | [] => toString e.k
    | _ => " + ".intercalate pos
  let out := neg.foldl (fun acc t => s!"{acc} - {t}") start
  if pos.isEmpty then out
  else if e.k > 0 then s!"{out} + {e.k}" else if e.k < 0 then s!"{out} - {e.k.natAbs}" else out

/-- The text of a piece: the unknowns' ranges, the parameters' symbolic ends, and the guard in the
source's words. `names` are the body's operands, the two unknowns first (innermost first). -/
def PieceAt.render (names : List String) (p : PieceAt) : String :=
  let priv := (names.take p.unknowns.length).reverse
  let range (i : Nat) (r : Int × Int) : String :=
    let x := priv[i]?.getD s!"unknown {i + 1}"
    if r.1 = r.2 then s!"{x} = {r.1}" else s!"{x} from {r.1} to {r.2}"
  let pubs := names.drop p.unknowns.length
  let rs := p.unknowns.zipIdx.map fun (r, i) => range i r
  let g := (p.atom.source names).getD p.atom.normalText
  let first := priv[0]?.getD "unknown 1"
  s!"{andText rs}: guard {p.guard}, {g}, fails ({first} from {endText pubs p.loE} to {endText pubs p.hiE})"

/-- The text of a cover (step M5, X4). -/
def textCover (names : List String) (lo hi : Int) (ps : List PieceAt) : String :=
  let count := if hi = lo then "the one preimage fails" else s!"each of the {hi - lo + 1} preimages fails"
  let pubs := names.drop ((ps.head?.map (·.unknowns.length)).getD 0)
  s!"{count} a guard ({valueName pubs} is the value):" ++
    String.join (ps.map fun p => s!"\n  {p.render names}")

/-- The text of a clash at a value (step M7.1). -/
def textClash (names : List String) (g : Nat) (us : List Nat) : String :=
  let privs := (names.take us.length).reverse
  s!"the value fixes one private unknown, and with it guard {g} fails at {Cleap.Bridge.NegTable.numbersText privs us} and above, where the other guards allow nothing smaller"

/-- **The text of a reason** (X2, X3), from its evidence, with the operands' names (innermost first). `#logic_neg_show` renders the same
templates from the reason it reads by reduction. -/
def Reason.render (names : List String := []) : Reason → String
  | .noPreimage (.below n) => textBelow n
  | .noPreimage (.only w) => textOnly (Cleap.Bridge.NegTable.valText w)
  | .noPreimage (.grid l st) => textGrid l st
  | .preimageFails u g a => textFails (Cleap.Bridge.NegTable.valText u) g (a.render names)
  | .preimagesFail lo hi ps => textCover names lo hi ps
  | .valueClash g us => textClash names g us

open Cleap.Bridge.NegTable (OutcomeG Explained Request Inp NegQuery Table) in
/-- The reason of a value request's outcome, from its request (what `#logic_neg_show` reads). -/
def outcomeReason {Γ : Ctx} {a : Ty} {L : RuleLib} {ck : TableChecker L} {q : NegQuery Γ a}
    {tbl : Table L.Root} {req : Request q.body}
    (_ : OutcomeG q req.input (Explained ck q tbl req)) : Option Reason :=
  reason (Inp.env req.input) q.body req.v

theorem reasonTwo_noPreimage {Γ : Ctx} {a : Ty} (ρ : Env Γ) (e : Tm Γ a) (v : Val a) :
    (reasonTwo ρ e v).map Reason.kind = some .noPreimage ↔ (readTwo ρ e v).isEmpty = true := by
  unfold reasonTwo
  cases readTwo ρ e v with
  | unreadable => simp [FibRead.isEmpty]
  | empty m => simp [FibRead.isEmpty, Reason.kind]
  | line F => cases cover? ρ e v <;> simp [FibRead.isEmpty, Reason.kind]

/-- A cover is found only where the reader gives a fibre. -/
theorem cover?_line {Γ : Ctx} {a : Ty} {ρ : Env Γ} {e : Tm Γ a} {v : Val a} {ps : List Piece}
    (h : cover? ρ e v = some ps) : ∃ F, readTwo ρ e v = .line F := by
  unfold cover? at h
  split at h
  · split at h
    · rename_i F hF; exact ⟨F, hF⟩
    · cases h
  · cases h

theorem reasonTwo_preimagesFail {Γ : Ctx} {a : Ty} (ρ : Env Γ) (e : Tm Γ a) (v : Val a) :
    (reasonTwo ρ e v).map Reason.kind = some .preimagesFail ↔ (cover? ρ e v).isSome = true := by
  unfold reasonTwo
  cases hc : cover? ρ e v with
  | none => cases readTwo ρ e v <;> simp [Reason.kind]
  | some ps =>
    obtain ⟨F, hF⟩ := cover?_line hc
    simp [hF, Reason.kind]

theorem reasonTwo_ne {Γ : Ctx} {a : Ty} (ρ : Env Γ) (e : Tm Γ a) (v : Val a) :
    (reasonTwo ρ e v).map Reason.kind ≠ some .preimageFails := by
  unfold reasonTwo
  cases readTwo ρ e v with
  | line F => cases cover? ρ e v <;> simp [Reason.kind]
  | _ => simp [Reason.kind]

theorem fixedOut?_unreadable {Γ : Ctx} {a : Ty} {ρ : Env Γ} {e : Tm Γ a} {v : Val a}
    (h : (fixedOut? ρ e v).isSome = true) : readTwo ρ e v = .unreadable := by
  unfold fixedOut? at h
  split at h
  · unfold fixedAt? at h
    split at h
    · rename_i hr; split at hr
      · assumption
      · cases hr
    · rename_i hr; split at hr
      · assumption
      · cases hr
    · cases h
    · split at h
      · assumption
      · cases h
  · cases h

theorem reasonFixed_kinds {Γ : Ctx} {a : Ty} (ρ : Env Γ) (e : Tm Γ a) (v : Val a) :
    ((reasonFixed ρ e v).map Reason.kind = some .noPreimage ↔ (fixedOut? ρ e v).isSome = true) ∧
      ((reasonFixed ρ e v).map Reason.kind = some .valueClash ↔ (valClash? ρ e v).isSome = true) ∧
      (reasonFixed ρ e v).map Reason.kind ≠ some .preimageFails ∧
      (reasonFixed ρ e v).map Reason.kind ≠ some .preimagesFail := by
  unfold reasonFixed
  cases ho : fixedOut? ρ e v with
  | some o =>
    cases hc : valClash? ρ e v with
    | none => simp [Reason.kind]
    | some p => rw [valClash?_fixed hc] at ho; cases ho
  | none => cases valClash? ρ e v <;> simp [Reason.kind]

/-- What each kind of reason says, where the readers of one unknown read nothing. -/
theorem reasonMany_kinds {Γ : Ctx} {b a : Ty} {ρ : Env Γ} {t : Tm (b :: Γ) a} {v : Val a}
    (hi : imgU? ρ t v = none) :
    ((reasonMany ρ (.let_ .free t) v).map Reason.kind = some .noPreimage ↔
        ((readTwo ρ (.let_ .free t) v).isEmpty || (fixedOut? ρ (.let_ .free t) v).isSome) = true) ∧
      ((reasonMany ρ (.let_ .free t) v).map Reason.kind = some .valueClash ↔
        (valClash? ρ (.let_ .free t) v).isSome = true) ∧
      ((reasonMany ρ (.let_ .free t) v).map Reason.kind = some .preimagesFail ↔
        (cover? ρ (.let_ .free t) v).isSome = true) ∧
      (reasonMany ρ (.let_ .free t) v).map Reason.kind ≠ some .preimageFails := by
  have hcv : readTwo ρ (.let_ .free t) v = .unreadable → cover? ρ (.let_ .free t) v = none := by
    intro h
    cases hc : cover? ρ (.let_ .free t) v with
    | none => rfl
    | some ps => obtain ⟨F, hF⟩ := cover?_line hc; rw [h] at hF; cases hF
  have hread : readTwo ρ (.let_ .free t) v ≠ .unreadable →
      fixedOut? ρ (.let_ .free t) v = none ∧ valClash? ρ (.let_ .free t) v = none := by
    intro h
    constructor
    · cases ho : fixedOut? ρ (.let_ .free t) v with
      | none => rfl
      | some o => exact absurd (fixedOut?_unreadable (by rw [ho]; rfl)) h
    · rw [valClash?_let, hi]
      split
      · rename_i h2; exact absurd h2 h
      · rfl
  have h2 : ∀ r, readTwo ρ (.let_ .free t) v = r → r ≠ .unreadable →
      reasonMany ρ (.let_ .free t) v = reasonTwo ρ (.let_ .free t) v := by
    intro r hr hne
    unfold reasonMany
    split
    · rename_i h; exact absurd (hr.symm.trans h) hne
    · rfl
  cases hr : readTwo ρ (.let_ .free t) v with
  | unreadable =>
    have h1 : reasonMany ρ (.let_ .free t) v = reasonFixed ρ (.let_ .free t) v := by
      unfold reasonMany; rw [hr]
    obtain ⟨k1, k2, k3, k4⟩ := reasonFixed_kinds ρ (.let_ .free t) v
    rw [h1, hcv hr]
    refine ⟨?_, k2, ⟨fun h => absurd h k4, nofun⟩, k3⟩
    rw [k1]; simp [FibRead.isEmpty]
  | _ =>
    obtain ⟨h3, h4⟩ := hread (by rw [hr]; exact nofun)
    rw [h2 _ hr nofun, h3, h4, reasonTwo_noPreimage, reasonTwo_preimagesFail, hr]
    refine ⟨by simp, ⟨fun h => ?_, nofun⟩, Iff.rfl, reasonTwo_ne ρ _ v⟩
    exfalso
    revert h
    unfold reasonTwo
    rw [hr]
    cases cover? ρ (.let_ .free t) v <;> simp [Reason.kind]

/-- **Agreement with `outsideImage`**: the reason is "no preimage" exactly when that rule applies. -/
theorem reason_noPreimage_iff {Γ : Ctx} {a : Ty} (ρ : Env Γ) (e : Tm Γ a) (v : Val a) :
    (reason ρ e v).map Reason.kind = some .noPreimage ↔ outImage ρ e v = true := by
  unfold reason outImage
  split
  · rename_i b t
    cases hi : imgU? ρ t v with
    | none => exact (reasonMany_kinds hi).1
    | some r =>
      cases r with
      | outside o => simp [ImgRes.isOutside, Reason.kind]
      | any => simp [ImgRes.isOutside, ImgRes.pre]
      | var x w =>
        simp only [ImgRes.isOutside]
        split
        · cases chainFail? _ t 1 <;> simp [Reason.kind]
        · simp
  · cases img? (pubAll ρ) e v with
    | none => cases constOut? ρ e v <;> simp [ImgRes.isOutside, Reason.kind]
    | some r => cases r <;> cases constOut? ρ e v <;> simp [ImgRes.isOutside, Reason.kind]

/-- **Agreement with `valueGuard`**: a reason "the one preimage fails" is one where that rule applies,
and `outsideImage` does not. -/
theorem reason_preimageFails {Γ : Ctx} {a : Ty} (ρ : Env Γ) (e : Tm Γ a) (v : Val a)
    (h : (reason ρ e v).map Reason.kind = some .preimageFails) :
    valGuard ρ e v = true ∧ outImage ρ e v = false := by
  unfold reason at h
  unfold valGuard outImage
  split at h
  · rename_i b t
    simp only [pre?]
    cases hr : imgU? ρ t v with
    | none => rw [hr] at h; exact absurd h (reasonMany_kinds hr).2.2.2
    | some r =>
      rw [hr] at h
      cases r with
      | outside o => simp [Reason.kind] at h
      | any => simp [ImgRes.pre] at h
      | var x w =>
        simp only [Option.map, ImgRes.isOutside, and_true] at h ⊢
        cases hp : ImgRes.pre ρ (.var x w) with
        | point u =>
          simp only [hp] at h ⊢
          rw [← chainFail?_isSome _ t 1]
          cases hc : chainFail? (Env.cons u ρ) t 1 <;> simp_all
        | outside => simp [hp] at h
        | any => simp [hp] at h
  · split at h
    · simp [Reason.kind] at h
    · cases hc : constOut? ρ e v <;> simp [hc, Reason.kind] at h

/-- **Agreement with `valueGuard`, converse**: where the value guard applies and `outsideImage`
does not, the reason is "the one preimage fails". -/
theorem preimageFails_of_valGuard {Γ : Ctx} {a : Ty} (ρ : Env Γ) (e : Tm Γ a) (v : Val a)
    (h : valGuard ρ e v = true) (h' : outImage ρ e v = false) :
    (reason ρ e v).map Reason.kind = some .preimageFails := by
  unfold reason
  unfold valGuard outImage at *
  split
  · rename_i b t
    simp only [pre?] at h h'
    cases hr : imgU? ρ t v with
    | none => rw [hr] at h; cases h
    | some r =>
      rw [hr] at h h'
      cases r with
      | outside o => simp [ImgRes.isOutside] at h'
      | any => simp [ImgRes.pre] at h
      | var x w =>
        simp only [Option.map] at h ⊢
        cases hp : ImgRes.pre ρ (.var x w) with
        | point u =>
          simp only [hp] at h ⊢
          rw [← chainFail?_isSome _ t 1] at h
          cases hc : chainFail? (Env.cons u ρ) t 1 <;> simp_all [Reason.kind]
        | outside => simp [hp] at h
        | any => simp [hp] at h
  · rename_i hne
    split at h
    · exact absurd rfl (hne _ _)
    · cases h

/-- **Agreement with `fibreCover`** (step M5, X4): the reason is "every preimage fails" exactly when a
cover is found. -/
theorem reason_preimagesFail_iff {Γ : Ctx} {a : Ty} (ρ : Env Γ) (e : Tm Γ a) (v : Val a) :
    (reason ρ e v).map Reason.kind = some .preimagesFail ↔ (cover? ρ e v).isSome = true := by
  unfold reason
  split
  · rename_i b t
    cases hi : imgU? ρ t v with
    | none => exact (reasonMany_kinds hi).2.2.1
    | some r =>
      have hc : cover? ρ (.let_ .free t) v = none := by
        unfold cover?
        split
        · rename_i heq; cases heq; rw [imgU?_let] at hi; cases hi
        · rfl
      rw [hc]
      cases r with
      | outside o => simp [Reason.kind]
      | any => simp [ImgRes.pre]
      | var x w =>
        simp only
        split
        · cases chainFail? _ t 1 <;> simp [Reason.kind]
        · simp
  · rename_i hne
    have hc : cover? ρ e v = none := by
      unfold cover?
      split
      · exact absurd rfl (hne _ _)
      · rfl
    rw [hc]
    split
    · simp [Reason.kind]
    · cases constOut? ρ e v <;> simp [Reason.kind]

/-- **Agreement with `valueClash`** (step M7.1): the reason is that kind exactly when the rule applies. -/
theorem reason_valueClash_iff {Γ : Ctx} {a : Ty} (ρ : Env Γ) (e : Tm Γ a) (v : Val a) :
    (reason ρ e v).map Reason.kind = some .valueClash ↔ (valClash? ρ e v).isSome = true := by
  unfold reason
  split
  · rename_i b t
    cases hi : imgU? ρ t v with
    | none => exact (reasonMany_kinds hi).2.1
    | some r =>
      have hc : valClash? ρ (.let_ .free t) v = none := by
        rw [valClash?_let, hi]
      rw [hc]
      cases r with
      | outside o => simp [Reason.kind]
      | any => simp [ImgRes.pre]
      | var x w =>
        simp only
        split
        · cases chainFail? _ t 1 <;> simp [Reason.kind]
        · simp
  · rename_i hne
    have hc : valClash? ρ e v = none := by
      unfold valClash?
      split
      · exact absurd rfl (hne _ _)
      · rfl
    rw [hc]
    split
    · simp [Reason.kind]
    · cases constOut? ρ e v <;> simp [Reason.kind]

/-- The roots of the value library. -/
inductive ValRoot where
  | valueGuard
  | outsideImage
  | fibreCover
  | valueClash
  | guardsClash
  | alternatives
  deriving DecidableEq, Repr

/-- **The certificate of one line** of a term with choices (step M7.3, X9, X10): the certificates of a term
without choices, for the line's own guards and result. -/
inductive LineCert where
  | valueGuard
  | outsideImage
  | fibreCover (pieces : List Piece)
  | valueClash (guard : Nat) (reached : List Nat)
  | guardsClash (guard : Nat) (reached : List Nat)
  | guardsCycle (start : Nat) (edges : List Nat)
  | guardsTree (steps : List Step)
  | valueTree (steps : List Step)
  deriving DecidableEq, Repr

/-- The certificates of the value library. The decisions `valGuard` and `outImage` are the whole
proof of the first two; the third carries its cover (step M5, X3), checked by `SumFibre.coverOk`; the
last two name the guard that can't be met and the numbers reached, with the value's number in place
(`valueClash`, step M7.1) or for every value (`guardsClash`, step M7.2, X4). The check computes both again.
`guardsCycle` (step M8.2, D4) is for every value too: a vertex and the numbers of the edges of a closed walk of
positive weight among the guards that are differences, or become one (`Diff.guardEdges`, which the check builds).
`guardsTree` (step M9.2) is a tree of cases, as the list of its nodes (`LeastPoint.treeCheck`): a guard that pushes
up two private numbers is shared out, and each case refuted, for every value. `valueTree` (step M9.3) is one with
the value's equation beside the guards, so it is about that value only.
`alternatives` (step M7.3, X10) has one certificate for each alternative of a term with choices, in the
order of `Alts.lines`, which the check computes from the term. -/
inductive ValCert where
  | valueGuard
  | outsideImage
  | fibreCover (pieces : List Piece)
  | valueClash (guard : Nat) (reached : List Nat)
  | guardsClash (guard : Nat) (reached : List Nat)
  | guardsCycle (start : Nat) (edges : List Nat)
  | guardsTree (steps : List Step)
  | valueTree (steps : List Step)
  | alternatives (lines : List LineCert)
  deriving DecidableEq, Repr

/-- A line's certificate as one of the library. -/
def LineCert.cert : LineCert → ValCert
  | .valueGuard => .valueGuard
  | .outsideImage => .outsideImage
  | .fibreCover ps => .fibreCover ps
  | .valueClash g us => .valueClash g us
  | .guardsClash g us => .guardsClash g us
  | .guardsCycle b is => .guardsCycle b is
  | .guardsTree ss => .guardsTree ss
  | .valueTree ss => .valueTree ss

/-- A certificate of the library as a line's. -/
def ValCert.line? : ValCert → Option LineCert
  | .valueGuard => some .valueGuard
  | .outsideImage => some .outsideImage
  | .fibreCover ps => some (.fibreCover ps)
  | .valueClash g us => some (.valueClash g us)
  | .guardsClash g us => some (.guardsClash g us)
  | .guardsCycle b is => some (.guardsCycle b is)
  | .guardsTree ss => some (.guardsTree ss)
  | .valueTree ss => some (.valueTree ss)
  | .alternatives _ => none

theorem ValCert.line?_cert : ∀ {c : ValCert} {l : LineCert}, c.line? = some l → l.cert = c
  | .valueGuard, _, h | .outsideImage, _, h | .fibreCover _, _, h | .valueClash _ _, _, h
  | .guardsClash _ _, _, h | .guardsCycle _ _, _, h
  | .guardsTree _, _, h | .valueTree _, _, h => by cases h; rfl

/-- A certificate's root. -/
def ValCert.root : ValCert → ValRoot
  | .valueGuard => .valueGuard
  | .outsideImage => .outsideImage
  | .fibreCover _ => .fibreCover
  | .valueClash _ _ | .valueTree _ => .valueClash
  | .guardsClash _ _ | .guardsCycle _ _ | .guardsTree _ => .guardsClash
  | .alternatives _ => .alternatives

/-- A root's name. -/
def ValRoot.label : ValRoot → String
  | .valueGuard => "valueGuard"
  | .outsideImage => "outsideImage"
  | .fibreCover => "fibreCover"
  | .valueClash => "valueClash"
  | .guardsClash => "guardsClash"
  | .alternatives => "alternatives"

/-- A tree's text: how many nodes it has, and how many of them are leaves, each a case refuted. -/
def treeText (ss : List Step) : String :=
  let leaves := (ss.filter fun s => match s with | .split _ _ => false | _ => true).length
  s!"tree of {ss.length} nodes, {leaves} cases refuted"

/-- A certificate's text: its root, and for a cover the guard of each piece. -/
def ValCert.leafText : ValCert → String
  | .fibreCover ps => s!"fibreCover({", ".intercalate (ps.map fun p => s!"guard {p.guard}")})"
  | .valueClash g us => s!"valueClash(guard {g}, private numbers at least {", ".intercalate (us.map toString)})"
  | .guardsClash g us => s!"guardsClash(guard {g}, private numbers at least {", ".intercalate (us.map toString)})"
  | .guardsCycle _ is => s!"guardsClash(cycle of {is.length} differences)"
  | .guardsTree ss => s!"guardsClash({treeText ss})"
  | .valueTree ss => s!"valueClash({treeText ss})"
  | c => c.root.label

/-- A certificate's text; for alternatives, the text of each line's. -/
def ValCert.text : ValCert → String
  | .alternatives cs => s!"alternatives({", ".intercalate (cs.map fun c => c.cert.leafText)})"
  | c => c.leafText

/-- The check of a certificate without alternatives. -/
def ValCert.leaf {Γ : Ctx} {a : Ty} (ρ : Env Γ) (e : Tm Γ a) (v : Val a) : ValCert → Bool
  | .valueGuard => valGuard ρ e v
  | .outsideImage => outImage ρ e v
  | .fibreCover ps => coverOk ρ e v ps
  | .valueClash g us => Decidable.decide (valClash? ρ e v = some (g, us))
  | .guardsClash g us => Decidable.decide (Cleap.Bridge.LeastPoint.clash? ρ e = some (g, us))
  | .guardsCycle b is => Cleap.Bridge.Diff.cycleCheck ρ e b is
  | .guardsTree ss => treeCheck ρ e ss
  | .valueTree ss => valueTreeCheck ρ e v ss
  | .alternatives _ => false

theorem ValCert.leaf_excl {Γ : Ctx} {a : Ty} {ρ : Env Γ} {e : Tm Γ a} {v : Val a} :
    ∀ {c : ValCert}, c.leaf ρ e v = true → Total v → ¬ Derives ρ e v
  | .valueGuard, h, hv => valGuard_excl h hv
  | .outsideImage, h, hv => outImage_excl h hv
  | .fibreCover _, h, hv => coverOk_excl h hv
  | .valueClash _ _, h, hv => valClash?_excl (of_decide_eq_true h) hv
  | .guardsClash _ _, h, hv => Cleap.Bridge.LeastPoint.clash?_excl (of_decide_eq_true h) _ hv
  | .guardsCycle _ _, h, hv => Cleap.Bridge.Diff.cycleCheck_excl h _ hv
  | .guardsTree _, h, hv => treeCheck_excl h _ hv
  | .valueTree _, h, hv => valueTreeCheck_excl h hv
  | .alternatives _, h, _ => nomatch h

/-- **One certificate for each line** (X10), in order: a list with a line left out, or with one too many, is
refused. The lines are an argument, not part of the certificate. -/
def linesOk {Γ : Ctx} {a : Ty} (ρ : Env Γ) (v : Val a) : List (List Bool × Tm Γ a) → List LineCert → Bool
  | [], [] => true
  | p :: ps, c :: cs => c.cert.leaf ρ p.2 v && linesOk ρ v ps cs
  | _, _ => false

theorem linesOk_mem {Γ : Ctx} {a : Ty} {ρ : Env Γ} {v : Val a} :
    ∀ {ls : List (List Bool × Tm Γ a)} {cs : List LineCert}, linesOk ρ v ls cs = true →
      ∀ p ∈ ls, ∃ c ∈ cs, c.cert.leaf ρ p.2 v = true
  | [], _, _, _, hp => nomatch hp
  | _ :: _, [], h, _, _ => nomatch h
  | q :: _, c :: _, h, p, hp => by
    simp only [linesOk, Bool.and_eq_true] at h
    cases hp with
    | head => exact ⟨c, .head _, h.1⟩
    | tail _ hp =>
      obtain ⟨d, hd, hc⟩ := linesOk_mem h.2 p hp
      exact ⟨d, .tail _ hd, hc⟩

/-- **A certificate is as long as the list of lines.** -/
theorem linesOk_length {Γ : Ctx} {a : Ty} {ρ : Env Γ} {v : Val a} :
    ∀ {ls : List (List Bool × Tm Γ a)} {cs : List LineCert}, linesOk ρ v ls cs = true → cs.length = ls.length
  | [], [], _ => rfl
  | [], _ :: _, h | _ :: _, [], h => nomatch h
  | _ :: _, _ :: _, h => by
    simp only [linesOk, Bool.and_eq_true] at h
    exact congrArg (· + 1) (linesOk_length h.2)

/-- **A value is excluded where every alternative's line is** (H4, soundness). -/
theorem linesOk_excl {Γ : Ctx} {a : Ty} {ρ : Env Γ} {e : Tm Γ a} {v : Val a} {cs : List LineCert}
    (h : linesOk ρ v (Cleap.Bridge.Alts.lines e) cs = true) (hv : Total v) : ¬ Derives ρ e v := fun hd => by
  obtain ⟨p, hp, hd⟩ := (Cleap.Bridge.Alts.lines_iff e v).mp hd
  obtain ⟨c, _, hc⟩ := linesOk_mem h p hp
  exact ValCert.leaf_excl hc hv hd

/-- **H4**: a value is excluded exactly when it is on every line. -/
theorem lines_excluded_iff {Γ : Ctx} {a : Ty} {ρ : Env Γ} (e : Tm Γ a) (v : Val a) :
    ¬ Derives ρ e v ↔ ∀ p ∈ Cleap.Bridge.Alts.lines e, ¬ Derives ρ p.2 v := by
  rw [Cleap.Bridge.Alts.lines_iff]
  exact ⟨fun h p hp hd => h ⟨p, hp, hd⟩, fun h ⟨p, hp, hd⟩ => h p hp hd⟩

/-- A certificate's check. Alternatives are for a term with at least two. -/
def ValCert.decide {Γ : Ctx} {a : Ty} (ρ : Env Γ) (e : Tm Γ a) (v : Val a) : ValCert → Bool
  | .alternatives cs =>
    Decidable.decide (1 < (Cleap.Bridge.Alts.lines e).length) && linesOk ρ v (Cleap.Bridge.Alts.lines e) cs
  | c => c.leaf ρ e v

/-- Beside alternatives, the check is the one without choices. -/
theorem ValCert.decide_leaf {Γ : Ctx} {a : Ty} {ρ : Env Γ} {e : Tm Γ a} {v : Val a} {c : ValCert}
    (h : c.line?.isSome = true) : c.decide ρ e v = c.leaf ρ e v := by
  cases c <;> first | rfl | cases h

theorem ValCert.excl {Γ : Ctx} {a : Ty} {ρ : Env Γ} {e : Tm Γ a} {v : Val a} {c : ValCert}
    (h : c.decide ρ e v = true) (hv : Total v) : ¬ Derives ρ e v := by
  cases hl : c.line? with
  | some l =>
    rw [ValCert.decide_leaf (by rw [hl]; rfl)] at h
    exact ValCert.leaf_excl h hv
  | none =>
    cases c with
    | alternatives _ => exact linesOk_excl (Bool.and_eq_true_iff.mp h).2 hv
    | _ => cases hl

/-- The certificates of a line that read its guards only: they are about every value. -/
def LineCert.guards : LineCert → Bool
  | .guardsClash _ _ | .guardsCycle _ _ | .guardsTree _ => true
  | _ => false

/-- **The scope of a certificate**: a clash, a cycle or a tree of the guards is about every value, and so are
alternatives (step M8.1) where each line's certificate is one; the others are about one value. -/
def ValCert.scope : ValCert → Scope
  | .guardsClash _ _ | .guardsCycle _ _ | .guardsTree _ => .noResult
  | .alternatives cs => if cs.all LineCert.guards then .noResult else .valueExcluded
  | _ => .valueExcluded

theorem LineCert.guards_excl {Γ : Ctx} {a : Ty} {ρ : Env Γ} {e : Tm Γ a} {v : Val a} :
    ∀ {c : LineCert}, c.guards = true → c.cert.leaf ρ e v = true → Cleap.Bridge.AbsRules.Excl ρ e
  | .guardsClash _ _, _, h => Cleap.Bridge.LeastPoint.clash?_excl (of_decide_eq_true h)
  | .guardsCycle _ _, _, h => Cleap.Bridge.Diff.cycleCheck_excl h
  | .guardsTree _, _, h => treeCheck_excl h

theorem ValCert.scope_alternatives {cs : List LineCert} (h : (ValCert.alternatives cs).scope = .noResult) :
    cs.all LineCert.guards = true := by
  have h : (if cs.all LineCert.guards then Scope.noResult else Scope.valueExcluded) = .noResult := h
  split at h
  · assumption
  · cases h

/-- **H1**: a certificate of scope *no result* that checks excludes every total value. -/
theorem ValCert.noResult {Γ : Ctx} {a : Ty} {ρ : Env Γ} {e : Tm Γ a} {v : Val a} :
    ∀ {c : ValCert}, c.scope = .noResult → c.decide ρ e v = true → Cleap.Bridge.AbsRules.Excl ρ e
  | .guardsClash _ _, _, h => Cleap.Bridge.LeastPoint.clash?_excl (of_decide_eq_true h)
  | .guardsCycle _ _, _, h => Cleap.Bridge.Diff.cycleCheck_excl h
  | .guardsTree _, _, h => treeCheck_excl h
  | .alternatives cs, hs, h => by
    have hall := ValCert.scope_alternatives hs
    intro w hw hd
    obtain ⟨p, hp, hd⟩ := (Cleap.Bridge.Alts.lines_iff e w).mp hd
    obtain ⟨c, hc, hl⟩ := linesOk_mem (Bool.and_eq_true_iff.mp h).2 p hp
    exact LineCert.guards_excl (List.all_eq_true.mp hall c hc) hl w hw hd

/-- **The value library** (scope *this value*; `guardsClash`, and `alternatives` where each line's guards clash,
*no result*). -/
def libVal : RuleLib where
  Root := ValRoot
  Cert := ValCert
  root := ValCert.root
  roots c := [c.root]
  label := ValRoot.label
  text := ValCert.text
  scope := ValCert.scope
  Adm c ρ e v := c.decide ρ e v = true
  excl h hv := ValCert.excl h hv
  noResult hs h := ValCert.noResult hs h

/-- What the certificates of a root answer, for the inventory: *this value*, *no result*, or either. -/
def ValRoot.answers : ValRoot → List Scope
  | .guardsClash => [.noResult]
  | .alternatives => [.valueExcluded, .noResult]
  | _ => [.valueExcluded]

/-- A certificate's scope is one that its root answers. -/
theorem ValCert.scope_answers (c : ValCert) : c.scope ∈ c.root.answers := by
  cases c with
  | alternatives cs =>
    show (if cs.all LineCert.guards then Scope.noResult else Scope.valueExcluded) ∈ [Scope.valueExcluded, .noResult]
    split
    · exact .tail _ (.head _)
    · exact .head _
  | _ => exact .head _

/-- **The guards' own certificate** for a term without choices: a clash, else a cycle of differences, else a tree
of cases. -/
def guardsCert? {Γ : Ctx} {a : Ty} (ρ : Env Γ) (e : Tm Γ a) : Option LineCert :=
  match Cleap.Bridge.LeastPoint.clash? ρ e with
  | some p => some (.guardsClash p.1 p.2)
  | none => match Cleap.Bridge.Diff.cycle? ρ e with
    | some p => some (.guardsCycle p.1 p.2)
    | none => (tree? ρ e).map .guardsTree

theorem guardsCert?_ok {Γ : Ctx} {a : Ty} {ρ : Env Γ} {e : Tm Γ a} {c : LineCert} (h : guardsCert? ρ e = some c) :
    c.guards = true ∧ c.cert.root = .guardsClash ∧ ∀ v, c.cert.leaf ρ e v = true := by
  unfold guardsCert? at h
  split at h
  · rename_i p hp; cases h
    exact ⟨rfl, rfl, fun _ => decide_eq_true hp⟩
  · split at h
    · rename_i p hp; cases h
      exact ⟨rfl, rfl, fun _ => Cleap.Bridge.Diff.cycle?_ok hp⟩
    · obtain ⟨ss, hs, rfl⟩ := Option.map_eq_some_iff.mp h
      exact ⟨rfl, rfl, fun _ => tree?_ok hs⟩

/-- **Where the guards' search is exact** (step M9, D6): where the search by cases is settled and finds nothing, no
certificate about every value checks. -/
theorem guardsCert?_exact {Γ : Ctx} {a : Ty} {ρ : Env Γ} {e : Tm Γ a} {v : Val a} (hs : treeSettled ρ e = true)
    (h0 : guardsCert? ρ e = none) : ∀ {c : LineCert}, c.guards = true → c.cert.leaf ρ e v = false := by
  unfold guardsCert? at h0
  split at h0
  · cases h0
  · rename_i hc
    split at h0
    · cases h0
    · rename_i hd
      have ht := Option.map_eq_none_iff.mp h0
      intro c hg
      cases c with
      | guardsClash g us => exact decide_eq_false (by rw [hc]; exact nofun)
      | guardsCycle b is =>
        cases hl : Cleap.Bridge.Diff.cycleCheck ρ e b is with
        | false => exact hl
        | true =>
          have := Cleap.Bridge.Diff.cycle?_isSome hl
          rw [hd] at this; cases this
      | guardsTree ss => exact tree?_exact hs ht ss
      | _ => cases hg

/-- The search of a root without alternatives: the decision, or the cover found (`SumFibre.cover?`). -/
def ValRoot.leafFind {Γ : Ctx} {a : Ty} (ρ : Env Γ) (e : Tm Γ a) (v : Val a) : ValRoot → Option ValCert
  | .valueGuard => if valGuard ρ e v then some .valueGuard else none
  | .outsideImage => if outImage ρ e v then some .outsideImage else none
  | .fibreCover => (cover? ρ e v).map .fibreCover
  | .valueClash => match valClash? ρ e v with
    | some p => some (.valueClash p.1 p.2)
    | none => (valueTree? ρ e v).map .valueTree
  | .guardsClash => (guardsCert? ρ e).map LineCert.cert
  | .alternatives => none

theorem ValRoot.leafFind_sound {Γ : Ctx} {a : Ty} {ρ : Env Γ} {e : Tm Γ a} {v : Val a} :
    ∀ {r : ValRoot} {c : ValCert}, r.leafFind ρ e v = some c → c.root = r ∧ c.leaf ρ e v = true
  | .valueGuard, c, h => by
    change (if valGuard ρ e v then some ValCert.valueGuard else none) = some c at h
    split at h
    · rename_i hg; cases h; exact ⟨rfl, hg⟩
    · cases h
  | .outsideImage, c, h => by
    change (if outImage ρ e v then some ValCert.outsideImage else none) = some c at h
    split at h
    · rename_i hg; cases h; exact ⟨rfl, hg⟩
    · cases h
  | .fibreCover, c, h => by
    change (cover? ρ e v).map ValCert.fibreCover = some c at h
    obtain ⟨ps, hp, rfl⟩ := Option.map_eq_some_iff.mp h
    exact ⟨rfl, cover?_ok hp⟩
  | .valueClash, c, h => by
    change (match valClash? ρ e v with
      | some p => some (ValCert.valueClash p.1 p.2)
      | none => (valueTree? ρ e v).map ValCert.valueTree) = some c at h
    split at h
    · rename_i p hp; cases h; exact ⟨rfl, decide_eq_true hp⟩
    · obtain ⟨ss, hs, rfl⟩ := Option.map_eq_some_iff.mp h
      exact ⟨rfl, valueTree?_ok hs⟩
  | .guardsClash, c, h => by
    change (guardsCert? ρ e).map LineCert.cert = some c at h
    obtain ⟨l, hl, rfl⟩ := Option.map_eq_some_iff.mp h
    obtain ⟨-, h1, h2⟩ := guardsCert?_ok hl
    exact ⟨h1, h2 v⟩
  | .alternatives, _, h => nomatch h

/-- **Where a root's search is proved exact**: always, but for the two that share out what a guard lacks, which are
where that search is settled (step M9, D6). -/
def ValRoot.leafExact {Γ : Ctx} {a : Ty} (ρ : Env Γ) (e : Tm Γ a) (v : Val a) : ValRoot → Bool
  | .valueClash => valueTreeSettled ρ e v
  | .guardsClash => treeSettled ρ e
  | _ => true

/-- **The search is exact there**: where it finds nothing, no certificate of the root checks (for a cover,
`SumFibre.cover?_of_coverOk`). -/
theorem ValRoot.leafFind_exact {Γ : Ctx} {a : Ty} {ρ : Env Γ} {e : Tm Γ a} {v : Val a} {r : ValRoot}
    (hx : r.leafExact ρ e v = true) (h0 : r.leafFind ρ e v = none) :
    ∀ {c : ValCert}, c.root = r → c.leaf ρ e v = false := by
  intro c hr
  subst hr
  cases c with
  | valueGuard =>
    change (if valGuard ρ e v then some ValCert.valueGuard else none) = none at h0
    split at h0
    · cases h0
    · rename_i h; exact Bool.eq_false_iff.mpr h
  | outsideImage =>
    change (if outImage ρ e v then some ValCert.outsideImage else none) = none at h0
    split at h0
    · cases h0
    · rename_i h; exact Bool.eq_false_iff.mpr h
  | fibreCover ps =>
    have h0 : cover? ρ e v = none := Option.map_eq_none_iff.mp h0
    cases hc : coverOk ρ e v ps with
    | false => exact hc
    | true =>
      obtain ⟨ps', hp⟩ := cover?_of_coverOk hc
      rw [h0] at hp; cases hp
  | valueClash g us =>
    change (match valClash? ρ e v with
      | some p => some (ValCert.valueClash p.1 p.2)
      | none => (valueTree? ρ e v).map ValCert.valueTree) = none at h0
    split at h0
    · cases h0
    · rename_i hc; exact decide_eq_false (by rw [hc]; exact nofun)
  | valueTree ss =>
    change (match valClash? ρ e v with
      | some p => some (ValCert.valueClash p.1 p.2)
      | none => (valueTree? ρ e v).map ValCert.valueTree) = none at h0
    split at h0
    · cases h0
    · exact valueTree?_exact hx (Option.map_eq_none_iff.mp h0) ss
  | guardsClash g us => exact guardsCert?_exact (v := v) (c := .guardsClash g us) hx (Option.map_eq_none_iff.mp h0) rfl
  | guardsCycle b is => exact guardsCert?_exact (v := v) (c := .guardsCycle b is) hx (Option.map_eq_none_iff.mp h0) rfl
  | guardsTree ss => exact guardsCert?_exact (v := v) (c := .guardsTree ss) hx (Option.map_eq_none_iff.mp h0) rfl
  | alternatives _ => rfl

/-- The roots that a line's search tries, in order. -/
def lineRoots : List ValRoot := [.valueGuard, .outsideImage, .fibreCover, .valueClash, .guardsClash]

/-- **A line's certificate**: the first that a root's search finds. -/
def lineCert? {Γ : Ctx} {a : Ty} (ρ : Env Γ) (e : Tm Γ a) (v : Val a) : Option LineCert :=
  lineRoots.findSome? fun r => (r.leafFind ρ e v).bind ValCert.line?

theorem lineCert?_sound {Γ : Ctx} {a : Ty} {ρ : Env Γ} {e : Tm Γ a} {v : Val a} {c : LineCert}
    (h : lineCert? ρ e v = some c) : c.cert.leaf ρ e v = true := by
  obtain ⟨r, -, hr⟩ := List.exists_of_findSome?_eq_some h
  obtain ⟨c', hc, hl⟩ := Option.bind_eq_some_iff.mp hr
  rw [ValCert.line?_cert hl]
  exact (ValRoot.leafFind_sound hc).2

/-- Where a line's search is exact: where each of its roots' is. -/
def lineExact {Γ : Ctx} {a : Ty} (ρ : Env Γ) (e : Tm Γ a) (v : Val a) : Bool :=
  lineRoots.all fun r => r.leafExact ρ e v

theorem lineCert?_exact {Γ : Ctx} {a : Ty} {ρ : Env Γ} {e : Tm Γ a} {v : Val a} (hx : lineExact ρ e v = true)
    (h0 : lineCert? ρ e v = none) (c : LineCert) : c.cert.leaf ρ e v = false := by
  have hm : c.cert.root ∈ lineRoots := by
    cases c <;> simp only [LineCert.cert, ValCert.root, lineRoots, List.mem_cons, true_or, or_true]
  refine ValRoot.leafFind_exact (List.all_eq_true.mp hx _ hm) ?_ rfl
  have h1 := List.findSome?_eq_none_iff.mp h0 _ hm
  cases hf : c.cert.root.leafFind ρ e v with
  | none => rfl
  | some c' =>
    rw [hf] at h1
    have hr := (ValRoot.leafFind_sound hf).1
    cases c' with
    | alternatives _ => cases c <;> cases hr
    | _ => cases h1

/-- **The certificates of all lines**, where each has one. -/
def linesCert? {Γ : Ctx} {a : Ty} (ρ : Env Γ) (v : Val a) : List (List Bool × Tm Γ a) → Option (List LineCert)
  | [] => some []
  | p :: ps =>
    match lineCert? ρ p.2 v, linesCert? ρ v ps with
    | some c, some cs => some (c :: cs)
    | _, _ => none

theorem linesCert?_ok {Γ : Ctx} {a : Ty} {ρ : Env Γ} {v : Val a} :
    ∀ {ls : List (List Bool × Tm Γ a)} {cs : List LineCert}, linesCert? ρ v ls = some cs → linesOk ρ v ls cs = true
  | [], cs, h => by cases h; rfl
  | p :: ps, cs, h => by
    unfold linesCert? at h
    split at h
    · rename_i hc hcs; cases h
      simp only [linesOk, Bool.and_eq_true]
      exact ⟨lineCert?_sound hc, linesCert?_ok hcs⟩
    · cases h

theorem linesCert?_complete {Γ : Ctx} {a : Ty} {ρ : Env Γ} {v : Val a} :
    ∀ {ls : List (List Bool × Tm Γ a)}, (∀ p ∈ ls, ∃ c, lineCert? ρ p.2 v = some c) →
      ∃ cs, linesCert? ρ v ls = some cs
  | [], _ => ⟨[], rfl⟩
  | p :: ps, h => by
    obtain ⟨c, hc⟩ := h p (.head _)
    obtain ⟨cs, hcs⟩ := linesCert?_complete fun q hq => h q (.tail _ hq)
    exact ⟨c :: cs, by simp only [linesCert?, hc, hcs]⟩

/-- **A line that no certificate excludes**: its search is exact and finds none. -/
def lineOpen {Γ : Ctx} {a : Ty} (ρ : Env Γ) (v : Val a) (p : List Bool × Tm Γ a) : Bool :=
  lineExact ρ p.2 v && (lineCert? ρ p.2 v).isNone

theorem linesOk_open {Γ : Ctx} {a : Ty} {ρ : Env Γ} {v : Val a} {ls : List (List Bool × Tm Γ a)}
    (h : ls.any (lineOpen ρ v) = true) (cs : List LineCert) : linesOk ρ v ls cs = false := by
  cases hc : linesOk ρ v ls cs with
  | false => rfl
  | true =>
    obtain ⟨p, hp, ho⟩ := List.any_eq_true.mp h
    obtain ⟨h1, h2⟩ := Bool.and_eq_true_iff.mp ho
    obtain ⟨c, -, hl⟩ := linesOk_mem hc p hp
    rw [lineCert?_exact h1 (Option.isNone_iff_eq_none.mp h2) c] at hl
    cases hl

/-- **The search of a root**; for alternatives, one certificate for each line. -/
def ValRoot.find {Γ : Ctx} {a : Ty} (ρ : Env Γ) (e : Tm Γ a) (v : Val a) : ValRoot → Option ValCert
  | .alternatives =>
    if 1 < (Cleap.Bridge.Alts.lines e).length then
      (linesCert? ρ v (Cleap.Bridge.Alts.lines e)).map .alternatives else none
  | r => r.leafFind ρ e v

theorem ValRoot.find_sound {Γ : Ctx} {a : Ty} {ρ : Env Γ} {e : Tm Γ a} {v : Val a} {r : ValRoot} {c : ValCert}
    (h : r.find ρ e v = some c) : c.root = r ∧ c.decide ρ e v = true := by
  have leaf : r.leafFind ρ e v = some c → c.root = r ∧ c.decide ρ e v = true := fun h => by
    obtain ⟨h1, h2⟩ := ValRoot.leafFind_sound h
    refine ⟨h1, ?_⟩
    cases c with
    | alternatives _ => cases h2
    | _ => exact h2
  cases r with
  | alternatives =>
    change (if 1 < (Cleap.Bridge.Alts.lines e).length then
      (linesCert? ρ v (Cleap.Bridge.Alts.lines e)).map ValCert.alternatives else none) = some c at h
    split at h
    · rename_i hl
      obtain ⟨cs, hcs, rfl⟩ := Option.map_eq_some_iff.mp h
      exact ⟨rfl, Bool.and_eq_true_iff.mpr ⟨decide_eq_true hl, linesCert?_ok hcs⟩⟩
    · cases h
  | _ => exact leaf h

/-- **Where a root's search is exact at an input** (step M9): where it finds a certificate; else where the search
without choices is, and for alternatives where one of the lines is open for certain. -/
def ValRoot.findExact {Γ : Ctx} {a : Ty} (ρ : Env Γ) (e : Tm Γ a) (v : Val a) (r : ValRoot) : Bool :=
  (r.find ρ e v).isSome || match r with
    | .alternatives => decide ((Cleap.Bridge.Alts.lines e).length ≤ 1) ||
        (Cleap.Bridge.Alts.lines e).any (lineOpen ρ v)
    | r => r.leafExact ρ e v

theorem ValRoot.find_exact {Γ : Ctx} {a : Ty} {ρ : Env Γ} {e : Tm Γ a} {v : Val a} {r : ValRoot}
    (hx : r.findExact ρ e v = true) (h0 : r.find ρ e v = none) (c : ValCert) (hr : c.root = r) :
    c.decide ρ e v = false := by
  have key : ∀ {l : LineCert}, c.line? = some l → r.leafExact ρ e v = true → r.leafFind ρ e v = none →
      c.decide ρ e v = false := fun hl h1 h2 => by
    rw [ValCert.decide_leaf (by rw [hl]; rfl)]
    exact ValRoot.leafFind_exact h1 h2 hr
  unfold ValRoot.findExact at hx
  rw [h0] at hx
  cases c with
  | alternatives cs =>
    subst hr
    show (Decidable.decide (1 < (Cleap.Bridge.Alts.lines e).length) &&
      linesOk ρ v (Cleap.Bridge.Alts.lines e) cs) = false
    rcases Bool.or_eq_true_iff.mp (show (Decidable.decide _ || List.any _ _) = true from hx) with h | h
    · rw [decide_eq_false (Nat.not_lt.mpr (of_decide_eq_true h))]; rfl
    · rw [linesOk_open h, Bool.and_false]
  | _ => subst hr; exact key rfl hx h0

/-- **The guards' certificates of all lines**, where each has one (step M8.1, D1). -/
def linesGuards? {Γ : Ctx} {a : Ty} (ρ : Env Γ) : List (List Bool × Tm Γ a) → Option (List LineCert)
  | [] => some []
  | p :: ps =>
    match guardsCert? ρ p.2, linesGuards? ρ ps with
    | some c, some cs => some (c :: cs)
    | _, _ => none

theorem linesGuards?_ok {Γ : Ctx} {a : Ty} {ρ : Env Γ} :
    ∀ {ls : List (List Bool × Tm Γ a)} {cs : List LineCert}, linesGuards? ρ ls = some cs →
      cs.all LineCert.guards = true ∧ ∀ v, linesOk ρ v ls cs = true
  | [], cs, h => by cases h; exact ⟨rfl, fun _ => rfl⟩
  | p :: ps, cs, h => by
    unfold linesGuards? at h
    split at h
    · rename_i hc hcs; cases h
      obtain ⟨h1, -, h2⟩ := guardsCert?_ok hc
      obtain ⟨h3, h4⟩ := linesGuards?_ok hcs
      simp only [List.all_cons, linesOk, Bool.and_eq_true]
      exact ⟨⟨h1, h3⟩, fun v => ⟨h2 v, h4 v⟩⟩
    · cases h

/-- A line whose guards no certificate refutes: their search is settled and finds none. -/
def guardsOpen {Γ : Ctx} {a : Ty} (ρ : Env Γ) (p : List Bool × Tm Γ a) : Bool :=
  treeSettled ρ p.2 && (guardsCert? ρ p.2).isNone

/-- **The absence search of a root**: the clash of the guards; for a term with choices, that of each
alternative (step M8.1). -/
def ValRoot.abs {Γ : Ctx} {a : Ty} (ρ : Env Γ) (e : Tm Γ a) : ValRoot → Option ValCert
  | .guardsClash => (guardsCert? ρ e).map LineCert.cert
  | .alternatives =>
    if 1 < (Cleap.Bridge.Alts.lines e).length then
      (linesGuards? ρ (Cleap.Bridge.Alts.lines e)).map .alternatives else none
  | _ => none

theorem LineCert.guards_scope : ∀ {c : LineCert}, c.guards = true → c.cert.scope = .noResult
  | .guardsClash _ _, _ | .guardsCycle _ _, _ | .guardsTree _, _ => rfl

theorem LineCert.decide_cert {Γ : Ctx} {a : Ty} {ρ : Env Γ} {e : Tm Γ a} {v : Val a} (c : LineCert) :
    c.cert.decide ρ e v = c.cert.leaf ρ e v := by cases c <;> rfl

theorem ValRoot.abs_sound {Γ : Ctx} {a : Ty} {ρ : Env Γ} {e : Tm Γ a} {c : ValCert} :
    ∀ {r : ValRoot}, r.abs ρ e = some c → c.root = r ∧ c.scope = .noResult ∧ ∀ v, c.decide ρ e v = true
  | .guardsClash, h => by
    obtain ⟨l, hl, rfl⟩ := Option.map_eq_some_iff.mp h
    obtain ⟨h1, h2, h3⟩ := guardsCert?_ok hl
    exact ⟨h2, l.guards_scope h1, fun v => l.decide_cert.trans (h3 v)⟩
  | .alternatives, h => by
    change (if 1 < (Cleap.Bridge.Alts.lines e).length then
      (linesGuards? ρ (Cleap.Bridge.Alts.lines e)).map ValCert.alternatives else none) = some c at h
    split at h
    · rename_i hl
      obtain ⟨cs, hcs, rfl⟩ := Option.map_eq_some_iff.mp h
      obtain ⟨h1, h2⟩ := linesGuards?_ok hcs
      exact ⟨rfl, ite_eq_left h1, fun v => Bool.and_eq_true_iff.mpr ⟨decide_eq_true hl, h2 v⟩⟩
    · cases h
  | .valueGuard, h | .outsideImage, h | .fibreCover, h | .valueClash, h => nomatch h

/-- Where the absence search of a root is exact at an input (step M9). -/
def ValRoot.absExact {Γ : Ctx} {a : Ty} (ρ : Env Γ) (e : Tm Γ a) (r : ValRoot) : Bool :=
  (r.abs ρ e).isSome || match r with
    | .guardsClash => treeSettled ρ e
    | .alternatives => decide ((Cleap.Bridge.Alts.lines e).length ≤ 1) ||
        (Cleap.Bridge.Alts.lines e).any (guardsOpen ρ)
    | _ => true

/-- **The absence search is exact there**: where it finds nothing, no certificate of scope *no result* checks. -/
theorem ValRoot.abs_exact {Γ : Ctx} {a : Ty} {ρ : Env Γ} {e : Tm Γ a} {v : Val a} {r : ValRoot}
    (hx : r.absExact ρ e = true) (h0 : r.abs ρ e = none) :
    ∀ c : ValCert, c.root = r → c.scope = .noResult → c.decide ρ e v = false := by
  intro c hr hs
  unfold ValRoot.absExact at hx
  rw [h0] at hx
  subst hr
  cases c with
  | guardsClash g us => exact guardsCert?_exact (v := v) (c := .guardsClash g us) hx (Option.map_eq_none_iff.mp h0) rfl
  | guardsCycle b is => exact guardsCert?_exact (v := v) (c := .guardsCycle b is) hx (Option.map_eq_none_iff.mp h0) rfl
  | guardsTree ss => exact guardsCert?_exact (v := v) (c := .guardsTree ss) hx (Option.map_eq_none_iff.mp h0) rfl
  | alternatives cs =>
    have hall : cs.all LineCert.guards = true := ValCert.scope_alternatives hs
    show (Decidable.decide (1 < (Cleap.Bridge.Alts.lines e).length) &&
      linesOk ρ v (Cleap.Bridge.Alts.lines e) cs) = false
    rcases Bool.or_eq_true_iff.mp (show (Decidable.decide _ || List.any _ _) = true from hx) with h | h
    · rw [decide_eq_false (Nat.not_lt.mpr (of_decide_eq_true h))]; rfl
    · cases hc : linesOk ρ v (Cleap.Bridge.Alts.lines e) cs with
      | false => rw [Bool.and_false]
      | true =>
        obtain ⟨p, hp, ho⟩ := List.any_eq_true.mp h
        obtain ⟨h1, h2⟩ := Bool.and_eq_true_iff.mp ho
        obtain ⟨c, hm, hl⟩ := linesOk_mem hc p hp
        rw [guardsCert?_exact h1 (Option.isNone_iff_eq_none.mp h2) (List.all_eq_true.mp hall c hm)] at hl
        cases hl
  | _ => cases hs

/-- **Its search by root**: an absence certificate comes from `guardsClash` and `alternatives`. Until step M9 it was
exact at every input; a guard shared out is searched for within a budget, so now it says where it is. -/
def valRootSearch : RootSearch libVal where
  name := "valRootSearch (value library; exact where no guard is shared out, or the shares were settled)"
  find r ρ e v := ValRoot.find ρ e v r
  find_sound h := ValRoot.find_sound h
  findExact r ρ e v := ValRoot.findExact ρ e v r
  find_exact hx h c hc hadm := by
    have hadm : c.decide _ _ _ = true := hadm
    rw [ValRoot.find_exact hx h c hc] at hadm; cases hadm
  abs r ρ e := ValRoot.abs ρ e r
  abs_sound h := ValRoot.abs_sound h
  absExact r ρ e := ValRoot.absExact ρ e r
  abs_exact hx h c hc hs hall := by
    have hadm : c.decide _ _ .bot = true := hall .bot
    rw [ValRoot.abs_exact hx h c hc hs] at hadm; cases hadm

/-! ## A4.3, A4.4: the value rules composed with the extended absence library (step A4, T3, T5)

`libXV` is the library of `#logic_neg_table` from step A4 on: the extended absence library (`libX`,
step A3) beside the value guard. Its checker is the sum of two searches by root: the extended
library's, directed by the enabled roots and value-free (`AbsCases.rsX`), and the value library's
(`valRootSearch`). The absence request reads only the first summand's absence search, so a
success about one value never answers a request about existence (T4). Step R3's compatibility
library (`libAV`, `libAVChecker`) was retired in step A5, its tests moved to `Cleap/Bridge/A5Tests.lean` (T4). -/

open Cleap.Bridge.AbsCases (libX rsX pairProposer Proposer) in
/-- **The library of `#logic_neg_table`** (step A4): the extended absence rules beside the value
guard. -/
abbrev libXV : RuleLib := libX.sum libVal

instance : DecidableEq libXV.Cert :=
  inferInstanceAs (DecidableEq (Cleap.Bridge.AbsCases.CertX ⊕ ValCert))
instance : DecidableEq libXV.Root :=
  inferInstanceAs (DecidableEq (Cleap.Bridge.AbsCases.RootX ⊕ ValRoot))
instance : Repr libXV.Cert := inferInstanceAs (Repr (Cleap.Bridge.AbsCases.CertX ⊕ ValCert))

/-- The value library's roots with certificates of scope *no result* (steps M7.2, M8.1). -/
theorem libVal_scope {c : libVal.Cert} (h : libVal.scope c = .noResult) :
    libVal.root c = ValRoot.guardsClash ∨ libVal.root c = ValRoot.alternatives :=
  match c, h with
  | .guardsClash _ _, _ | .guardsCycle _ _, _ | .guardsTree _, _ => .inl rfl
  | .alternatives _, _ => .inr rfl

/-! ## A5.1: the published inventory of `libXV` (Z1) -/

/-- Every root of the value library. -/
def ValRoot.all : List ValRoot := [.valueGuard, .outsideImage, .fibreCover, .valueClash, .guardsClash, .alternatives]

theorem ValRoot.mem_all (r : ValRoot) : r ∈ ValRoot.all := by cases r <;> decide

open Cleap.Bridge.NegTable (RuleRow) in
/-- A row of the value library: exact at every input unless it says otherwise (`ValRoot.findExact`). -/
def rowV (r : ValRoot) (ctor : Lean.Name) (demand evidence : String) : RuleRow ValRoot :=
  { root := r, ctor, applies := "the output, for one requested value", printed := r.label, demand,
    evidence, exact := Cleap.Bridge.AbsCases.ExactKind.always.text }

/-- Where the rules that share out what a guard lacks are exact (step M9). -/
def exactShared : String :=
  "at an input where no guard pushes up two private numbers, or the search by cases ends with an answer"

open Cleap.Bridge.NegTable (RuleRow) in
/-- **The value rules, by root** (Z1). -/
def rowsVal : ValRoot → List (RuleRow ValRoot)
  | .valueGuard => [rowV .valueGuard ``ValCert.valueGuard
      "the requested value is excluded by a guard on the output (`valGuard`)"
      "leaf: the guard on the output rejects this value; other values may be results"]
  | .outsideImage => [rowV .outsideImage ``ValCert.outsideImage
      "`let y := free; guards; R` where the image reader finds that no value of `y` gives the requested value (`pre?`: a successor at zero, or a constant or public variable other than the value)"
      "leaf: the value is outside the image of the result, so it is not an output"]
  | .fibreCover => [{ rowV .fibreCover ``ValCert.fibreCover
      "`let a := free; let b := free; guards; R` where R is a sum that reads each of a and b once, beside public numbers and a constant, and at most two pieces of the line of preimages, each failing one guard throughout, cover it (`coverOk`)"
      "leaf: every pair of numbers with that sum fails a guard, so the value is not an output" with
      printed := "fibreCover(guard, …)" }]
  | .valueClash => [{ rowV .valueClash ``ValCert.valueClash
      "two or more private numbers first, then guards, then a sum that reads exactly one of them: the value fixes it, and raising the others from zero reaches a guard that nothing can raise (`LeastPoint.clashAt?`)"
      "leaf: with that number every choice of the others fails a guard, so the value is not an output" with
      printed := "valueClash(guard, numbers)", exact := exactShared },
    { rowV .valueClash ``ValCert.valueTree
      "as for `guardsClash`'s tree, with the result at most and at least the value beside the guards; where the result is one private number, or one and a constant (`LeastPoint.valueTree?`)"
      "a tree of cases, each a guard shared out or a leaf refuted with the numbers reached; with the value's equation there is no solution, so the value is not an output; other values may be" with
      printed := "valueClash(tree of n nodes, m cases refuted)", exact := exactShared }]
  | .guardsClash => [{ rowV .guardsClash ``ValCert.guardsClash
      "private numbers first, then guards: raising from zero only what the guards that push up at most one unknown force up reaches a guard that nothing can raise (`LeastPoint.clash?`, in a fixed number of steps)"
      "leaf: every solution has at least the numbers reached, where that guard fails for good, so there is no output" with
      applies := "the guards together", printed := "guardsClash(guard, numbers)", exact := exactShared },
    { rowV .guardsClash ``ValCert.guardsCycle
      "private numbers first, then guards: those that are differences (`x + k ≤ y`, `k ≤ y`, `x ≤ k`), or become one when they are divided by the common factor of their coefficients (`2x + 2k ≤ 2y`), or with lower bounds for their other unknowns (`x + a + k ≤ y`), which are zero or what four rounds of raising give, contain a closed walk of positive weight, which a search of as many rounds as there are vertices finds wherever there is one (`Diff.cycle?`)"
      "leaf: round the cycle a private number, or zero, is at least itself and more, so there is no output" with
      applies := "the guards together", printed := "guardsClash(cycle of n differences)", exact := exactShared },
    { rowV .guardsClash ``ValCert.guardsTree
      "private numbers first, then guards: one that pushes up two unknowns lacks something at the numbers that must be reached; each way to share that between the two (at most 64) is refuted in turn, from the numbers it gives, by a guard that nothing can raise, a cycle, or by sharing out again (`LeastPoint.tree?`, at most 100 numbers tried); in a cycle, a guard that is no difference counts divided, and with the numbers reached in its case, or four rounds later, for its other unknowns"
      "a tree of cases: the check computes every way itself and asks for a refutation of each, in order; every solution is above one of them, so there is no output" with
      applies := "the guards together", printed := "guardsClash(tree of n nodes, m cases refuted)", exact := exactShared }]
  | .alternatives => [{ rowV .alternatives ``ValCert.alternatives
      "a term with choices: each of its alternatives (`Alts.lines`: the choices decided along a path, a shared choice once) is a guarded result without choices, and one of the other value rules applies to it; for *no result*, `guardsClash` to each"
      "one certificate for each alternative, in order: no alternative gives the value, so it is not an output; where each is a clash of the guards, there is no output" with
      printed := "alternatives(certificate, …)", exact := "at an input where it finds a certificate for each alternative, or one alternative has none for certain" }]

open Cleap.Bridge.NegTable (RuleRow) in
open Cleap.Bridge.AbsCases (RootX rowsX) in
/-- **The inventory of the library behind `#logic_neg_table`** (Z1): the extended library's rows in
the order of its roots, then the value rules'. -/
def inventoryXV : List (RuleRow libXV.Root) :=
  RootX.all.flatMap (fun r => (rowsX r).map (RuleRow.map Sum.inl)) ++
    ValRoot.all.flatMap (fun r => (rowsVal r).map (RuleRow.map Sum.inr))

/-- The worked case of a disabled root beneath an enabled one (Z1), checked by `A4Tests.u2_cases`. -/
def inventoryWorkedCase : String :=
  "A disabled root beneath an enabled one (A4Tests, u2_cases): the query cs is `let x := free; " ++
  "let y := free; match y with | zero => atom!(1 ≤ x) &> x | succ w => atom!(w ≤ x) &> failed` " ++
  "and its table enables guardAtom, letFree, letCases and valueGuard. At x = 0 the absence " ++
  "request is certified by letCases(zero: caseZero(guardAtom), succ: caseSucc(guardBody(fail))). " ++
  "Its root letCases is enabled; caseZero, caseSucc, guardBody and fail are not, and appear below " ++
  "it. A table selects the root of the certificate; subproofs come from the fixed library, and the " ++
  "reply names the library rules used below the root that the table does not enable."

open Cleap.Bridge.NegTable (RootSearch) in
/-- **The search by root of `libXV`** (T3): the extended library's search, then the value guard's,
as the second summand. -/
def rsXV (P : Cleap.Bridge.AbsCases.Proposer) (hints : List Cleap.Bridge.AbsCases.CertX := [])
    (two : Option (PLift (Cleap.Bridge.AbsCases.SupportTwo P)) := none) (share : Bool := true) :
    RootSearch libXV :=
  (Cleap.Bridge.AbsCases.rsX P hints two share).sum valRootSearch

/-- **The checker of `#logic_neg_table`** (step A4, T5): the sum's search by root, with the proposer
of pairs; exact at an input where every enabled root's search is (the value guard always; the
extended library at `exactAtX`: since step A5, `freeN` where every peeled body has at most two
leading atoms, by the support-two lemma). -/
def libXVChecker : TableChecker libXV :=
  { TableChecker.ofRootSearch (rsXV Cleap.Bridge.AbsCases.pairProposer [] Cleap.Bridge.AbsCases.pairTwo) with
    name := "libXVChecker" }

/-- **T4: no hiding.** The absence search of the command's checker returns a certificate of the extended
library, or one of the value library's that excludes every value (steps M7.2, M8.1): a success about one
value never answers a request about existence. -/
theorem libXVChecker_absent_inl {Γ : Cleap.Source.Ctx} {a : Ty}
    {tbl : Cleap.Bridge.NegTable.Table libXV.Root} {ρ : Env Γ} {e : Tm Γ a} {c : libXV.Cert}
    (h : libXVChecker.absent tbl ρ e = some c) :
    (∃ c₁, c = .inl c₁) ∨ ∃ c₂ : ValCert, c = .inr c₂ ∧ c₂.scope = .noResult := by
  have hs := (libXVChecker.absent_sound h).2.1
  cases c with
  | inl c₁ => exact .inl ⟨c₁, rfl⟩
  | inr c₂ => exact .inr ⟨c₂, rfl, hs⟩

/-- **T3, the specialisation**: on a root of the extended library, the command's value-facing search
is its absence search: the value is not read. -/
theorem rsXV_find_inl {Γ : Cleap.Source.Ctx} {a : Ty} (P : Cleap.Bridge.AbsCases.Proposer)
    (r : Cleap.Bridge.AbsCases.RootX) (ρ : Env Γ) (e : Tm Γ a) (v : Val a) :
    (rsXV P).find (.inl r) ρ e v = (rsXV P).abs (.inl r) ρ e := rfl

open Cleap.Bridge.NegTable (NegQuery Table) in
open Cleap.Bridge.NEG4Absence (AbsName AbsRuleN) in
/-- **C5 of step R2, over the command's library from step A4**: for a table of NEG4's leaf roots,
the table's evidence is R1's (`∃ n, n ∈ table ∧ AbsRuleN n …`). -/
theorem tableEv_inlLeavesX {Γ : Cleap.Source.Ctx} {a : Ty} (q : NegQuery Γ a) (ns : List AbsName)
    (tbl : Table libXV.Root)
    (htbl : tbl.names = ns.map (fun n => Sum.inl (AbsName.toRoot n).toX)) (ρ : KicsLean.Valuation)
    (v : Val a) :
    q.tableEv libXV tbl ρ v ↔ ∃ n, n ∈ ns ∧ AbsRuleN n (q.env 0 ρ) q.body := by
  constructor
  · rintro ⟨c, hc, h⟩
    rw [htbl] at hc
    obtain ⟨n, hn, hr⟩ := List.mem_map.mp hc
    cases c with
    | inl c =>
      have hr' : (AbsName.toRoot n).toX = Cleap.Bridge.AbsCases.CertX.root c := Sum.inl.inj hr
      have hcl : c = n.leaf.toX := by cases n <;> cases c <;> cases hr' <;> rfl
      subst hcl
      exact ⟨n, hn, (Cleap.Bridge.AbsCases.checkX_leaf_iff n).mp h⟩
    | inr c => cases hr
  · rintro ⟨n, hn, h⟩
    refine ⟨.inl n.leaf.toX, ?_, (Cleap.Bridge.AbsCases.checkX_leaf_iff n).mpr h⟩
    show Sum.inl (Cleap.Bridge.AbsCases.CertX.root n.leaf.toX) ∈ tbl.names
    rw [htbl]
    have : Cleap.Bridge.AbsCases.CertX.root n.leaf.toX = (AbsName.toRoot n).toX := by cases n <;> rfl
    rw [this]
    exact List.mem_map_of_mem (f := fun n => Sum.inl (AbsName.toRoot n).toX) hn

end Cleap.Bridge.ValRule
