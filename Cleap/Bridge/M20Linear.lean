import Cleap.Bridge.M15Sum
import Cleap.Bridge.M7Any

/-!
# Cleap.Bridge.M20Linear: the equation of a requested sum (step M20, an experiment)

doc/TASK-LEAN-PARALLEL-478.md M20; doc/reports/REPORT-M20.md. A request asks for one value of a query, such as 1 for `a + b`. Step M15 excludes
a value by adding up the query's guards and two more rows, "the result is at most the value" and "at least". It has those two rows only where
the result is one private number and a constant. Here they come from every result that is built from numbers by addition.
**No rule and no table reads this module.**

* `Linear`: the grammar of the results that are read. `read_iff`: the reader accepts exactly those.
* `Form`: what is read, one coefficient for each private number, and a constant. An unknown that is used twice has the coefficient 2.
* `Unread`: why a result isn't read. That is no statement about the value (`rows?` gives an error, and no rows).
* `read_value`: evaluation agrees with the form. `rows?_iff`: the two rows say that the form is the requested number.
* `request_sol`, `request_iff`: a derivation of the value is a solution of all rows, and for total public inputs every solution gives one.
* `linearOk`, `linearOk_excl`: a checked sum of the rows, which excludes that one value. `noSum`: a proof that no such sum exists.
* `Impossible`: the equation alone can't hold, as `a + a = 1`. That is a statement about the value.
* `rows?_old`: where the old rows exist, these are the same.
-/

open Cleap.Source (Ctx Ty Tm Var Val Env Total Derives Le linVal)

namespace Cleap.Bridge.M20Linear

open Cleap.Bridge.LeastPoint
open Cleap.Bridge.M13Sum
open Cleap.Bridge.NegTable (EnvTotal)
open Cleap.Bridge.AbsRules (Atom leadAtoms leadAtoms_holds)
open Cleap.Bridge.SumFibre (vix numIx ixs sumView? afterLead afterLead_derives derives_of_lead)

/-! ## Forms -/

/-- **A linear form** over `n` private numbers, the innermost binder first: `Σ c · y + k`. The length is in the type. -/
structure Form (n : Nat) where
  cs : List Int
  k : Int
  len : cs.length = n
  deriving DecidableEq

def Form.eval {n : Nat} (f : Form n) (y : List Nat) : Int := dot f.cs y + f.k

def Form.const (n : Nat) (k : Int) : Form n := ⟨List.replicate n 0, k, List.length_replicate⟩

/-- The private number at a position. -/
def Form.unknown (n i : Nat) : Form n := ⟨addAt i 1 (List.replicate n 0), 0, (addAt_length ..).trans List.length_replicate⟩

def Form.next {n : Nat} (f : Form n) : Form n := { f with k := f.k + 1 }

/-- Coefficients of one unknown are added. -/
def Form.add {n : Nat} (f g : Form n) : Form n :=
  ⟨List.zipWith (· + ·) f.cs g.cs, f.k + g.k, by rw [List.length_zipWith, f.len, g.len, Nat.min_self]⟩

theorem dot_add : ∀ {cs ds : List Int} (y : List Nat), cs.length = ds.length → dot (List.zipWith (· + ·) cs ds) y = dot cs y + dot ds y
  | [], [], _, _ => rfl
  | [], _ :: _, _, h | _ :: _, [], _, h => nomatch h
  | _ :: _, _ :: _, [], _ => rfl
  | c :: cs, d :: ds, x :: y, h => by
    show (c + d) * (x : Int) + dot (List.zipWith (· + ·) cs ds) y = c * x + dot cs y + (d * x + dot ds y)
    rw [dot_add y (Nat.succ.inj h), Int.add_mul]; omega

section Eval
variable {n : Nat} {y : List Nat}

theorem Form.eval_const (k : Int) : (Form.const n k).eval y = k := by
  show dot (List.replicate n 0) y + k = k; rw [dot_zeros]; omega

theorem Form.eval_unknown {i : Nat} (hy : y.length = n) (hi : i < n) : (Form.unknown n i).eval y = at0 y i := by
  show dot (addAt i 1 (List.replicate n 0)) y + 0 = _
  rw [dot_addAt _ _ _ _ (List.length_replicate.trans hy.symm), List.length_replicate, ite_eq_left hi, dot_zeros]; omega

theorem Form.eval_next (f : Form n) : f.next.eval y = f.eval y + 1 := by
  show dot f.cs y + (f.k + 1) = dot f.cs y + f.k + 1; omega

theorem Form.eval_add (f g : Form n) : (f.add g).eval y = f.eval y + g.eval y := by
  show dot (List.zipWith _ f.cs g.cs) y + (f.k + g.k) = dot f.cs y + f.k + (dot g.cs y + g.k)
  rw [dot_add y (f.len.trans g.len.symm)]; omega

end Eval

/-! ## The grammar and the reader -/

/-- **Why there is no equation.** Each reason but the last two is a part of the result that isn't a number, a name of one, or an addition. -/
inductive Unread where
  | failed | choice | test | recursion | projection
  /-- An unknown that is bound behind a guard or inside the result. -/
  | unknown
  | guard
  | operation
  /-- A part of another type. -/
  | notNumber
  /-- The public input at this position, the innermost first, isn't a number in this environment. -/
  | input (position : Nat)
  /-- The requested value isn't a number. -/
  | value
  deriving DecidableEq, Repr

/-- What is known of each name in scope, by position. -/
abbrev Names (n : Nat) := Nat → Except Unread (Form n)

/-- One more name. -/
def Names.push {n : Nat} (r : Except Unread (Form n)) (η : Names n) : Names n
  | 0 => r
  | i + 1 => η i

/-- `f + g`, with the first reason. -/
def addE {n : Nat} : Except Unread (Form n) → Except Unread (Form n) → Except Unread (Form n)
  | .ok f, .ok g => .ok (f.add g)
  | .error r, _ => .error r
  | _, .error r => .error r

/-- What a term is, where it can't be read. -/
def reason : {Δ : Ctx} → {c : Ty} → Tm Δ c → Unread
  | _, _, .failed => .failed
  | _, _, .choice _ _ => .choice
  | _, _, .caseBit _ _ _ => .test
  | _, _, .caseNat _ _ _ => .test
  | _, _, .recNat _ _ _ => .recursion
  | _, _, .fst _ => .projection
  | _, _, .snd _ => .projection
  | _, _, .free => .unknown
  | _, _, .guard _ _ => .guard
  | _, _, .checked _ _ _ => .operation
  | _, _, _ => .notNumber

/-- **The reader**, structural on the result: `R ::= name | 0 | R + 1 | R + R | let name := R; R`. A name is looked up only where it is used, so an
unread part that nothing uses does no harm. -/
def read {n : Nat} : {Δ : Ctx} → {c : Ty} → Names n → Tm Δ c → Except Unread (Form n)
  | _, .nat, η, .var x => η (vix x)
  | _, _, _, .nzero => .ok (.const n 0)
  | _, _, η, .succ e => (read η e).map Form.next
  | _, _, η, .recNat e z (.succ (.var .here)) => addE (read η e) (read η z)
  | _, _, η, .let_ e b => read (η.push (read η e)) b
  | _, _, _, e => .error (reason e)

theorem read_let {n : Nat} {Δ : Ctx} {a c : Ty} {η : Names n} {e : Tm Δ a} {b : Tm (a :: Δ) c} :
    read η (.let_ e b) = read (η.push (read η e)) b := by cases c <;> rfl

theorem map_ok {α β : Type} {g : α → β} {r : Except Unread α} {b : β} (h : r.map g = .ok b) : ∃ a, r = .ok a ∧ g a = b := by
  cases r with
  | error _ => cases h
  | ok a => cases h; exact ⟨a, rfl, rfl⟩

theorem addE_ok {n : Nat} {r r' : Except Unread (Form n)} {f : Form n} (h : addE r r' = .ok f) :
    ∃ g g', r = .ok g ∧ r' = .ok g' ∧ g.add g' = f := by
  cases r with
  | error _ => cases h
  | ok g => cases r' with
    | error _ => cases h
    | ok g' => cases h; exact ⟨g, g', rfl, rfl, rfl⟩

/-- **The grammar**, as a relation between a result and its form, with no case for what isn't read. -/
inductive Linear {n : Nat} : {Δ : Ctx} → {c : Ty} → Names n → Tm Δ c → Form n → Prop where
  | name {Δ : Ctx} {η : Names n} {x : Var Δ .nat} {f : Form n} : η (vix x) = .ok f → Linear η (.var x) f
  | zero {Δ : Ctx} {η : Names n} : Linear η (.nzero : Tm Δ .nat) (.const n 0)
  | succ {Δ : Ctx} {η : Names n} {e : Tm Δ .nat} {f : Form n} : Linear η e f → Linear η (.succ e) f.next
  | add {Δ : Ctx} {η : Names n} {e z : Tm Δ .nat} {f g : Form n} :
      Linear η e f → Linear η z g → Linear η (Cleap.Source.Tm.add e z) (f.add g)
  | let_ {Δ : Ctx} {η : Names n} {a c : Ty} {e : Tm Δ a} {b : Tm (a :: Δ) c} {f : Form n} :
      Linear (η.push (read η e)) b f → Linear η (.let_ e b) f

/-- **The reader accepts exactly the grammar**, with its form. -/
theorem read_iff {n : Nat} {Δ : Ctx} {c : Ty} {η : Names n} {e : Tm Δ c} {f : Form n} : read η e = .ok f ↔ Linear η e f := by
  constructor
  · revert f
    fun_induction read η e with
    | case1 => intro f h; exact .name h
    | case2 => intro f h; cases h; exact .zero
    | case3 _ η e ih => intro f h; obtain ⟨g, hr, rfl⟩ := map_ok h; exact .succ (ih hr)
    | case4 _ η e z ihe ihz => intro f h; obtain ⟨g, g', hr, hz, rfl⟩ := addE_ok h; exact .add (ihe hr) (ihz hz)
    | case5 _ _ η _ e b _ ih => intro f h; exact .let_ (ih h)
    | case6 => intro f h; cases h
  · intro h
    induction h with
    | name h => exact h
    | zero => rfl
    | succ _ ih => show Except.map _ _ = _; rw [ih]; rfl
    | add _ _ ihe ihz => show addE _ _ = _; rw [ihe, ihz]; rfl
    | let_ _ ih => rw [read_let]; exact ih

/-! ## Evaluation -/

/-- The number at a position of an environment, if there is one. -/
def numAt? : {Γ : Ctx} → Env Γ → Nat → Option Nat
  | _, .nil, _ => none
  | _, .cons u _, 0 => Val.num? u
  | _, .cons _ ρ, i + 1 => numAt? ρ i

theorem numAt?_vix : ∀ {Γ : Ctx} (ρ : Env Γ) (x : Var Γ .nat), numAt? ρ (vix x) = (ρ.get x).num?
  | _, .cons _ _, .here => rfl
  | _, .cons _ ρ, .there x => numAt?_vix ρ x

theorem numIx_numAt? : ∀ {Γ : Ctx} (ρ : Env Γ) (i : Nat), numIx ρ i = ((numAt? ρ i).getD 0 : Nat)
  | _, .nil, _ => rfl
  | _, .cons _ _, 0 => rfl
  | _, .cons _ ρ, i + 1 => numIx_numAt? ρ i

section Value
variable {n : Nat} {y : List Nat}

/-- **The forms are right** about the numbers in an environment, for the private numbers `y`. -/
def Right (y : List Nat) (η : Names n) {Δ : Ctx} (σ : Env Δ) : Prop :=
  ∀ i f, η i = .ok f → ∀ m, numAt? σ i = some m → f.eval y = m

/-- What has a form is a number there. -/
def Known (η : Names n) {Δ : Ctx} (σ : Env Δ) : Prop := ∀ i f, η i = .ok f → ∃ m, numAt? σ i = some m

theorem num?_total {a : Ty} {u : Val a} {m : Nat} (h : u.num? = some m) : Total u := by
  cases a with
  | nat => cases PairSound.eq_ofNat_of_num? h; exact Total.ofNat m
  | _ => cases u <;> cases h

/-- **A total value of a result that is read is what the form says.** -/
theorem read_sound {Δ : Ctx} {c : Ty} {η : Names n} {e : Tm Δ c} : ∀ {f : Form n} {σ : Env Δ} {v : Val c},
    read η e = .ok f → Right y η σ → Total v → Derives σ e v → ∃ m, v.num? = some m ∧ f.eval y = m := by
  fun_induction read η e with
  | case1 _ η x =>
    intro f σ v h hr hv hd
    obtain ⟨m, rfl⟩ := hv.exists_ofNat
    have hx := (Total.ofNat m).le_eq (Derives.var_iff.mp hd)
    exact ⟨m, PairSound.num?_ofNat m, hr _ _ h m (by rw [numAt?_vix, ← hx, PairSound.num?_ofNat])⟩
  | case2 =>
    intro f σ v h _ hv hd
    cases h
    cases hv.le_eq (Derives.nzero_iff.mp hd)
    exact ⟨0, rfl, Form.eval_const 0⟩
  | case3 _ η e ih =>
    intro f σ v h hr hv hd
    obtain ⟨g, hg, rfl⟩ := map_ok h
    rcases Derives.succ_iff.mp hd with rfl | ⟨w, rfl, hw⟩
    · exact nomatch hv
    · obtain ⟨m, hm, he⟩ := ih hg hr (Total.succ_iff.mp hv) hw
      refine ⟨m + 1, ?_, by rw [Form.eval_next, he]; rfl⟩
      show Option.map (· + 1) w.num? = _
      rw [hm]; rfl
  | case4 _ η e z ihe ihz =>
    intro f σ v h hr hv hd
    obtain ⟨g, g', hg, hg', rfl⟩ := addE_ok h
    obtain ⟨a, b, ha, hb, rfl⟩ := Cleap.Source.Recursion.add_total hd hv
    obtain ⟨m, hm, he⟩ := ihe hg hr (Total.ofNat a) ha
    obtain ⟨m', hm', hz⟩ := ihz hg' hr (Total.ofNat b) hb
    rw [PairSound.num?_ofNat] at hm hm'
    cases hm; cases hm'
    exact ⟨b + a, PairSound.num?_ofNat _, by rw [Form.eval_add, he, hz]; omega⟩
  | case5 _ _ η _ e b ihe ihb =>
    intro f σ v h hr hv hd
    obtain ⟨u, hu, hd⟩ := Derives.let_iff.mp hd
    refine ihb h (fun i g hg m hm => ?_) hv hd
    cases i with
    | zero =>
      obtain ⟨m', hm', he⟩ := ihe hg hr (num?_total hm) hu
      cases hm'.symm.trans hm; exact he
    | succ i => exact hr i g hg m hm
  | case6 => intro f σ v h; cases h

/-- **And the number that the form says is a value**, where each name with a form is a number. An unread name that the result doesn't use may be
undefined. -/
theorem read_derives {Δ : Ctx} {c : Ty} {η : Names n} {e : Tm Δ c} : ∀ {f : Form n} {σ : Env Δ},
    read η e = .ok f → Right y η σ → Known η σ → ∃ (m : Nat) (v : Val c), f.eval y = m ∧ v.num? = some m ∧ Derives σ e v := by
  fun_induction read η e with
  | case1 _ η x =>
    intro f σ h hr hk
    obtain ⟨m, hm⟩ := hk _ _ h
    have hx := hm
    rw [numAt?_vix] at hx
    exact ⟨m, _, hr _ _ h m hm, hx, Derives.var_iff.mpr (Le.refl _)⟩
  | case2 =>
    intro f σ h _ _
    cases h
    exact ⟨0, .nzero, Form.eval_const 0, rfl, Derives.nzero_iff.mpr (Le.refl _)⟩
  | case3 _ η e ih =>
    intro f σ h hr hk
    obtain ⟨g, hg, rfl⟩ := map_ok h
    obtain ⟨m, v, he, hv, hd⟩ := ih hg hr hk
    refine ⟨m + 1, .succ v, by rw [Form.eval_next, he]; rfl, ?_, Derives.succ_iff.mpr (.inr ⟨v, rfl, hd⟩)⟩
    show Option.map (· + 1) v.num? = _
    rw [hv]; rfl
  | case4 _ η e z ihe ihz =>
    intro f σ h hr hk
    obtain ⟨g, g', hg, hg', rfl⟩ := addE_ok h
    obtain ⟨a, v, he, hv, hd⟩ := ihe hg hr hk
    obtain ⟨b, w, hz, hw, hd'⟩ := ihz hg' hr hk
    cases PairSound.eq_ofNat_of_num? hv
    cases PairSound.eq_ofNat_of_num? hw
    exact ⟨b + a, _, by rw [Form.eval_add, he, hz]; omega, PairSound.num?_ofNat _, Cleap.Source.Recursion.add_derives hd hd'⟩
  | case5 _ _ η _ e b ihe ihb =>
    intro f σ h hr hk
    have go : ∃ u, Derives σ e u ∧ Right y (η.push (read η e)) (.cons u σ) ∧ Known (η.push (read η e)) (.cons u σ) := by
      cases hg : read η e with
      | error r =>
        refine ⟨.bot, .bot, fun i g hi => ?_, fun i g hi => ?_⟩ <;> cases i with
        | zero => cases hi
        | succ i => first | exact hr i g hi | exact hk i g hi
      | ok g =>
        obtain ⟨m, u, he, hu, hd⟩ := ihe hg hr hk
        refine ⟨u, hd, fun i g' hi => ?_, fun i g' hi => ?_⟩ <;> cases i with
        | zero => cases hi; first | exact ⟨m, hu⟩ | exact fun m' hm => by cases hu.symm.trans hm; exact he
        | succ i => first | exact hr i g' hi | exact hk i g' hi
    obtain ⟨u, hu, hr', hk'⟩ := go
    obtain ⟨m, v, he, hv, hd⟩ := ihb h hr' hk'
    exact ⟨m, v, he, hv, Derives.let_iff.mpr ⟨u, hu, hd⟩⟩
  | case6 => intro f σ h; cases h

theorem num?_inj {a : Ty} {u w : Val a} {m : Nat} (h : u.num? = some m) (h' : w.num? = some m) : u = w := by
  cases a with
  | nat => exact (PairSound.eq_ofNat_of_num? h).trans (PairSound.eq_ofNat_of_num? h').symm
  | _ => cases u <;> cases h

/-- **Evaluation agrees with the form**: the total values are the number that it says, and no other. -/
theorem read_value {Δ : Ctx} {c : Ty} {η : Names n} {e : Tm Δ c} {f : Form n} {σ : Env Δ} {v : Val c} (h : read η e = .ok f)
    (hr : Right y η σ) (hk : Known η σ) : (Total v ∧ Derives σ e v) ↔ ∃ m, v.num? = some m ∧ f.eval y = m := by
  constructor
  · rintro ⟨hv, hd⟩; exact read_sound h hr hv hd
  · rintro ⟨m, hm, he⟩
    obtain ⟨m', w, he', hw, hd⟩ := read_derives h hr hk
    cases Int.ofNat.inj (he.symm.trans he')
    refine ⟨num?_total hm, ?_⟩
    have : v = w := num?_inj hm hw
    exact this ▸ hd

end Value

/-! ## The rows of a request -/

/-- **The names of a query**: `n` private numbers, then the public inputs with their numbers. -/
def start (n : Nat) {Γ : Ctx} (ρ : Env Γ) : Names n := fun i =>
  if i < n then .ok (.unknown n i)
  else match numAt? ρ (i - n) with
    | some m => .ok (.const n m)
    | none => .error (.input (i - n))

/-- **The equation of a query**: the unknowns that it binds first are the private numbers, as `system` counts them; the guards that lead are passed;
the rest is read. -/
def result {Γ : Ctx} (ρ : Env Γ) : (n : Nat) → {Δ : Ctx} → {c : Ty} → Tm Δ c → Except Unread (List Int × Int)
  | n, _, _, .let_ (a := .nat) .free body => result ρ (n + 1) body
  | n, _, _, e => (read (start n ρ) (afterLead e)).map fun f => (f.cs, f.k)

theorem result_of_not_let {Γ : Ctx} {ρ : Env Γ} {n : Nat} {Δ : Ctx} {c : Ty} {e : Tm Δ c}
    (hne : ∀ body : Tm (.nat :: Δ) c, e = .let_ .free body → False) :
    result ρ n e = (read (start n ρ) (afterLead e)).map fun f => (f.cs, f.k) := by
  unfold result
  split
  · exact (hne _ rfl).elim
  · rfl

/-- **The two rows of the equation** (guard number 0): the form is at most the requested number, and at least. An error is a statement about the
reader, and never about the value. -/
def rows? {Γ : Ctx} {c : Ty} (ρ : Env Γ) (e : Tm Γ c) (v : Val c) : Except Unread (List Con) :=
  match result ρ 0 e, v.num? with
  | .ok (cs, k), some m => .ok [⟨0, cs, k - m⟩, ⟨0, cs.map (-·), m - k⟩]
  | .ok _, none => .error .value
  | .error r, _ => .error r

/-- **The whole system**: the guards of the query as `system` has them, then the two rows. -/
def linearSystem {Γ : Ctx} {c : Ty} (ρ : Env Γ) (e : Tm Γ c) (v : Val c) : Except Unread (Nat × List Con) :=
  (rows? ρ e v).map fun rs => ((system (numIx ρ) 0 e).1, (system (numIx ρ) 0 e).2 ++ rs)

/-- **What the two rows say.** -/
theorem rows?_iff {Γ : Ctx} {c : Ty} {ρ : Env Γ} {e : Tm Γ c} {v : Val c} {rs : List Con} (h : rows? ρ e v = .ok rs) :
    ∃ (cs : List Int) (k : Int) (m : Nat), result ρ 0 e = .ok (cs, k) ∧ v.num? = some m ∧
      rs = [⟨0, cs, k - m⟩, ⟨0, cs.map (-·), m - k⟩] ∧ ∀ y, Sol rs y ↔ dot cs y + k = m := by
  unfold rows? at h
  split at h
  · rename_i cs k m he hm
    cases h
    refine ⟨cs, k, m, he, hm, rfl, fun y => ⟨fun hy => ?_, fun hy g hg => ?_⟩⟩
    · have h1 : dot cs y + (k - m) ≤ 0 := of_decide_eq_true (hy _ (.head _))
      have h2 : dot (cs.map (-·)) y + (m - k) ≤ 0 := of_decide_eq_true (hy _ (.tail _ (.head _)))
      rw [dot_neg] at h2; omega
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
      rcases hg with rfl | rfl
      · exact decide_eq_true (by show dot cs y + (k - m) ≤ 0; omega)
      · exact decide_eq_true (by show dot (cs.map (-·)) y + (m - k) ≤ 0; rw [dot_neg]; omega)
  · cases h
  · cases h

/-! ## Derivations and solutions -/

theorem numAt?_numIx {Γ : Ctx} {ρ : Env Γ} {i m : Nat} (h : numAt? ρ i = some m) : numIx ρ i = m := by
  rw [numIx_numAt?, h]; rfl

theorem start_right {n : Nat} {Γ Δ : Ctx} {ρ : Env Γ} {σ : Env Δ} (h : Under n σ ρ) : Right (nums n σ) (start n ρ) σ := by
  intro i f hf m hm
  unfold start at hf
  split at hf
  · rename_i hi
    cases hf
    rw [Form.eval_unknown h.length hi, at0_nums n σ i hi, numAt?_numIx hm]
  · rename_i hi
    split at hf
    · rename_i m' hm'
      cases hf
      have hp := h.pub (i - n)
      rw [Nat.add_sub_of_le (Nat.le_of_not_lt hi), numAt?_numIx hm, numAt?_numIx hm'] at hp
      rw [Form.eval_const, hp]
    · cases hf

theorem result_length {Γ : Ctx} {ρ : Env Γ} {n : Nat} {Δ : Ctx} {c : Ty} {e : Tm Δ c} {cs : List Int} {k : Int} :
    result ρ n e = .ok (cs, k) → cs.length = (system (numIx ρ) n e).1 := by
  fun_induction system (numIx ρ) n e with
  | case1 _ _ _ _ ih => exact ih
  | case2 n _ _ e hne =>
    intro h
    rw [result_of_not_let hne] at h
    obtain ⟨f, -, hf⟩ := map_ok h
    cases hf; exact f.len

/-- **A derivation of a total value gives numbers** for the guards and for the equation. -/
theorem result_sol {Γ : Ctx} {ρ : Env Γ} : ∀ {n : Nat} {Δ : Ctx} {σ : Env Δ} {c : Ty} {e : Tm Δ c} {v : Val c} {cs : List Int} {k : Int},
    Under n σ ρ → Total v → Derives σ e v → result ρ n e = .ok (cs, k) →
      ∃ (y : List Nat) (m : Nat), y.length = (system (numIx ρ) n e).1 ∧ Sol (system (numIx ρ) n e).2 y ∧ v.num? = some m ∧
        dot cs y + k = m := by
  intro n Δ σ c e
  fun_induction system (numIx ρ) n e with
  | case1 n Δ c body ih =>
    intro v cs k h hv hd he
    obtain ⟨u, -, hd⟩ := Derives.let_iff.mp hd
    exact ih (h.cons u) hv hd he
  | case2 n Δ c e hne =>
    intro v cs k h hv hd he
    rw [result_of_not_let hne] at he
    obtain ⟨f, hf, hc⟩ := map_ok he
    cases hc
    obtain ⟨m, hm, hy⟩ := read_sound hf (start_right h) hv (afterLead_derives hv hd)
    exact ⟨nums n σ, m, h.length, atomsCons_holds h (leadAtoms_holds hv hd), hm, hy⟩

theorem linearSystem_ok {Γ : Ctx} {c : Ty} {ρ : Env Γ} {e : Tm Γ c} {v : Val c} {s : Nat × List Con} (h : linearSystem ρ e v = .ok s) :
    ∃ rs, rows? ρ e v = .ok rs ∧ s = ((system (numIx ρ) 0 e).1, (system (numIx ρ) 0 e).2 ++ rs) :=
  have ⟨rs, hr, hs⟩ := map_ok h
  ⟨rs, hr, hs.symm⟩

/-- Each row has one coefficient for each private number. -/
theorem linearSystem_length {Γ : Ctx} {c : Ty} {ρ : Env Γ} {e : Tm Γ c} {v : Val c} {s : Nat × List Con} (h : linearSystem ρ e v = .ok s) :
    ∀ g ∈ s.2, g.cs.length = s.1 := by
  obtain ⟨rs, hr, rfl⟩ := linearSystem_ok h
  obtain ⟨cs, k, m, he, -, rfl, -⟩ := rows?_iff hr
  intro g hg
  rcases List.mem_append.mp hg with hg | hg
  · exact system_length g hg
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl
    · exact result_length he
    · exact (List.length_map _).trans (result_length he)

/-- **Every derivation of the requested value supplies a solution** of the system. -/
theorem request_sol {Γ : Ctx} {c : Ty} {ρ : Env Γ} {e : Tm Γ c} {v : Val c} {s : Nat × List Con} (h : linearSystem ρ e v = .ok s)
    (hv : Total v) (hd : Derives ρ e v) : ∃ y : List Nat, y.length = s.1 ∧ Sol s.2 y := by
  obtain ⟨rs, hr, rfl⟩ := linearSystem_ok h
  obtain ⟨cs, k, m, he, hm, -, hi⟩ := rows?_iff hr
  obtain ⟨y, m', h1, h2, h3, h4⟩ := result_sol (Under.zero ρ) hv hd he
  cases hm.symm.trans h3
  exact ⟨y, h1, fun g hg => (List.mem_append.mp hg).elim (h2 g) ((hi y).mpr h4 g)⟩

theorem num_of_total {Γ : Ctx} {ρ : Env Γ} (h : EnvTotal ρ) (x : Var Γ .nat) : ∃ m, (ρ.get x).num? = some m := by
  obtain ⟨m, hm⟩ := (WitnessLaw.envTotal_get x h).exists_ofNat
  exact ⟨m, by rw [hm, PairSound.num?_ofNat]⟩

theorem drop_at0 : ∀ {y : List Nat} {i : Nat}, i < y.length → y.drop i = at0 y i :: y.drop (i + 1)
  | _ :: _, 0, _ => rfl
  | _ :: y, _ + 1, h => drop_at0 (y := y) (Nat.lt_of_succ_lt_succ h)

theorem result_derives {Γ : Ctx} {ρ : Env Γ} : ∀ {n : Nat} {Δ : Ctx} {σ : Env Δ} {c : Ty} {e : Tm Δ c} {v : Val c} {cs : List Int} {k : Int}
    {m : Nat} {y : List Nat}, Under n σ ρ → EnvTotal σ → (∀ i, i < n → ∃ m, numAt? σ i = some m) → (∀ i, numAt? σ (n + i) = numAt? ρ i) →
      v.num? = some m → result ρ n e = .ok (cs, k) → y.length = (system (numIx ρ) n e).1 → Sol (system (numIx ρ) n e).2 y →
      dot cs y + k = m → y.drop ((system (numIx ρ) n e).1 - n) = nums n σ → Derives σ e v := by
  intro n Δ σ c e
  fun_induction system (numIx ρ) n e with
  | case1 n Δ c body ih =>
    intro v cs k m y h hN hP hQ hm he hl hs hy hd
    have hge := AnyWitness.system_ge (numIx ρ) (n + 1) body
    refine Derives.let_iff.mpr ⟨Val.ofNat (at0 y ((system (numIx ρ) (n + 1) body).1 - (n + 1))), .free, ?_⟩
    refine ih (h.cons _) ⟨Total.ofNat _, hN⟩ (fun i hi => ?_) (fun i => ?_) hm he hl hs hy ?_
    · cases i with
      | zero => exact ⟨_, PairSound.num?_ofNat _⟩
      | succ i => exact hP i (Nat.lt_of_succ_lt_succ hi)
    · rw [Nat.add_right_comm]; exact hQ i
    · rw [drop_at0 (by omega), show (system (numIx ρ) (n + 1) body).1 - (n + 1) + 1 = (system (numIx ρ) (n + 1) body).1 - n by omega, hd]
      show _ = (Val.ofNat _).num?.getD 0 :: _
      rw [PairSound.num?_ofNat]; rfl
  | case2 n Δ c e hne =>
    intro v cs k m y h hN hP hQ hm he hl hs hy hd
    rw [result_of_not_let hne] at he
    obtain ⟨f, hf, hc⟩ := map_ok he
    cases hc
    rw [Nat.sub_self] at hd
    have hd : y = nums n σ := hd
    subst hd
    refine derives_of_lead (AnyWitness.holds_of_atomsCons h hN hs) ((read_value hf (start_right h) fun i g hg => ?_).mpr ⟨m, hm, hy⟩).2
    by_cases hi : i < n
    · exact hP i hi
    · unfold start at hg
      rw [ite_eq_right hi] at hg
      split at hg
      · rename_i m' hm'
        have := hQ (i - n)
        rw [Nat.add_sub_of_le (Nat.le_of_not_lt hi)] at this
        exact ⟨m', this.trans hm'⟩
      · cases hg

/-- **The system is the request**: for total public inputs, the value is a result exactly where natural numbers satisfy every row. -/
theorem request_iff {Γ : Ctx} {c : Ty} {ρ : Env Γ} {e : Tm Γ c} {v : Val c} {s : Nat × List Con} (h : linearSystem ρ e v = .ok s)
    (hN : EnvTotal ρ) : (Total v ∧ Derives ρ e v) ↔ ∃ y : List Nat, y.length = s.1 ∧ Sol s.2 y := by
  refine ⟨fun hd => request_sol h hd.1 hd.2, fun ⟨y, hl, hy⟩ => ?_⟩
  obtain ⟨rs, hr, rfl⟩ := linearSystem_ok h
  obtain ⟨cs, k, m, he, hm, -, hi⟩ := rows?_iff hr
  refine ⟨num?_total hm, result_derives (Under.zero ρ) hN (fun i hi => absurd hi (Nat.not_lt_zero i)) (fun i => by rw [Nat.zero_add]) hm he hl
    (fun g hg => hy g (List.mem_append_left _ hg)) ((hi y).mp fun g hg => hy g (List.mem_append_right _ hg)) ?_⟩
  have h0 : nums 0 ρ = [] := by cases ρ <;> rfl
  rw [h0, Nat.sub_zero, show (system (numIx ρ) 0 e).1 = y.length from hl.symm, List.drop_length]

/-! ## One checked sum -/

section Check
variable {Γ : Ctx} {c : Ty} {ρ : Env Γ} {e : Tm Γ c} {v : Val c}

/-- **The check**: one multiplier for each row of the system, which is built here from the request, none of them negative, and a sum that natural
numbers can't satisfy. A result that isn't read has no certificate. -/
def linearOk (ρ : Env Γ) (e : Tm Γ c) (v : Val c) (ls : List Int) : Bool :=
  match linearSystem ρ e v with
  | .ok s => sumOk s.2 (List.replicate s.1 0) ls
  | .error _ => false

theorem linearOk_read {ls : List Int} (h : linearOk ρ e v ls = true) :
    ∃ s, linearSystem ρ e v = .ok s ∧ sumOk s.2 (List.replicate s.1 0) ls = true := by
  unfold linearOk at h
  split at h
  · rename_i s hs; exact ⟨s, hs, h⟩
  · cases h

theorem no_sol {s : Nat × List Con} (hs : linearSystem ρ e v = .ok s) {ls : List Int} (h : sumOk s.2 (List.replicate s.1 0) ls = true)
    {y : List Nat} (hl : y.length = s.1) : ¬ Sol s.2 y :=
  refutesSum_sound ((Cleap.Bridge.M15Sum.refutesSum_one ..).trans h) hl (linearSystem_length hs)

/-- **An accepted sum excludes the requested value**, and says nothing of another. -/
theorem linearOk_excl {ls : List Int} (h : linearOk ρ e v ls = true) (hv : Total v) : ¬ Derives ρ e v := fun hd => by
  obtain ⟨s, hs, h⟩ := linearOk_read h
  obtain ⟨y, hl, hy⟩ := request_sol hs hv hd
  exact no_sol hs h hl hy

/-- **Where no sum is a certificate**: the result isn't read, or the library's search has numbers and they satisfy every row. -/
def noSum (ρ : Env Γ) (e : Tm Γ c) (v : Val c) : Bool :=
  match linearSystem ρ e v with
  | .error _ => true
  | .ok s => match searchFrom s.1 s.2 with
    | .found y => y.length == s.1 && s.2.all (·.holds y)
    | _ => false

theorem noSum_exact (h : noSum ρ e v = true) (ls : List Int) : linearOk ρ e v ls = false := by
  cases hs : linearOk ρ e v ls with
  | false => rfl
  | true =>
    obtain ⟨s, hs, hk⟩ := linearOk_read hs
    unfold noSum at h
    rw [hs] at h
    dsimp only at h
    split at h
    · have h := Bool.and_eq_true_iff.mp h
      exact (no_sol hs hk (beq_iff_eq.mp h.1) (List.all_eq_true.mp h.2)).elim
    · cases h

/-- Where the result is read, it is more: the value is a result. -/
theorem noSum_result {s : Nat × List Con} (hs : linearSystem ρ e v = .ok s) (hN : EnvTotal ρ) (h : noSum ρ e v = true) :
    Total v ∧ Derives ρ e v := by
  unfold noSum at h
  rw [hs] at h
  dsimp only at h
  split at h
  · rename_i y _
    have h := Bool.and_eq_true_iff.mp h
    exact (request_iff hs hN).mpr ⟨y, beq_iff_eq.mp h.1, List.all_eq_true.mp h.2⟩
  · cases h

end Check

/-! ## An equation that has no solution by itself -/

/-- **Why an equation that is read can't hold**, whatever the guards say. This is about the value; `Unread` isn't. -/
inductive Impossible where
  /-- The result is at least this number. -/
  | below (least : Int)
  /-- The result is `start` and a multiple of `step`. A step of 0 is a constant. -/
  | step (start : Int) (step : Nat)
  deriving DecidableEq, Repr

def gcds (cs : List Int) : Nat := cs.foldr (fun c g => Nat.gcd c.natAbs g) 0

theorem gcds_dvd : ∀ (cs : List Int) (y : List Nat), (gcds cs : Int) ∣ dot cs y
  | [], _ => Int.dvd_zero _
  | _ :: _, [] => Int.dvd_zero _
  | c :: cs, x :: y => by
    have h1 : (gcds (c :: cs) : Int) ∣ c := Int.ofNat_dvd_left.mpr (Nat.gcd_dvd_left ..)
    have h2 : (gcds (c :: cs) : Int) ∣ (gcds cs : Int) := Int.ofNat_dvd.mpr (Nat.gcd_dvd_right ..)
    exact Int.dvd_add (Int.dvd_trans h1 (Int.dvd_mul_right ..)) (Int.dvd_trans h2 (gcds_dvd cs y))

/-- The two reasons, tried in turn. -/
def impossible? {Γ : Ctx} {c : Ty} (ρ : Env Γ) (e : Tm Γ c) (v : Val c) : Option Impossible :=
  match result ρ 0 e, v.num? with
  | .ok (cs, k), some m =>
    if nonneg cs && decide ((m : Int) < k) then some (.below k)
    else if (gcds cs : Int) ∣ m - k then none else some (.step k (gcds cs))
  | _, _ => none

theorem impossible?_excl {Γ : Ctx} {c : Ty} {ρ : Env Γ} {e : Tm Γ c} {v : Val c} {i : Impossible} (h : impossible? ρ e v = some i)
    (hv : Total v) : ¬ Derives ρ e v := fun hd => by
  unfold impossible? at h
  split at h
  · rename_i cs k m he hm
    obtain ⟨y, m', hl, -, h3, h4⟩ := result_sol (Under.zero ρ) hv hd he
    cases hm.symm.trans h3
    split at h
    · rename_i hb
      have hb := Bool.and_eq_true_iff.mp hb
      have h0 := dot_mono hb.1 (LE.zeros y)
      rw [dot_at_zeros] at h0
      have := of_decide_eq_true hb.2
      omega
    · split at h
      · cases h
      · rename_i hg
        exact hg ((show dot cs y = m - k by omega) ▸ gcds_dvd cs y)
  · cases h

/-! ## The old equations -/

theorem addAt_ge {c : Int} : ∀ {ds : List Int} {i : Nat}, ds.length ≤ i → addAt i c ds = ds
  | [], 0, _ => rfl
  | [], _ + 1, _ => rfl
  | _ :: _, 0, h => absurd h (Nat.not_succ_le_zero _)
  | d :: _, _ + 1, h => congrArg (d :: ·) (addAt_ge (Nat.le_of_succ_le_succ h))

theorem zip_zeros : ∀ ds : List Int, List.zipWith (· + ·) (List.replicate ds.length 0) ds = ds
  | [] => rfl
  | d :: ds => by
    show ((0 : Int) + d) :: List.zipWith (· + ·) (List.replicate ds.length 0) ds = _
    rw [Int.zero_add, zip_zeros ds]

theorem addAt_zip : ∀ (i : Nat) (c : Int) (as bs : List Int), addAt i c (List.zipWith (· + ·) as bs) = List.zipWith (· + ·) (addAt i c as) bs
  | 0, _, [], _ | _ + 1, _, [], _ => rfl
  | 0, _, _ :: _, [] | _ + 1, _, _ :: _, [] => rfl
  | 0, c, a :: as, b :: bs => by
    show (c + (a + b)) :: _ = (c + a + b) :: _
    rw [Int.add_assoc]
  | i + 1, c, a :: as, b :: bs => congrArg ((a + b) :: ·) (addAt_zip i c as bs)

theorem coefs_append (n : Nat) (us : List (Int × Nat)) : ∀ ts, coefs n (ts ++ us) = List.zipWith (· + ·) (coefs n ts) (coefs n us)
  | [] => by
    show coefs n us = List.zipWith _ (List.replicate n 0) _
    have h := zip_zeros (coefs n us)
    rw [coefs_length] at h; exact h.symm
  | (c, i) :: ts => by
    show addAt i c (coefs n (ts ++ us)) = List.zipWith _ (addAt i c (coefs n ts)) _
    rw [coefs_append n us ts, addAt_zip]

theorem pubSum_append (n : Nat) (pub : Nat → Int) (us : List (Int × Nat)) : ∀ ts, pubSum n pub (ts ++ us) = pubSum n pub ts + pubSum n pub us
  | [] => (Int.zero_add _).symm
  | (c, i) :: ts => by
    show (if i < n then 0 else c * pub (i - n)) + pubSum n pub (ts ++ us) = (if i < n then 0 else c * pub (i - n)) + pubSum n pub ts + _
    rw [pubSum_append n pub us ts, Int.add_assoc]

/-- **What the library's recogniser of a sum reads, this reader reads, with the same coefficients.** -/
theorem read_sumView {n : Nat} {Γ : Ctx} {ρ : Env Γ} {Δ : Ctx} {c : Ty} {e : Tm Δ c}
    (hN : ∀ x : Var Δ .nat, n ≤ vix x → ∃ m, numAt? ρ (vix x - n) = some m) : ∀ {d : SumFibre.SumView Δ}, sumView? e = some d →
      ∃ f, read (start n ρ) e = .ok f ∧ f.cs = coefs n (ixs d.ts) ∧ f.k = pubSum n (numIx ρ) (ixs d.ts) + d.k := by
  fun_induction sumView? e with
  | case1 Δ x =>
    intro d h
    cases h
    show ∃ f, start n ρ (vix x) = .ok f ∧ f.cs = addAt (vix x) 1 (List.replicate n 0) ∧
      f.k = (if vix x < n then 0 else 1 * numIx ρ (vix x - n)) + 0 + ((0 : Nat) : Int)
    unfold start
    by_cases hi : vix x < n
    · rw [ite_eq_left hi, ite_eq_left hi]; exact ⟨_, rfl, rfl, rfl⟩
    · obtain ⟨m, hm⟩ := hN x (Nat.le_of_not_lt hi)
      rw [ite_eq_right hi, ite_eq_right hi, hm, numAt?_numIx hm]
      refine ⟨_, rfl, (addAt_ge ?_).symm, ?_⟩
      · show (List.replicate n (0 : Int)).length ≤ _
        rw [List.length_replicate]; exact Nat.le_of_not_lt hi
      · show (m : Int) = _; omega
  | case2 => intro d h; cases h; exact ⟨_, rfl, rfl, rfl⟩
  | case3 Δ e ih =>
    intro d h
    obtain ⟨d', hd, rfl⟩ := Option.map_eq_some_iff.mp h
    obtain ⟨f, hf, h1, h2⟩ := ih hN hd
    refine ⟨f.next, by show Except.map _ _ = _; rw [hf]; rfl, h1, ?_⟩
    show f.k + 1 = pubSum n (numIx ρ) (ixs d'.ts) + ((d'.k + 1 : Nat) : Int)
    rw [h2]; omega
  | case4 Δ e z d₁ d₂ hz he ihe ihz =>
    intro d h
    cases h
    obtain ⟨f, hf, h1, h2⟩ := ihe hN he
    obtain ⟨g, hg, h3, h4⟩ := ihz hN hz
    refine ⟨f.add g, by show addE _ _ = _; rw [hf, hg]; rfl, ?_, ?_⟩
    · show List.zipWith _ f.cs g.cs = coefs n (ixs (d₁.ts ++ d₂.ts))
      rw [h1, h3, show ixs (d₁.ts ++ d₂.ts) = ixs d₁.ts ++ ixs d₂.ts from List.map_append, coefs_append]
    · show f.k + g.k = pubSum n (numIx ρ) (ixs (d₁.ts ++ d₂.ts)) + ((d₁.k + d₂.k : Nat) : Int)
      rw [h2, h4, show ixs (d₁.ts ++ d₂.ts) = ixs d₁.ts ++ ixs d₂.ts from List.map_append, pubSum_append]; omega
  | case5 => intro d h; cases h
  | case6 => intro d h; cases h

theorem result_equation {Γ : Ctx} {ρ : Env Γ} : ∀ {n : Nat} {Δ : Ctx} {c : Ty} {e : Tm Δ c} {cs : List Int} {k : Int},
    (∀ x : Var Δ .nat, n ≤ vix x → ∃ m, numAt? ρ (vix x - n) = some m) → equation (numIx ρ) n e = some (cs, k) → result ρ n e = .ok (cs, k) := by
  intro n Δ c e
  fun_induction system (numIx ρ) n e with
  | case1 n Δ c body ih =>
    intro cs k hN h
    refine ih (fun x hx => ?_) h
    cases x with
    | here => exact absurd hx (Nat.not_succ_le_zero _)
    | there x =>
      show ∃ m, numAt? ρ (vix x + 1 - (n + 1)) = some m
      rw [Nat.add_sub_add_right]; exact hN x (Nat.le_of_succ_le_succ hx)
  | case2 n Δ c e hne =>
    intro cs k hN h
    unfold equation at h
    split at h
    · exact (hne _ rfl).elim
    · obtain ⟨d, hd, hc⟩ := Option.map_eq_some_iff.mp h
      cases hc
      obtain ⟨f, hf, h1, h2⟩ := read_sumView hN hd
      rw [result_of_not_let hne, hf, ← h1, ← h2]; rfl

/-- **Where the library reads the value's equation, the rows here are the same ones.** -/
theorem rows?_old {Γ : Ctx} {c : Ty} {ρ : Env Γ} {e : Tm Γ c} {v : Val c} (hN : EnvTotal ρ) (h : (valueCons ρ e v).isEmpty = false) :
    rows? ρ e v = .ok (valueCons ρ e v) := by
  obtain ⟨cs, k, m, he, hm, hc, -⟩ := Cleap.Bridge.M15Sum.valueCons_rows h
  have hr : result ρ 0 e = .ok (cs, k) := result_equation (fun x _ => by rw [Nat.sub_zero, numAt?_vix]; exact num_of_total hN x) he
  unfold rows?; rw [hr, hm, hc]

/-- **So a certificate of step M15 is one here.** -/
theorem linearOk_old {Γ : Ctx} {c : Ty} {ρ : Env Γ} {e : Tm Γ c} {v : Val c} (hN : EnvTotal ρ) {ls : List Int}
    (h : Cleap.Bridge.M15Sum.valueSumOk ρ e v ls = true) : linearOk ρ e v ls = true := by
  have h := Bool.and_eq_true_iff.mp h
  have hr := rows?_old hN (Bool.not_eq_true' _ ▸ h.1)
  unfold linearOk linearSystem; rw [hr]; exact h.2

end Cleap.Bridge.M20Linear
