import Cleap.Bridge.M154Named

/-!
# Cleap.Bridge.M163Plan: the rows of a query with names for sums, without writing the sums out (step M163)

doc/TASK-LEAN-AFTER-1258.md M163; doc/reports/REPORT-M163.md. Step M154's `plain` puts a sum in the place of its name, so `t1 = a + a, t2 = t1 + t1, …` doubles in length each time. Here a name stands for
**one coefficient for each unknown and a constant** (`Lin`), whatever it adds. So the work is one pass over the query, with at most as many coefficients for each name as there are unknowns.

* `eval`: the result of the query at given private numbers, computed on the query as it is written. A name is computed once. `eval_at`: **what it gives is a result there.**
* `plan`: the number of unknowns, the rows of the guards, and the result as one `Lin`. `plan_sound`: **a result of the query is one of the plan.** `eval_plan`: at numbers that satisfy the rows, `eval` gives the plan's result.
* `plan_iff`: so the query has a result exactly where some numbers satisfy the rows.
* `weight_sum`: no coefficient has more binary digits than the terms that it comes from have parts.

The two halves of a reply don't share a proof: a witness is checked by `eval` alone, and an exclusion by `plan` alone.
-/

namespace Cleap.Bridge.M163Plan

open Cleap.Source (Ctx Ty Tm Var Val Env Rel Total Derives Le linVal)
open Cleap.Bridge.LeastPoint (Con Sol dot)
open Cleap.Bridge.M154Named (At at_let linVal_cons)
open Cleap.Bridge.M50Numbers (Nums Reads)
open Cleap.Bridge.PairSound (num?_ofNat eq_ofNat_of_num?)

/-! ## What the names stand for -/

/-- What is known of the variable, by its position. -/
def find {α : Type} : {Γ : Ctx} → {a : Ty} → List (Option α) → Var Γ a → Option α
  | _, _, [], _ => none
  | _, _, d :: _, .here => d
  | _, _, _ :: σ, .there x => find σ x

theorem find_map {α β : Type} (f : α → β) : ∀ {Γ : Ctx} {a : Ty} (σ : List (Option α)) (x : Var Γ a), find (σ.map (Option.map f)) x = (find σ x).map f
  | _, _, [], x => by cases x <;> rfl
  | _, _, _ :: _, .here => rfl
  | _, _, _ :: σ, .there x => find_map f σ x

/-- `Σ cs · y + k`. The innermost unknown comes first. Missing coefficients are 0. -/
structure Lin where
  cs : List Nat
  k : Nat
  deriving DecidableEq, Repr

def dotN : List Nat → List Nat → Nat
  | c :: cs, y :: ys => c * y + dotN cs ys
  | _, _ => 0

def addN : List Nat → List Nat → List Nat
  | c :: cs, d :: ds => (c + d) :: addN cs ds
  | [], ds => ds
  | cs, [] => cs

theorem dotN_nil (cs : List Nat) : dotN cs [] = 0 := by cases cs <;> rfl

theorem dotN_addN : ∀ (cs ds ys : List Nat), dotN (addN cs ds) ys = dotN cs ys + dotN ds ys
  | [], ds, ys => (Nat.zero_add _).symm
  | _ :: _, [], ys => (Nat.add_zero _).symm
  | _ :: _, _ :: _, [] => rfl
  | c :: cs, d :: ds, y :: ys => by simp only [addN, dotN, dotN_addN cs ds ys, Nat.add_mul]; omega

namespace Lin

/-- Its number at the private numbers `ys`, the innermost first. -/
def number (d : Lin) (ys : List Nat) : Nat := dotN d.cs ys + d.k
def add (d e : Lin) : Lin := ⟨addN d.cs e.cs, d.k + e.k⟩
def succ (d : Lin) : Lin := ⟨d.cs, d.k + 1⟩
/-- The same under one more unknown. -/
def shift (d : Lin) : Lin := ⟨0 :: d.cs, d.k⟩
/-- The innermost unknown. -/
def last : Lin := ⟨[1], 0⟩

theorem number_add (d e : Lin) (ys : List Nat) : (d.add e).number ys = d.number ys + e.number ys := by simp only [number, add, dotN_addN]; omega
theorem number_shift (d : Lin) (y : Nat) (ys : List Nat) : d.shift.number (y :: ys) = d.number ys := by simp only [number, shift, dotN]; omega
theorem number_last (y : Nat) (ys : List Nat) : last.number (y :: ys) = y := by simp only [number, last, dotN]; omega

end Lin

/-! ## Reading a sum

The same reader for both: `Lin` for the rows and `Nat` for the witness. -/

/-- What a reader of sums needs. -/
structure Ops (α : Type) where
  zero : α
  succ : α → α
  add : α → α → α

def lins : Ops Lin := ⟨⟨[], 0⟩, .succ, .add⟩
def nats : Ops Nat := ⟨0, (· + 1), (· + ·)⟩

variable {α : Type}

/-- **The reader of sums**: `R ::= variable | zero | succ R | R + R | let x := R; R`. A name for something else is unknown, and that matters only where it is used. -/
def sum (o : Ops α) : {Δ : Ctx} → {c : Ty} → List (Option α) → Tm Δ c → Option α
  | _, _, σ, .var x => find σ x
  | _, _, _, .nzero => some o.zero
  | _, _, σ, .succ e => (sum o σ e).map o.succ
  | _, _, σ, .recNat e z (.succ (.var .here)) => match sum o σ e, sum o σ z with
    | some d, some d' => some (o.add d d')
    | _, _ => none
  | _, _, σ, .let_ e body => sum o (sum o σ e :: σ) body
  | _, _, _, _ => none

/-- The numbers of a sum are those of its `Lin`. -/
theorem sum_nats (ys : List Nat) {Δ : Ctx} {c : Ty} (e : Tm Δ c) (σ : List (Option Lin)) :
    sum nats (σ.map (Option.map (·.number ys))) e = (sum lins σ e).map (·.number ys) := by
  fun_induction sum lins σ e with
  | case1 _ _ σ x => exact find_map _ σ x
  | case2 => rfl
  | case3 _ σ e ih =>
    rw [sum, ih]
    cases sum lins σ e <;> rfl
  | case4 _ σ e z d d' hd' hd ih ih' =>
    rw [sum, ih, ih', hd, hd']
    exact congrArg some (Lin.number_add d d' ys).symm
  | case5 _ σ e z hn ih ih' =>
    rw [sum, ih, ih']
    cases h : sum lins σ e with
    | none => rfl
    | some d => cases h' : sum lins σ z with
      | none => rfl
      | some d' => exact (hn d d' h h').elim
  | case6 _ _ _ σ e body ih ih' => rw [sum, ih]; exact ih'
  | case7 _ _ σ e h1 h2 h3 h4 h5 => 
    rw [sum]
    · rfl
    all_goals assumption

section Meaning

variable {Δ : Ctx} {ρ : Env Δ} {σ : List (Option Nat)}

/-- Where the variable has a total value and something is known of it, that is its number. -/
def Tells (ρ : Env Δ) (σ : List (Option Nat)) : Prop := ∀ {a : Ty} (x : Var Δ a) (m : Nat), find σ x = some m → Total (ρ.get x) → (ρ.get x).num? = some m
/-- What is known of the variable, it is. -/
def Gives (ρ : Env Δ) (σ : List (Option Nat)) : Prop := ∀ {a : Ty} (x : Var Δ a) (m : Nat), find σ x = some m → (ρ.get x).num? = some m

theorem Tells.cons (h : Tells ρ σ) {b : Ty} {u : Val b} {m : Option Nat} (hu : ∀ n, m = some n → Total u → u.num? = some n) : Tells (.cons u ρ) (m :: σ)
  | _, .here, n, hn, ht => hu n hn ht
  | _, .there x, n, hn, ht => h x n hn ht

theorem Gives.cons (h : Gives ρ σ) {b : Ty} {u : Val b} {m : Option Nat} (hu : ∀ n, m = some n → u.num? = some n) : Gives (.cons u ρ) (m :: σ)
  | _, .here, n, hn => hu n hn
  | _, .there x, n, hn => h x n hn

end Meaning

/-- **What is read of a sum is right.** -/
theorem sum_sound {Δ : Ctx} {c : Ty} (e : Tm Δ c) (σ : List (Option Nat)) : ∀ {ρ : Env Δ} {m : Nat} {v : Val c}, Tells ρ σ → sum nats σ e = some m → Total v → Derives ρ e v → v.num? = some m := by
  fun_induction sum nats σ e with
  | case1 _ _ σ x =>
    intro ρ m v hσ h hv hd
    cases hv.le_eq (Derives.var_iff.mp hd)
    exact hσ x m h hv
  | case2 =>
    intro ρ m v _ h hv hd
    cases h; cases hv.le_eq (Derives.nzero_iff.mp hd); rfl
  | case3 _ σ e ih =>
    intro ρ m v hσ h hv hd
    obtain ⟨n, hn, rfl⟩ := Option.map_eq_some_iff.mp h
    rcases Derives.succ_iff.mp hd with rfl | ⟨w, rfl, hw⟩
    · cases hv
    · show w.num?.map (· + 1) = _
      rw [ih hσ hn (Total.succ_iff.mp hv) hw]; rfl
  | case4 _ σ e z d d' hd' hd ih ih' =>
    intro ρ m v hσ h hv hs
    cases h
    obtain ⟨i, j, hi, hj, rfl⟩ := Cleap.Source.Recursion.add_total hs hv
    have h1 := ih hσ hd (Total.ofNat i) hi
    have h2 := ih' hσ hd' (Total.ofNat j) hj
    rw [num?_ofNat] at h1 h2 ⊢
    cases h1; cases h2
    exact congrArg some (Nat.add_comm _ _)
  | case5 => intro _ _ _ _ h; cases h
  | case6 _ _ _ σ e body ih ih' =>
    intro ρ m v hσ h hv hd
    obtain ⟨u, hu, hb⟩ := Derives.let_iff.mp hd
    exact ih' (hσ.cons fun n hn ht => ih hσ hn ht hu) h hv hb
  | case7 => intro _ _ _ _ h; cases h

/-- **And the sum has it as a value.** -/
theorem sum_derives {Δ : Ctx} {c : Ty} (e : Tm Δ c) (σ : List (Option Nat)) : ∀ {ρ : Env Δ} {m : Nat}, Gives ρ σ → sum nats σ e = some m → ∃ v : Val c, v.num? = some m ∧ Derives ρ e v := by
  fun_induction sum nats σ e with
  | case1 _ _ σ x => exact fun hσ h => ⟨_, hσ x _ h, Derives.var_iff.mpr (Le.refl _)⟩
  | case2 => exact fun _ h => by cases h; exact ⟨.nzero, rfl, .nzero⟩
  | case3 _ σ e ih =>
    intro ρ m hσ h
    obtain ⟨n, hn, rfl⟩ := Option.map_eq_some_iff.mp h
    obtain ⟨v, h1, h2⟩ := ih hσ hn
    exact ⟨.succ v, by show v.num?.map (· + 1) = _; rw [h1]; rfl, .succ h2⟩
  | case4 _ σ e z d d' hd' hd ih ih' =>
    intro ρ m hσ h
    cases h
    obtain ⟨_, h1, h2⟩ := ih hσ hd
    obtain ⟨_, h3, h4⟩ := ih' hσ hd'
    cases eq_ofNat_of_num? h1; cases eq_ofNat_of_num? h3
    exact ⟨.ofNat (d' + d), by rw [num?_ofNat]; exact congrArg some (Nat.add_comm d' d), Cleap.Source.Recursion.add_derives h2 h4⟩
  | case5 => intro _ _ _ h; cases h
  | case6 _ _ σ a e body ih ih' =>
    intro ρ m hσ h
    -- A name of which nothing is known is left undefined, since the rest doesn't need it.
    obtain ⟨u, hu, hi⟩ : ∃ u, Derives ρ e u ∧ ∀ n, sum nats σ e = some n → u.num? = some n := by
      cases hn : sum nats σ e with
      | none => exact ⟨.bot, .bot, nofun⟩
      | some n =>
        obtain ⟨u, h1, h2⟩ := ih hσ hn
        exact ⟨u, h2, fun _ h => by cases h; exact h1⟩
    obtain ⟨v, h1, h2⟩ := ih' (hσ.cons hi) h
    exact ⟨v, h1, .let_ hu h2⟩
  | case7 => intro _ _ _ h; cases h

/-! ## The witness: the query's result at given numbers -/

/-- The terms of a guard at the numbers of the names. -/
def line (σ : List (Option Nat)) {Δ : Ctx} : List (Int × Var Δ .nat) → Option Int
  | [] => some 0
  | (c, x) :: ts => match find σ x, line σ ts with
    | some n, some s => some (c * n + s)
    | _, _ => none

/-- **The result of the query at the private numbers `us`**, the outermost first. All of them are used up, and there must be one for each unknown. -/
def eval : {Δ : Ctx} → {a : Ty} → List Nat → List (Option Nat) → Tm Δ a → Option Nat
  | _, _, u :: us, σ, .let_ (a := .nat) .free body => eval us (some u :: σ) body
  | _, _, [], _, .let_ (a := .nat) .free _ => none
  | _, _, us, σ, .let_ e body => eval us (sum nats σ e :: σ) body
  | _, _, us, σ, .guard (.atom r ts k) e => match line σ ts with
    | some s => if r.test (s + k) then eval us σ e else none
    | none => none
  | _, _, [], σ, e => sum nats σ e
  | _, _, _ :: _, _, _ => none

theorem line_gives {Δ : Ctx} {ρ : Env Δ} {σ : List (Option Nat)} (hσ : Gives ρ σ) : ∀ {ts : List (Int × Var Δ .nat)} {s : Int}, line σ ts = some s → linVal ρ ts = some s
  | [], _, h => h
  | (c, x) :: ts, s, h => by
    unfold line at h
    split at h
    · rename_i n r hn hr
      cases h
      exact linVal_cons.mpr ⟨n, r, eq_ofNat_of_num? (hσ x n hn), line_gives hσ hr, rfl⟩
    · cases h

/-- **What `eval` gives is the result there**, in the order in which the query binds its unknowns. -/
theorem eval_at {Δ : Ctx} {a : Ty} (us : List Nat) (σ : List (Option Nat)) (e : Tm Δ a) : ∀ {ρ : Env Δ} {m : Nat}, Gives ρ σ → eval us σ e = some m → ∃ v : Val a, v.num? = some m ∧ At us ρ e v := by
  fun_induction eval us σ e with
  | case1 _ _ u us σ body ih => exact fun hσ h => ih (hσ.cons fun n hn => by cases hn; exact num?_ofNat u) h
  | case2 => intro _ _ _ h; cases h
  | case3 _ _ us σ b e body hne hne' ih =>
    intro ρ m hσ h
    obtain ⟨u, hu, hi⟩ : ∃ u, Derives ρ e u ∧ ∀ n, sum nats σ e = some n → u.num? = some n := by
      cases hn : sum nats σ e with
      | none => exact ⟨.bot, .bot, nofun⟩
      | some n =>
        obtain ⟨u, h1, h2⟩ := sum_derives e σ hσ hn
        exact ⟨u, h2, fun _ h => by cases h; exact h1⟩
    obtain ⟨v, h1, h2⟩ := ih (hσ.cons hi) h
    refine ⟨v, h1, ?_⟩
    cases us with
    | nil => unfold At at h2 ⊢; exact .let_ hu h2
    | cons w us =>
      rw [At.eq_3 _ _ _ _ _ _ _ _ _ fun body' hb he h' => hne w us body' rfl hb he h']
      exact ⟨u, hu, h2⟩
  | case4 _ _ us σ r ts k e s hs ht ih =>
    intro ρ m hσ h
    obtain ⟨v, h1, h2⟩ := ih hσ h
    have hc : Derives ρ (.atom r ts k) .one := Derives.atom_one_iff.mpr ⟨s, line_gives hσ hs, ht⟩
    refine ⟨v, h1, ?_⟩
    cases us with
    | nil => unfold At at h2 ⊢; exact .guard hc h2
    | cons => exact ⟨hc, h2⟩
  | case5 => intro _ _ _ h; cases h
  | case6 => intro _ _ _ h; cases h
  | case7 _ _ σ e _ _ _ =>
    intro ρ m hσ h
    obtain ⟨v, h1, h2⟩ := sum_derives e σ hσ h
    exact ⟨v, h1, by unfold At; exact h2⟩
  | case8 => intro _ _ _ h; cases h

/-! ## The rows -/

/-- `c · cs + zs`. -/
def scale (c : Int) : List Nat → List Int → List Int
  | d :: ds, z :: zs => (c * d + z) :: scale c ds zs
  | d :: ds, [] => (c * d) :: scale c ds []
  | [], zs => zs

theorem dot_nil (cs : List Int) : dot cs [] = 0 := by cases cs <;> rfl

theorem dot_scale (c : Int) : ∀ (ds : List Nat) (zs : List Int) (ys : List Nat), dot (scale c ds zs) ys = c * dotN ds ys + dot zs ys
  | [], zs, ys => by simp [scale, dotN]
  | d :: ds, zs, [] => by simp [dot_nil, dotN]
  | d :: ds, z :: zs, y :: ys => by
    simp only [scale, dot, dotN, dot_scale c ds zs ys, Int.natCast_add, Int.natCast_mul, Int.mul_add, Int.add_mul, Int.mul_assoc]; omega
  | d :: ds, [], y :: ys => by
    have := dot_scale c ds [] ys
    simp only [scale, dot, dotN, this, Int.natCast_add, Int.natCast_mul, Int.mul_add, Int.mul_assoc]; omega

/-- The terms of a guard as coefficients of the `n` unknowns and a constant. -/
def row (n : Nat) (σ : List (Option Lin)) {Δ : Ctx} : List (Int × Var Δ .nat) → Option (List Int × Int)
  | [] => some (List.replicate n 0, 0)
  | (c, x) :: ts => match find σ x, row n σ ts with
    | some d, some (cs, k) => some (scale c d.cs cs, c * d.k + k)
    | _, _ => none

/-- The rows of one guard, the last one first. -/
def cons (g : Nat) (cs : List Int) (k : Int) : Rel → List Con
  | .le => [⟨g, cs, k⟩]
  | .eq => [⟨g, cs.map (-·), -k⟩, ⟨g, cs, k⟩]

def shiftCon (c : Con) : Con := { c with cs := 0 :: c.cs }

/-- What the search needs, and the result. -/
structure Plan where
  unknowns : Nat
  rows : List Con
  result : Lin
  deriving DecidableEq, Repr

/-- **The reader of queries.** `n` unknowns are bound and `g - 1` guards read. `σ` says what the names stand for, and `acc` has the rows so far, the last one first. -/
def plan : {Δ : Ctx} → {a : Ty} → (n g : Nat) → List (Option Lin) → List Con → Tm Δ a → Option Plan
  | _, _, n, g, σ, acc, .let_ (a := .nat) .free body => plan (n + 1) g (some .last :: σ.map (Option.map .shift)) (acc.map shiftCon) body
  | _, _, n, g, σ, acc, .let_ e body => plan n g (sum lins σ e :: σ) acc body
  | _, _, n, g, σ, acc, .guard (.atom r ts k) e => match row n σ ts with
    | some (cs, k') => plan n (g + 1) σ (cons g cs (k' + k) r ++ acc) e
    | none => none
  | _, _, n, _, σ, acc, e => (sum lins σ e).map fun d => ⟨n, acc.reverse, d⟩

/-- The names' numbers at the private numbers `ys`, the innermost first. -/
def at_ (ys : List Nat) (σ : List (Option Lin)) : List (Option Nat) := σ.map (Option.map (·.number ys))

theorem at_cons (y : Nat) (ys : List Nat) (σ : List (Option Lin)) : at_ (y :: ys) (some .last :: σ.map (Option.map .shift)) = some y :: at_ ys σ := by
  simp only [at_, List.map_cons, Option.map_some, Lin.number_last, List.map_map]
  refine congrArg _ (List.map_congr_left fun d _ => ?_)
  cases d <;> simp [Lin.number_shift]

theorem line_row {n : Nat} {σ : List (Option Lin)} {ys : List Nat} {Δ : Ctx} : ∀ {ts : List (Int × Var Δ .nat)} {cs : List Int} {k : Int},
    row n σ ts = some (cs, k) → line (at_ ys σ) ts = some (dot cs ys + k)
  | [], _, _, h => by cases h; simp [line, LeastPoint.dot_zeros]
  | (c, x) :: ts, cs, k, h => by
    unfold row at h
    split at h
    · rename_i d cs' k' hd hr
      cases h
      unfold line
      rw [show find (at_ ys σ) x = _ from find_map _ σ x, hd, line_row hr]
      simp only [Option.map_some, dot_scale, Lin.number, Int.natCast_add, Int.mul_add]
      exact congrArg some (by omega)
    · cases h

theorem sol_append {gs hs : List Con} {ys : List Nat} : Sol (gs ++ hs) ys ↔ Sol gs ys ∧ Sol hs ys := by simp only [Sol, List.mem_append, or_imp, forall_and]

theorem sol_shift {gs : List Con} {y : Nat} {ys : List Nat} : Sol (gs.map shiftCon) (y :: ys) ↔ Sol gs ys := by
  have h (c : Con) : (shiftCon c).holds (y :: ys) = c.holds ys := by simp [Con.holds, shiftCon, dot]
  simp only [Sol, List.mem_map, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂, h]

/-- The rows of a guard hold exactly where the guard does. -/
theorem sol_cons {g : Nat} {cs : List Int} {k : Int} {r : Rel} {ys : List Nat} : Sol (cons g cs k r) ys ↔ r.test (dot cs ys + k) = true := by
  cases r with
  | le => simp [Sol, cons, Con.holds, Rel.test]
  | eq =>
    simp only [Sol, cons, Con.holds, Rel.test, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, LeastPoint.dot_neg, decide_eq_true_eq]
    exact ⟨fun ⟨_, _⟩ => by omega, fun _ => ⟨by omega, by omega⟩⟩

theorem sol_reverse {gs : List Con} {ys : List Nat} : Sol gs.reverse ys ↔ Sol gs ys := by simp only [Sol, List.mem_reverse]

/-- **A result of the query is one of the plan**, at numbers that satisfy all rows. -/
theorem plan_sound {Δ : Ctx} {a : Ty} (n g : Nat) (σ : List (Option Lin)) (acc : List Con) (e : Tm Δ a) : ∀ {p : Plan} {ρ : Env Δ} {v : Val a} {ys : List Nat},
    plan n g σ acc e = some p → ys.length = n → Tells ρ (at_ ys σ) → Sol acc ys → Total v → Derives ρ e v →
      ∃ zs : List Nat, zs.length = p.unknowns ∧ Sol p.rows zs ∧ v.num? = some (p.result.number zs) := by
  fun_induction plan n g σ acc e with
  | case1 _ _ n g σ acc body ih =>
    intro p ρ v ys h hl hσ ha hv hd
    obtain ⟨u, _, hd⟩ := Derives.let_iff.mp hd
    refine ih (ys := u.num?.getD 0 :: ys) h (congrArg (· + 1) hl) ?_ (sol_shift.mpr ha) hv hd
    rw [at_cons]
    refine hσ.cons fun m hm ht => ?_
    obtain ⟨k, rfl⟩ := ht.exists_ofNat
    cases hm
    rw [num?_ofNat]; rfl
  | case2 _ _ n g σ acc b e body _ ih =>
    intro p ρ v ys h hl hσ ha hv hd
    obtain ⟨u, hu, hd⟩ := Derives.let_iff.mp hd
    refine ih h hl (hσ.cons fun m hm ht => sum_sound e (at_ ys σ) hσ ?_ ht hu) ha hv hd
    exact (sum_nats ys e σ).trans hm
  | case3 _ _ n g σ acc r ts k e cs k' hr ih =>
    intro p ρ v ys h hl hσ ha hv hd
    obtain ⟨hc, hd⟩ := (Derives.guard_iff.mp hd).resolve_left (by rintro rfl; cases hv)
    obtain ⟨s, hs, ht⟩ := Derives.atom_one_iff.mp hc
    refine ih h hl hσ (sol_append.mpr ⟨sol_cons.mpr ?_, ha⟩) hv hd
    have : ∀ {ts : List (Int × Var _ .nat)} {s t : Int}, linVal ρ ts = some s → line (at_ ys σ) ts = some t → s = t := by
      intro ts
      induction ts with
      | nil => intro s t h h'; cases h; cases h'; rfl
      | cons q ts ih =>
        intro s t h h'
        obtain ⟨m, s', hm, hs', rfl⟩ := linVal_cons.mp h
        unfold line at h'
        split at h'
        · rename_i n' t' hn ht'
          cases h'
          have := hσ q.2 n' hn (by rw [hm]; exact Total.ofNat m)
          rw [hm, num?_ofNat] at this; cases this
          rw [ih hs' ht']
        · cases h'
    rw [show dot cs ys + (k' + k) = s + k by rw [this hs (line_row hr)]; omega]
    exact ht
  | case4 => intro _ _ _ _ h; cases h
  | case5 _ _ n g σ acc e _ _ _ =>
    intro p ρ v ys h hl hσ ha hv hd
    obtain ⟨d, hs, rfl⟩ := Option.map_eq_some_iff.mp h
    exact ⟨ys, hl, sol_reverse.mpr ha, sum_sound e (at_ ys σ) hσ ((sum_nats ys e σ).trans (by rw [hs]; rfl)) hv hd⟩

/-- **At numbers that satisfy the rows, `eval` gives the plan's result.** -/
theorem eval_plan {Δ : Ctx} {a : Ty} (n g : Nat) (σ : List (Option Lin)) (acc : List Con) (e : Tm Δ a) : ∀ {p : Plan} {us ys : List Nat},
    plan n g σ acc e = some p → us.length + n = p.unknowns → Sol p.rows (us.reverse ++ ys) →
      Sol acc ys ∧ eval us (at_ ys σ) e = some (p.result.number (us.reverse ++ ys)) := by
  have bound : ∀ {Δ : Ctx} {a : Ty} (n g : Nat) (σ : List (Option Lin)) (acc : List Con) (e : Tm Δ a) {p : Plan}, plan n g σ acc e = some p → n ≤ p.unknowns := by
    intro Δ a n g σ acc e
    fun_induction plan n g σ acc e with
    | case1 _ _ n g σ acc body ih => exact fun h => Nat.le_of_succ_le (ih h)
    | case2 _ _ n g σ acc b e body _ ih => exact ih
    | case3 _ _ n g σ acc r ts k e cs k' hr ih => exact ih
    | case4 => exact fun h => nomatch h
    | case5 =>
      intro p h
      obtain ⟨_, _, rfl⟩ := Option.map_eq_some_iff.mp h
      exact Nat.le_refl _
  fun_induction plan n g σ acc e with
  | case1 _ _ n g σ acc body ih =>
    intro p us ys h hl hs
    cases us with
    | nil => have := bound _ _ _ _ _ h; simp only [List.length_nil] at hl; exfalso; omega
    | cons u us =>
      rw [List.reverse_cons, List.append_assoc] at hs ⊢
      obtain ⟨h1, h2⟩ := ih (us := us) (ys := u :: ys) h (by simp only [List.length_cons] at hl; omega) hs
      rw [at_cons] at h2
      exact ⟨sol_shift.mp h1, h2⟩
  | case2 _ _ n g σ acc b e body hne ih =>
    intro p us ys h hl hs
    obtain ⟨h1, h2⟩ := ih h hl hs
    refine ⟨h1, ?_⟩
    rw [eval]
    · rw [← h2]; exact congrArg (fun d => eval us (d :: at_ ys σ) body) (sum_nats ys e σ)
    · exact fun _ _ body' _ => hne body'
    · exact fun body' _ => hne body'
  | case3 _ _ n g σ acc r ts k e cs k' hr ih =>
    intro p us ys h hl hs
    obtain ⟨h1, h2⟩ := ih h hl hs
    obtain ⟨h1, h3⟩ := sol_append.mp h1
    refine ⟨h3, ?_⟩
    rw [eval, line_row hr]
    simp only
    rw [ite_eq_left (by rw [Int.add_assoc]; exact sol_cons.mp h1), h2]
  | case4 => intro _ _ _ h; cases h
  | case5 _ _ n g σ acc e h1 h2 h3 =>
    intro p us ys h hl hs
    obtain ⟨d, hd, rfl⟩ := Option.map_eq_some_iff.mp h
    obtain rfl : us = [] := List.eq_nil_of_length_eq_zero (by simp only at hl; omega)
    refine ⟨sol_reverse.mp hs, ?_⟩
    rw [eval]
    · exact (sum_nats ys e σ).trans (by rw [hd]; rfl)
    · exact h1
    · exact h2
    · exact h3

theorem total_of_num? {a : Ty} {v : Val a} {n : Nat} (h : v.num? = some n) : Total v := by
  cases a with
  | nat => rw [eq_ofNat_of_num? h]; exact Total.ofNat n
  | _ => cases v <;> cases h

/-- What the query asks, as rows: the query has a result exactly where some numbers satisfy them. -/
theorem plan_iff {Δ : Ctx} {a : Ty} {σ : List (Option Lin)} {e : Tm Δ a} {p : Plan} (hp : plan 0 1 σ [] e = some p) {ρ : Env Δ} (hσ : Gives ρ (at_ [] σ)) :
    (∃ v : Val a, Total v ∧ Derives ρ e v) ↔ ∃ zs : List Nat, zs.length = p.unknowns ∧ Sol p.rows zs := by
  constructor
  · intro ⟨v, hv, hd⟩
    obtain ⟨zs, h1, h2, _⟩ := plan_sound 0 1 σ [] e hp (ys := []) rfl (fun x m h _ => hσ x m h) (fun _ h => nomatch h) hv hd
    exact ⟨zs, h1, h2⟩
  · intro ⟨zs, h1, h2⟩
    obtain ⟨_, h3⟩ := eval_plan 0 1 σ [] e (us := zs.reverse) (ys := []) hp (by rw [List.length_reverse]; exact h1) (by rw [List.reverse_reverse, List.append_nil]; exact h2)
    obtain ⟨v, h4, h5⟩ := eval_at zs.reverse _ e hσ h3
    exact ⟨v, total_of_num? h4, h5.derives⟩

/-! ## How large the numbers get -/

/-- All coefficients and the constant together. No single one is more. -/
def Lin.weight (d : Lin) : Nat := d.cs.sum + d.k

theorem sum_addN : ∀ cs ds : List Nat, (addN cs ds).sum = cs.sum + ds.sum
  | [], ds => (Nat.zero_add _).symm
  | _ :: _, [] => (Nat.add_zero _).symm
  | c :: cs, d :: ds => by simp only [addN, List.sum_cons, sum_addN cs ds]; omega

/-- The parts of a sum, a name counted once. -/
def parts : {Δ : Ctx} → {c : Ty} → Tm Δ c → Nat
  | _, _, .succ e => parts e + 1
  | _, _, .recNat e z _ => parts e + parts z + 1
  | _, _, .let_ e body => parts e + parts body
  | _, _, _ => 0

/-- **A sum of `s` parts weighs at most `2 ^ s` times as much as its heaviest name.** So its coefficients have at most `s` binary digits more, however often a name is doubled. -/
theorem weight_sum {Δ : Ctx} {c : Ty} (e : Tm Δ c) (σ : List (Option Lin)) : ∀ {w : Nat} {d : Lin}, 0 < w → (∀ d', some d' ∈ σ → d'.weight ≤ w) → sum lins σ e = some d → d.weight ≤ w * 2 ^ parts e := by
  have mem : ∀ {Δ : Ctx} {c : Ty} (σ : List (Option Lin)) (x : Var Δ c) (d : Lin), find σ x = some d → some d ∈ σ := by
    intro Δ c σ x d h
    induction x generalizing σ with
    | here => cases σ with
      | nil => cases h
      | cons => exact List.mem_cons.mpr (.inl h.symm)
    | there x ih => cases σ with
      | nil => cases h
      | cons => exact List.mem_cons_of_mem _ (ih _ h)
  fun_induction sum lins σ e with
  | case1 _ _ σ x => intro w d _ hσ h; simpa [parts] using hσ d (mem σ x d h)
  | case2 => intro w d _ _ h; cases h; exact Nat.zero_le _
  | case3 _ σ e ih =>
    intro w d hw hσ h
    obtain ⟨d, hd, rfl⟩ := Option.map_eq_some_iff.mp h
    have h1 := ih hw hσ hd
    have h2 : 0 < w * 2 ^ parts e := Nat.mul_pos hw (Nat.two_pow_pos _)
    simp only [parts, Nat.pow_succ, ← Nat.mul_assoc]
    have : (Ops.succ lins d).weight = d.weight + 1 := rfl
    omega
  | case4 _ σ e z d d' hd' hd ih ih' =>
    intro w d'' hw hσ h
    cases h
    have h1 := ih hw hσ hd
    have h2 := ih' hw hσ hd'
    have h3 : (lins.add d d').weight = d.weight + d'.weight := by show (addN d.cs d'.cs).sum + (d.k + d'.k) = d.cs.sum + d.k + (d'.cs.sum + d'.k); rw [sum_addN]; omega
    have h4 : w * 2 ^ parts e ≤ w * 2 ^ (parts e + parts z) := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) (by omega))
    have h5 : w * 2 ^ parts z ≤ w * 2 ^ (parts e + parts z) := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) (by omega))
    simp only [parts, Nat.pow_succ, ← Nat.mul_assoc]
    omega
  | case5 => intro _ _ _ _ h; cases h
  | case6 _ _ σ a e body ih ih' =>
    intro w d hw hσ h
    have h1 : w ≤ w * 2 ^ parts e := Nat.le_mul_of_pos_right _ (Nat.two_pow_pos _)
    have := ih' (w := w * 2 ^ parts e) (Nat.lt_of_lt_of_le hw h1) (fun d' hm => by
      rcases List.mem_cons.mp hm with hm | hm
      · exact ih hw hσ hm.symm
      · exact Nat.le_trans (hσ d' hm) h1) h
    simp only [parts, Nat.pow_add, ← Nat.mul_assoc]
    exact this
  | case7 => intro _ _ _ _ h; cases h

end Cleap.Bridge.M163Plan
