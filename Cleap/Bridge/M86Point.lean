import Cleap.Bridge.M50Numbers
import Cleap.Bridge.M66Width

/-!
# Cleap.Bridge.M86Point: a limit on the numbers that the check of a point makes (step M86, an experiment)

doc/TASK-LEAN-AFTER-811.md M86; doc/reports/REPORT-M86.md. Step M50 checks proposed numbers on the original term in binary. Its products can be as long as a coefficient and a number together. Here the length
of each sum is estimated first, from the lengths of its factors (step M66's `Column`), and a sum that may pass a limit isn't formed. **No rule, table or command reads this module.**

* `verdict`: what step M50's check says: the result, the first guard that refuses, or that there is no result to read.
* `Reply`: that verdict, or `wide`, with the place and the estimate. **`wide` says nothing about the point.**
* `check`: the guards in order. A guard is estimated only when all before it hold, so an earlier refusal is never hidden by a later number.
* `check_done`: a verdict is that of step M50. `check_first`: before a guard that is too wide none refuses. `check_need`, `check_more`: a limit that is high enough always gives a verdict, and a higher one keeps it.
* `made`, `made_fits`: every product and running sum that the check makes, and none is longer than the limit, however it ends. `load_tight`: how far an estimate can be too long. `load_given`: how long it can be at all.
* `bits`: the length of a number. The kernel works it out much faster than `Nat.log2` (`bits_eq`: it is the same).
* `check_derives`: what a client gets.

Outside the limit: the numbers as they are given (reading them, and `Nums` from source values), their lengths, and the search that proposes them.
-/

namespace Cleap.Bridge.M86Point

open Cleap.Source (Ctx Ty Tm Var Val Env Derives)
open Cleap.Bridge.AbsRules (Atom leadAtoms)
open Cleap.Bridge.SumFibre (afterLead sumView?)
open Cleap.Bridge.ValueAnswer (firstNot?)
open Cleap.Bridge.M50Numbers
open Cleap.Bridge.M66Width (Column size exponent)

/-! ## Replies -/

inductive Verdict where
  /-- The guards hold, and this is the result. -/
  | value (n : Nat)
  /-- The first guard that doesn't hold, counted from 1. -/
  | guard (i : Nat)
  /-- The term has no result that this check reads. -/
  | unread
  deriving DecidableEq, Repr

inductive Place where
  | guard (i : Nat)
  | result
  deriving DecidableEq, Repr

inductive Reply where
  | done (v : Verdict)
  /-- The sum at this place may need so many digits, and more than allowed. **The point is neither accepted nor refused.** -/
  | wide (place : Place) (bits : Nat)
  deriving DecidableEq, Repr

/-- What step M50 says of a point. -/
def verdict (us : List Nat) {Γ : Ctx} (ns : Nums Γ) (e : Tm Γ .nat) : Verdict :=
  match failsAt? us ns e with
  | some i => .guard i
  | none => match numberAt? us ns e with
    | some n => .value n
    | none => .unread

/-! ## Lengths, fast

Lean's kernel has no short way for `Nat.log2`: it halves the number once for each digit. Here it halves the number of digits instead. -/

/-- The length of `x`, if `x < 2 ^ 2 ^ k`. -/
def below : (k x : Nat) → Nat
  | 0, x => x
  | k + 1, x => match x / 2 ^ 2 ^ k with
    | 0 => below k x
    | h + 1 => 2 ^ k + below k (h + 1)

/-- The first `k` from here on for which that holds, among this many. -/
def range (x : Nat) : (fuel k : Nat) → Option Nat
  | 0, _ => none
  | fuel + 1, k => if x < 2 ^ 2 ^ k then some k else range x fuel (k + 1)

/-- With at most `2 ^ t` digits this ends at once. Longer numbers lose that many digits in each turn. -/
def bitsBy (t : Nat) : (fuel x : Nat) → Nat
  | 0, x => size x
  | fuel + 1, x => match range x (t + 1) 0 with
    | some k => below k x
    | none => match x / 2 ^ 2 ^ t with
      | 0 => size x
      | h + 1 => 2 ^ t + bitsBy t fuel (h + 1)

/-- The number of binary digits. The kernel works out no power of 2 with an exponent above `2 ^ 24` in one step. -/
def bits (x : Nat) : Nat := bitsBy 24 1000 x

theorem size_div {x m : Nat} (h : x / 2 ^ m ≠ 0) : size x = m + size (x / 2 ^ m) := by
  have hp := Nat.two_pow_pos m
  apply Nat.le_antisymm
  · rw [M66Width.size_le, Nat.pow_add, Nat.mul_comm]
    exact (Nat.div_lt_iff_lt_mul hp).mp (M66Width.lt_size _)
  · have h1 : m < size x := by
      apply Nat.not_le.mp
      intro h'
      exact h (Nat.div_eq_of_lt (M66Width.size_le.mp h'))
    have h2 : size (x / 2 ^ m) ≤ size x - m := by
      rw [M66Width.size_le, Nat.div_lt_iff_lt_mul hp, ← Nat.pow_add, Nat.sub_add_cancel (Nat.le_of_lt h1)]
      exact M66Width.lt_size x
    omega

theorem below_eq : ∀ {k x : Nat}, x < 2 ^ 2 ^ k → below k x = size x
  | 0, x, h => by
    have h : x < 2 := h
    match x, h with
    | 0, _ => rfl
    | 1, _ => rfl
  | k + 1, x, h => by
    unfold below
    split
    · rename_i h0
      have h1 := (Nat.div_lt_iff_lt_mul (y := 1) (Nat.two_pow_pos _)).mp (by rw [h0]; exact Nat.one_pos)
      rw [Nat.one_mul] at h1
      exact below_eq h1
    · rename_i d hd
      have h1 : x / 2 ^ 2 ^ k < 2 ^ 2 ^ k := by
        rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _), ← Nat.pow_add, ← Nat.two_mul, Nat.mul_comm, ← Nat.pow_succ]; exact h
      rw [size_div (by rw [hd]; exact Nat.succ_ne_zero d), hd]
      rw [hd] at h1
      exact congrArg _ (below_eq h1)

theorem range_some {x : Nat} : ∀ {fuel k r : Nat}, range x fuel k = some r → x < 2 ^ 2 ^ r
  | 0, _, _, h => nomatch h
  | fuel + 1, k, r, h => by
    unfold range at h
    split at h
    · cases h; assumption
    · exact range_some h

theorem bitsBy_eq (t : Nat) : ∀ fuel x : Nat, bitsBy t fuel x = size x
  | 0, _ => rfl
  | fuel + 1, x => by
    unfold bitsBy
    split
    · rename_i h; exact below_eq (range_some h)
    · split
      · rfl
      · rename_i d hd
        rw [size_div (by rw [hd]; exact Nat.succ_ne_zero d), hd]
        exact congrArg _ (bitsBy_eq t fuel (d + 1))

/-- **The same length.** -/
theorem bits_eq (x : Nat) : bits x = size x := bitsBy_eq 24 1000 x

/-- Step M66's estimate for a product, and its column with one more product, by the fast lengths. -/
def prodBits (a b : Nat) : Nat := if a = 0 ∨ b = 0 then 0 else min (bits (a - 1) + bits b) (bits a + bits (b - 1))

def grow (c : Column) (m x : Int) : Column :=
  if m = 0 ∨ x = 0 then c else
  let w := prodBits m.natAbs x.natAbs
  if (0 ≤ m) = (0 ≤ x) then { c with pos := c.pos.more w } else { c with neg := c.neg.more w }

theorem grow_eq (c : Column) (m x : Int) : grow c m x = c.more m x := by
  have : prodBits m.natAbs x.natAbs = M66Width.prodSize m.natAbs x.natAbs := by unfold prodBits; simp only [bits_eq]; rfl
  unfold grow; rw [this]; rfl

/-! ## The estimate of a sum -/

section Sum

variable {Γ : Ctx} (ns : Nums Γ)

/-- The products of a sum by sign and length. None where an input isn't a number. No product is made. -/
def load : List (Int × Var Γ .nat) → Option Column
  | [] => some {}
  | (c, x) :: ts => match ns.get x, load ts with
    | some n, some s => some (grow s c n)
    | _, _ => none

/-- With the constant. -/
def loadWith (k : Int) (ts : List (Int × Var Γ .nat)) : Option Column := (load ns ts).map (grow · 1 k)

/-- The products and the running sums, as `linNum` makes them. -/
def sums : List (Int × Var Γ .nat) → List Int
  | [] => []
  | (c, x) :: ts => match ns.get x, linNum ns ts with
    | some n, some s => c * n :: (c * n + s) :: sums ts
    | _, _ => sums ts

def sumsWith (k : Int) (ts : List (Int × Var Γ .nat)) : List Int :=
  match linNum ns ts with
  | some s => (s + k) :: k :: sums ns ts
  | none => sums ns ts

variable {ns}

/-- The estimate exists where the sum does, and it bounds each number on the way. -/
theorem load_sum : ∀ ts : List (Int × Var Γ .nat),
    (∃ c s, load ns ts = some c ∧ linNum ns ts = some s ∧ c.Bounds s ∧ ∀ z ∈ sums ns ts, size z.natAbs ≤ c.bits) ∨ (load ns ts = none ∧ linNum ns ts = none)
  | [] => .inl ⟨{}, 0, rfl, rfl, ⟨0, 0, by unfold M66Width.Load.Bounds; decide, by unfold M66Width.Load.Bounds; decide, rfl⟩, nofun⟩
  | (c, x) :: ts => by
    unfold load linNum sums
    rcases load_sum ts with ⟨l, s, h1, h2, h3, h4⟩ | ⟨h1, h2⟩ <;> rw [h1, h2] <;> cases ns.get x with
    | none => exact .inr ⟨rfl, rfl⟩
    | some n => first
      | exact .inr ⟨rfl, rfl⟩
      | have hb : (grow l c n).Bounds _ := (grow_eq l c n).symm ▸ h3.more c n
        rw [Int.one_mul] at hb
        have hm := grow_eq l c n ▸ l.bits_more c n
        refine .inl ⟨_, _, rfl, rfl, hb, ?_⟩
        simp only [List.forall_mem_cons]
        exact ⟨hm.2, hb.size, fun z hz => Nat.le_trans (h4 z hz) hm.1⟩

theorem load_none {ts : List (Int × Var Γ .nat)} (k : Int) (h : loadWith ns k ts = none) : linNum ns ts = none := by
  rcases load_sum (ns := ns) ts with ⟨c, _, h1, _⟩ | ⟨_, h2⟩
  · unfold loadWith at h; rw [h1] at h; cases h
  · exact h2

/-- **No number of a sum is longer than the estimate**, the constant and the whole included. -/
theorem load_fits {ts : List (Int × Var Γ .nat)} {k : Int} {c : Column} (h : loadWith ns k ts = some c) :
    (∃ s, linNum ns ts = some s) ∧ ∀ z ∈ sumsWith ns k ts, size z.natAbs ≤ c.bits := by
  rcases load_sum (ns := ns) ts with ⟨l, s, h1, h2, h3, h4⟩ | ⟨h1, _⟩
  · unfold loadWith at h; rw [h1] at h; cases h
    have hb := grow_eq l 1 k ▸ h3.more 1 k
    have hm := grow_eq l 1 k ▸ l.bits_more 1 k
    rw [Int.one_mul] at hm
    rw [Int.one_mul, Int.one_mul, Int.add_comm] at hb
    unfold sumsWith; rw [h2]
    simp only [List.forall_mem_cons]
    exact ⟨⟨s, rfl⟩, hb.size, hm.2, fun z hz => Nat.le_trans (h4 z hz) hm.1⟩
  · unfold loadWith at h; rw [h1] at h; cases h

theorem load_within {w : Nat} : ∀ {ts : List (Int × Var Γ .nat)} {c : Column}, load ns ts = some c → (∀ t ∈ ts, ∀ n, ns.get t.2 = some n → size (t.1 * n).natAbs ≤ w) →
    c.Within (w + 1) ts.length
  | [], c, h, _ => by cases h; exact ⟨⟨Nat.zero_le _, Nat.le_refl _⟩, Nat.zero_le _, Nat.le_refl _⟩
  | (m, x) :: ts, c, h, hw => by
    unfold load at h
    split at h
    · rename_i n l hn hl
      cases h
      rw [grow_eq]
      exact (load_within hl fun t ht => hw t (List.mem_cons_of_mem _ ht)).more (hw (m, x) List.mem_cons_self n hn)
    · cases h

/-- **How far an estimate can be too long**: it passes the longest product, or the constant, by at most 1 and the length of the number of terms. -/
theorem load_tight {ts : List (Int × Var Γ .nat)} {k : Int} {c : Column} {w : Nat} (h : loadWith ns k ts = some c)
    (hw : ∀ t ∈ ts, ∀ n, ns.get t.2 = some n → size (t.1 * n).natAbs ≤ w) (hk : size k.natAbs ≤ w) : c.bits ≤ w + 1 + exponent (ts.length + 1) := by
  unfold loadWith at h
  cases hl : load ns ts with
  | none => rw [hl] at h; cases h
  | some l =>
    rw [hl] at h; cases h
    have hc := (load_within hl hw).more (m := 1) (x := k) (by rw [Int.one_mul]; exact hk)
    rw [← grow_eq] at hc
    exact Nat.max_le.mpr ⟨hc.1.bits, hc.2.bits⟩

theorem size_mul (a b : Nat) : size (a * b) ≤ size a + size b := by
  rw [M66Width.size_le, Nat.pow_add]
  exact Nat.mul_lt_mul'' (M66Width.lt_size a) (M66Width.lt_size b)

/-- **An estimate is never much longer than what was given**: with coefficients of `a` digits and numbers of `b`, it is at most `a + b + 1` and the length of the number of terms. -/
theorem load_given {ts : List (Int × Var Γ .nat)} {k : Int} {c : Column} {a b : Nat} (h : loadWith ns k ts = some c) (ha : ∀ t ∈ ts, size t.1.natAbs ≤ a)
    (hb : ∀ t ∈ ts, ∀ n, ns.get t.2 = some n → size n ≤ b) (hk : size k.natAbs ≤ a + b) : c.bits ≤ a + b + 1 + exponent (ts.length + 1) :=
  load_tight h (fun t ht n hn => by
    rw [Int.natAbs_mul, Int.natAbs_natCast]
    exact Nat.le_trans (size_mul _ _) (Nat.add_le_add (ha t ht) (hb t ht n hn))) hk

end Sum

/-! ## The check -/

section Check

variable {Γ : Ctx}

/-- The guards in order. None where all hold. -/
def guards (limit : Nat) (ns : Nums Γ) : Nat → List (Atom Γ) → Option Reply
  | _, [] => none
  | i, g :: gs => match loadWith ns g.k g.ts with
    | none => some (.done (.guard i))
    | some c => if limit < c.bits then some (.wide (.guard i) c.bits)
      else if atomHolds ns g then guards limit ns (i + 1) gs else some (.done (.guard i))

def result (limit : Nat) (ns : Nums Γ) (e : Tm Γ .nat) : Reply :=
  match sumView? e with
  | none => .done .unread
  | some d => match loadWith ns d.k d.ts with
    | none => .done .unread
    | some c => if limit < c.bits then .wide .result c.bits else match sumNum ns e with
      | some n => .done (.value n)
      | none => .done .unread

/-- **Step M50's check under a limit**, outermost binder first. -/
def check (limit : Nat) : List Nat → {Γ : Ctx} → Nums Γ → Tm Γ .nat → Reply
  | [], _, ns, e => match guards limit ns 1 (leadAtoms e) with
    | some r => r
    | none => result limit ns (afterLead e)
  | u :: us, _, ns, .let_ (a := .nat) .free body => check limit us (.cons (some u) ns) body
  | _ :: _, _, _, _ => .done .unread

/-! ## Its numbers -/

/-- What the guards make, up to the one where they stop. -/
def guardsMade (limit : Nat) (ns : Nums Γ) : List (Atom Γ) → List Int
  | [] => []
  | g :: gs => match loadWith ns g.k g.ts with
    | none => []
    | some c => if limit < c.bits then []
      else sumsWith ns g.k g.ts ++ if atomHolds ns g then guardsMade limit ns gs else []

def resultMade (limit : Nat) (ns : Nums Γ) (e : Tm Γ .nat) : List Int :=
  match sumView? e with
  | none => []
  | some d => match loadWith ns d.k d.ts with
    | none => []
    | some c => if limit < c.bits then [] else sumsWith ns d.k d.ts

/-- Every number that `check` makes from the given ones. -/
def made (limit : Nat) : List Nat → {Γ : Ctx} → Nums Γ → Tm Γ .nat → List Int
  | [], _, ns, e => guardsMade limit ns (leadAtoms e) ++ match guards limit ns 1 (leadAtoms e) with
    | some _ => []
    | none => resultMade limit ns (afterLead e)
  | u :: us, _, ns, .let_ (a := .nat) .free body => made limit us (.cons (some u) ns) body
  | _ :: _, _, _, _ => []

theorem guardsMade_fits {limit : Nat} {ns : Nums Γ} : ∀ gs : List (Atom Γ), ∀ z ∈ guardsMade limit ns gs, size z.natAbs ≤ limit
  | [], _, h => nomatch h
  | g :: gs, z, h => by
    unfold guardsMade at h
    split at h
    · cases h
    · rename_i c hc
      split at h
      · cases h
      · rename_i hb
        rcases List.mem_append.mp h with h | h
        · exact Nat.le_trans ((load_fits hc).2 z h) (Nat.not_lt.mp hb)
        · split at h
          · exact guardsMade_fits gs z h
          · cases h

theorem resultMade_fits {limit : Nat} {ns : Nums Γ} {e : Tm Γ .nat} : ∀ z ∈ resultMade limit ns e, size z.natAbs ≤ limit := by
  intro z h
  unfold resultMade at h
  split at h
  · cases h
  · split at h
    · cases h
    · rename_i c hc
      split at h
      · cases h
      · rename_i hb; exact Nat.le_trans ((load_fits hc).2 z h) (Nat.not_lt.mp hb)

/-- **However the check ends, it made no number longer than the limit.** -/
theorem made_fits {limit : Nat} : ∀ (us : List Nat) {Γ : Ctx} (ns : Nums Γ) (e : Tm Γ .nat), ∀ z ∈ made limit us ns e, size z.natAbs ≤ limit := by
  intro us Γ ns e
  fun_induction made limit us ns e with
  | case1 =>
    intro z hz
    rcases List.mem_append.mp hz with hz | hz
    · exact guardsMade_fits _ z hz
    · split at hz
      · cases hz
      · exact resultMade_fits z hz
  | case2 _ _ _ _ ih => exact ih
  | case3 => nofun

/-! ## Its verdict -/

/-- What a reply claims about the verdict `v` of step M50. -/
def Says (limit : Nat) (v : Verdict) : Reply → Prop
  | .done w => v = w
  | .wide p b => limit < b ∧ ∀ i, v = .guard i → ∃ j, p = .guard j ∧ j ≤ i

/-- What the guards claim about the first that fails. -/
def FirstIs (limit : Nat) (first : Option Nat) : Option Reply → Prop
  | none => first = none
  | some (.done v) => ∃ j, v = .guard j ∧ first = some j
  | some (.wide p b) => limit < b ∧ ∃ j, p = .guard j ∧ ∀ f, first = some f → j ≤ f

theorem guards_first {limit : Nat} {ns : Nums Γ} : ∀ (gs : List (Atom Γ)) (i : Nat), FirstIs limit (firstNot? (atomHolds ns) gs i) (guards limit ns i gs)
  | [], _ => rfl
  | g :: gs, i => by
    unfold guards firstNot?
    cases hl : loadWith ns g.k g.ts with
    | none =>
      have : atomHolds ns g = false := by unfold atomHolds; rw [load_none _ hl]
      rw [this]; exact ⟨i, rfl, rfl⟩
    | some c =>
      dsimp only
      by_cases hb : limit < c.bits
      · rw [ite_eq_left hb]
        refine ⟨hb, i, rfl, fun f hf => ?_⟩
        split at hf
        · exact Nat.le_of_succ_le (firstNot?_le hf)
        · cases hf; exact Nat.le_refl _
      · rw [ite_eq_right hb]
        cases atomHolds ns g with
        | false => exact ⟨i, rfl, rfl⟩
        | true => exact guards_first gs (i + 1)
where
  firstNot?_le {α : Type} {p : α → Bool} : ∀ {xs : List α} {i f : Nat}, firstNot? p xs i = some f → i ≤ f
    | [], _, _, h => nomatch h
    | x :: xs, i, f, h => by
      unfold firstNot? at h
      split at h
      · exact Nat.le_of_succ_le (firstNot?_le h)
      · cases h; exact Nat.le_refl _

theorem guards_more {limit more : Nat} (hm : limit ≤ more) {ns : Nums Γ} : ∀ {gs : List (Atom Γ)} {i : Nat}, (∀ p b, guards limit ns i gs ≠ some (.wide p b)) →
    guards more ns i gs = guards limit ns i gs
  | [], _, _ => rfl
  | g :: gs, i, h => by
    unfold guards at h ⊢
    split
    · rfl
    · rename_i c hc
      rw [hc] at h
      dsimp only at h
      split at h
      · exact absurd rfl (h _ _)
      · rename_i hb
        rw [ite_eq_right (fun h => hb (Nat.lt_of_le_of_lt hm h)), ite_eq_right hb]
        split
        · rename_i ha
          rw [ite_eq_left ha] at h
          exact guards_more hm h
        · rfl

theorem result_says {limit : Nat} {ns : Nums Γ} {e : Tm Γ .nat} : Says limit (match sumNum ns e with | some n => .value n | none => .unread) (result limit ns e) := by
  unfold result
  cases hd : sumView? e with
  | none => simp only [sumNum, hd]; rfl
  | some d =>
    dsimp only
    cases hl : loadWith ns d.k d.ts with
    | none => simp only [sumNum, hd, load_none _ hl, Option.map_none]; rfl
    | some c =>
      dsimp only
      by_cases hb : limit < c.bits
      · rw [ite_eq_left hb]
        exact ⟨hb, fun i hi => by split at hi <;> cases hi⟩
      · rw [ite_eq_right hb]
        cases sumNum ns e <;> rfl

theorem result_more {limit more : Nat} (hm : limit ≤ more) {ns : Nums Γ} {e : Tm Γ .nat} (h : ∀ p b, result limit ns e ≠ .wide p b) : result more ns e = result limit ns e := by
  unfold result at h ⊢
  split
  · rfl
  · rename_i d hd
    rw [hd] at h
    dsimp only at h
    split
    · rfl
    · rename_i c hc
      rw [hc] at h
      dsimp only at h
      split at h
      · exact absurd rfl (h _ _)
      · rename_i hb
        rw [ite_eq_right (fun h => hb (Nat.lt_of_le_of_lt hm h)), ite_eq_right hb]

end Check

/-- **The check against step M50's.** -/
theorem check_says {limit : Nat} (us : List Nat) {Γ : Ctx} (ns : Nums Γ) (e : Tm Γ .nat) : Says limit (verdict us ns e) (check limit us ns e) := by
  fun_induction check limit us ns e with
  | case1 r ns e hr =>
    have h := guards_first (limit := limit) (ns := ns) (leadAtoms e) 1
    rw [hr] at h
    unfold verdict failsAt?
    cases r with
    | done v => obtain ⟨j, rfl, hj⟩ := h; rw [hj]; rfl
    | wide p b =>
      obtain ⟨hb, j, rfl, hj⟩ := h
      refine ⟨hb, fun i hi => ⟨j, rfl, ?_⟩⟩
      split at hi
      · rename_i hf; cases hi; exact hj _ hf
      · split at hi <;> cases hi
  | case2 ns e hr =>
    have h := guards_first (limit := limit) (ns := ns) (leadAtoms e) 1
    rw [hr] at h
    have h : firstNot? (atomHolds ns) (leadAtoms e) 1 = none := h
    have hv : verdict [] ns e = (match sumNum ns (afterLead e) with | some n => .value n | none => .unread) := by
      unfold verdict failsAt? numberAt?
      rw [h, ite_eq_left (List.all_eq_true.mpr (Cleap.Bridge.ValueAnswer.firstNot?_none.mp h))]
    rw [hv]; exact result_says
  | case3 u us ns body ih =>
    have hv : verdict (u :: us) ns (.let_ .free body) = verdict us (.cons (some u) ns) body := by unfold verdict; rw [failsAt?, numberAt?]
    rw [hv]; exact ih
  | case4 u us ns e hne =>
    show verdict (u :: us) ns e = .unread
    unfold verdict
    rw [failsAt?, numberAt?] <;> exact hne

section Claims

variable {limit : Nat} {Γ : Ctx} {ns : Nums Γ} {e : Tm Γ .nat} {us : List Nat}

/-- **A verdict is that of step M50**: the same result, or the same first guard. -/
theorem check_done {v : Verdict} (h : check limit us ns e = .done v) : verdict us ns e = v := by
  have := check_says (limit := limit) us ns e
  rw [h] at this; exact this

/-- The estimate that is reported passes the limit, and **a guard before that place would have been named instead**. -/
theorem check_first {p : Place} {b : Nat} (h : check limit us ns e = .wide p b) : limit < b ∧ ∀ i, verdict us ns e = .guard i → ∃ j, p = .guard j ∧ j ≤ i := by
  have := check_says (limit := limit) us ns e
  rw [h] at this; exact this

/-- **A higher limit keeps a verdict.** -/
theorem check_more {more : Nat} {v : Verdict} (h : check limit us ns e = .done v) (hm : limit ≤ more) : check more us ns e = .done v := by
  fun_induction check limit us ns e with
  | case1 r ns e hr =>
    subst h
    have := guards_more hm (ns := ns) (gs := leadAtoms e) (i := 1) (fun p b h => by rw [hr] at h; cases h)
    unfold check; rw [this, hr]
  | case2 ns e hr =>
    have h1 := guards_more hm (ns := ns) (gs := leadAtoms e) (i := 1) (fun p b h => by rw [hr] at h; cases h)
    have h2 := result_more hm (ns := ns) (e := afterLead e) (fun p b h' => by rw [h] at h'; cases h')
    unfold check; rw [h1, hr, h2]; exact h
  | case3 u us ns body ih => rw [check]; exact ih h
  | case4 u us ns e hne => rw [check]; exact h; exact hne

end Claims

/-! ## A limit that is high enough -/

/-- The longest estimate of a term's sums at these numbers. -/
def need : List Nat → {Γ : Ctx} → Nums Γ → Tm Γ .nat → Nat
  | [], _, ns, e => (leadAtoms e).foldr (fun g b => max (bits (loadWith ns g.k g.ts)) b) (bits ((sumView? (afterLead e)).bind fun d => loadWith ns d.k d.ts))
  | u :: us, _, ns, .let_ (a := .nat) .free body => need us (.cons (some u) ns) body
  | _ :: _, _, _, _ => 0
where
  bits : Option Column → Nat
    | some c => c.bits
    | none => 0

theorem guards_need {limit : Nat} {Γ : Ctx} {ns : Nums Γ} {b : Nat} : ∀ {gs : List (Atom Γ)} {i : Nat},
    gs.foldr (fun g b => max (need.bits (loadWith ns g.k g.ts)) b) b ≤ limit → b ≤ limit ∧ ∀ p b, guards limit ns i gs ≠ some (.wide p b)
  | [], _, h => ⟨h, nofun⟩
  | g :: gs, i, h => by
    have h := Nat.max_le.mp h
    refine ⟨(guards_need (i := i) h.2).1, fun p b => ?_⟩
    unfold guards
    split
    · nofun
    · rename_i c hc
      rw [hc] at h
      have h1 : c.bits ≤ limit := h.1
      rw [ite_eq_right (Nat.not_lt.mpr h1)]
      split
      · exact (guards_need h.2).2 p b
      · nofun

/-- **At this limit, and at every higher one, there is a verdict.** -/
theorem check_need {limit : Nat} {us : List Nat} {Γ : Ctx} {ns : Nums Γ} {e : Tm Γ .nat} (h : need us ns e ≤ limit) : check limit us ns e = .done (verdict us ns e) := by
  have hw : ∀ p b, check limit us ns e ≠ .wide p b := by
    fun_induction need us ns e with
    | case1 ns e =>
      obtain ⟨hr, hg⟩ := guards_need (i := 1) h
      intro p b
      unfold check
      split
      · rename_i r hs; intro hr; subst hr; exact hg _ _ hs
      · unfold result
        split
        · nofun
        · rename_i d hd
          split
          · nofun
          · rename_i c hc
            rw [hd] at hr
            have hr : need.bits (loadWith ns d.k d.ts) ≤ limit := hr
            rw [hc] at hr
            have hr : c.bits ≤ limit := hr
            rw [ite_eq_right (Nat.not_lt.mpr hr)]
            split <;> nofun
    | case2 u us ns body ih => rw [check]; exact ih h
    | case3 u us ns e hne => rw [check]; nofun; exact hne
  cases hc : check limit us ns e with
  | done v => rw [check_done hc]
  | wide p b => exact absurd hc (hw p b)

/-! ## What a client gets -/

/-- **A result that the check gives is one of the term.** -/
theorem check_derives {limit : Nat} {us : List Nat} {Γ : Ctx} {ρ : Env Γ} {ns : Nums Γ} {e : Tm Γ .nat} (h : Reads ρ ns) {n : Nat}
    (hn : check limit us ns e = .done (.value n)) : Derives ρ e (.ofNat n) := by
  have := check_done hn
  unfold verdict at this
  split at this
  · cases this
  · split at this
    · rename_i hm; cases this; exact valueResult h hm
    · cases this

end Cleap.Bridge.M86Point
