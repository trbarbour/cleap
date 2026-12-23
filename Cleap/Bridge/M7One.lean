import Cleap.Bridge.M5Fibre
import Cleap.Category
library_module bridge

/-!
# Cleap.Bridge.M7One: one private number, read with a coefficient (step M7.1)

doc/TASK-M7.md X1, H1. A query with one private number `a` whose result is a recognised sum that reads
`a` one or more times, `c · a + (public numbers) + k` with `c > 0`, has at most one preimage at a value:
one division and one check (`onePoint`). Step M5's reader (`SumFibre.sumView?`) recognises the sum.

* `onePoint`, `onePoint_iff`: the division.
* `oneRead?`: the reading at a value: the one preimage; the value is below every result; or it is not on
  the grid of the results, `least + step · a`.
* `oneRead?_point`, `oneRead?_reconstructs`: the preimage is the only one, and is one.
* `oneRead?_below`, `oneRead?_offGrid`: what the two refusals say of every result.
-/

namespace Cleap.Bridge.SumOne

open Cleap.Source (Ctx Ty Tm Var Val Env Total Derives linVal)
open Cleap.Bridge.SumFibre (sumView? sumView?_sound sumView?_derives afterLead afterLead_derives)

/-- One unknown `a` in the result, `c · a + k` with `c > 0`: the requested value fixes `a`, or there is
none. -/
def onePoint (c k v : Int) : Option Nat :=
  let q := (v - k) / c
  if 0 ≤ q ∧ c * q + k = v then some q.toNat else none

theorem onePoint_iff {c k v : Int} (hc : 0 < c) {a : Nat} : onePoint c k v = some a ↔ c * a + k = v := by
  simp only [onePoint]
  constructor
  · intro h
    split at h
    · rename_i hq
      cases h
      rw [Int.toNat_of_nonneg hq.1]; exact hq.2
    · cases h
  · intro h
    have h1 : v - k = c * a := by omega
    have h2 : (v - k) / c = a := by rw [h1]; exact Int.mul_ediv_cancel_left _ (Int.ne_of_gt hc)
    rw [h2, ite_eq_left ⟨Int.natCast_nonneg a, h⟩]; rfl

/-- Linear terms split: the coefficient of the private number, and the public terms. -/
structure Aff (Γ : Ctx) where
  ca : Int
  pub : List (Int × Var Γ .nat)

/-- The split of a list of terms: the occurrences of the private number are added up. -/
def aff {Γ : Ctx} : List (Int × Var (.nat :: Γ) .nat) → Aff Γ
  | [] => ⟨0, []⟩
  | (c, .here) :: ts => let r := aff ts; ⟨c + r.ca, r.pub⟩
  | (c, .there x) :: ts => let r := aff ts; ⟨r.ca, (c, x) :: r.pub⟩

theorem aff_linVal {Γ : Ctx} {ρ : Env Γ} {u : Val .nat} {a : Nat} (hu : u.num? = some a) :
    ∀ ts, linVal (.cons u ρ) ts = (linVal ρ (aff ts).pub).map fun s => (aff ts).ca * a + s
  | [] => by simp [linVal, aff]
  | (c, .here) :: ts => by
    show (match u.num?, linVal (.cons u ρ) ts with
      | some n, some s => some (c * n + s) | _, _ => none) = _
    rw [hu, aff_linVal hu ts]
    simp only [aff]
    cases linVal ρ (aff ts).pub with
    | none => rfl
    | some s => simp only [Option.map_some, Int.add_mul, Option.some.injEq]; omega
  | (c, .there x) :: ts => by
    show (match (ρ.get x).num?, linVal (.cons u ρ) ts with
      | some n, some s => some (c * n + s) | _, _ => none) = _
    rw [aff_linVal hu ts]
    simp only [aff, linVal]
    cases (ρ.get x).num? <;> cases linVal ρ (aff ts).pub <;> simp <;> omega

/-- A term list with a value reads a number wherever a coefficient is left. -/
theorem aff_reads {Γ : Ctx} {ρ : Env Γ} {u : Val .nat} :
    ∀ ts {s : Int}, linVal (.cons u ρ) ts = some s → (aff ts).ca ≠ 0 → ∃ a, u.num? = some a
  | [], _, _, h => absurd rfl h
  | (c, x) :: ts, s, h, hne => by
    unfold linVal at h
    cases hx : ((Env.cons u ρ).get x).num? with
    | none => rw [hx] at h; cases h
    | some n =>
      cases ht : linVal (.cons u ρ) ts with
      | none => rw [hx, ht] at h; cases h
      | some s' =>
        match x, hx with
        | .here, hx => exact ⟨n, hx⟩
        | .there _, _ => exact aff_reads ts ht hne

/-- **What the reader says of a value**: the result is not read; the value is below every result; every
result is `least` more than a multiple of `step`, and the value is not; or the one preimage. -/
inductive OneRead where
  | unreadable
  | below (least : Nat)
  | offGrid (least step : Nat)
  | point (a : Nat)
  deriving DecidableEq, Repr

/-- The reading of `c · a + k = n`, for `c > 0` and `k ≥ 0`. -/
def oneOf (c k : Int) (n : Nat) : OneRead :=
  match onePoint c k n with
  | some a => .point a
  | none => if (n : Int) < k then .below k.toNat else .offGrid k.toNat c.toNat

/-- **The reader** (X1): the result after the leading atoms is a sum that reads the private number, at
public numbers. A sum that doesn't read it is left to the reader of step R4. -/
def oneRead? {Γ : Ctx} {c : Ty} (ρ : Env Γ) (body : Tm (.nat :: Γ) c) (v : Val c) : OneRead :=
  match sumView? (afterLead body), v.num? with
  | some d, some n =>
    match linVal ρ (aff d.ts).pub with
    | some s => if 0 < (aff d.ts).ca ∧ 0 ≤ s + d.k then oneOf (aff d.ts).ca (s + d.k) n else .unreadable
    | none => .unreadable
  | _, _ => .unreadable

/-- Whether the reader reads the body at all: the result is a sum that reads the private number. -/
def readsOne {Γ : Ctx} {c : Ty} (body : Tm (.nat :: Γ) c) : Bool :=
  match sumView? (afterLead body) with
  | some d => decide (0 < (aff d.ts).ca)
  | none => false

/-- What was read, unfolded. -/
theorem oneRead?_view {Γ : Ctx} {c : Ty} {ρ : Env Γ} {body : Tm (.nat :: Γ) c} {v : Val c}
    (h : oneRead? ρ body v ≠ .unreadable) :
    ∃ d s n, sumView? (afterLead body) = some d ∧ v.num? = some n ∧ linVal ρ (aff d.ts).pub = some s ∧
      0 < (aff d.ts).ca ∧ 0 ≤ s + d.k ∧ oneRead? ρ body v = oneOf (aff d.ts).ca (s + d.k) n := by
  unfold oneRead? at h ⊢
  split at h
  · rename_i d n hd hn
    split at h
    · rename_i s hs
      split at h
      · rename_i hc; exact ⟨d, s, n, hd, hn, hs, hc.1, hc.2, ite_eq_left hc⟩
      · exact absurd rfl h
    · exact absurd rfl h
  · exact absurd rfl h

/-- **Every result has its equation**: a total value derived at a private value `u` is `c · a + k`, with
`u` the number `a`. -/
theorem result_eq {Γ : Ctx} {c : Ty} {ρ : Env Γ} {u : Val .nat} {body : Tm (.nat :: Γ) c} {w : Val c}
    {d : SumFibre.SumView (.nat :: Γ)} {s : Int} (hd : sumView? (afterLead body) = some d)
    (hs : linVal ρ (aff d.ts).pub = some s) (hc : 0 < (aff d.ts).ca) (hw : Total w)
    (h : Derives (.cons u ρ) body w) :
    ∃ a m : Nat, u = .ofNat a ∧ w.num? = some m ∧ (aff d.ts).ca * a + (s + d.k) = m := by
  obtain ⟨s', m, h1, h2, h3⟩ := sumView?_sound _ w d hd hw (afterLead_derives hw h)
  obtain ⟨a, ha⟩ := aff_reads _ h1 (Int.ne_of_gt hc)
  rw [aff_linVal ha, hs, Option.map_some, Option.some.injEq] at h1
  exact ⟨a, m, PairSound.eq_ofNat_of_num? ha, h2, by omega⟩

/-- **The one preimage** (H1). -/
theorem oneRead?_point {Γ : Ctx} {c : Ty} {ρ : Env Γ} {u : Val .nat} {body : Tm (.nat :: Γ) c}
    {v : Val c} {a : Nat} (h : oneRead? ρ body v = .point a) (hv : Total v)
    (hd : Derives (.cons u ρ) body v) : u = .ofNat a := by
  obtain ⟨d, s, n, h1, h2, h3, h4, -, h6⟩ := oneRead?_view (by rw [h]; exact nofun)
  obtain ⟨b, m, rfl, hm, he⟩ := result_eq h1 h3 h4 hv hd
  rw [h2] at hm; cases hm
  rw [h] at h6
  unfold oneOf at h6
  rw [(onePoint_iff h4).mpr he] at h6
  cases h6; rfl

/-- **The preimage is one**: the result there is the value. -/
theorem oneRead?_reconstructs {Γ : Ctx} {c : Ty} {ρ : Env Γ} {body : Tm (.nat :: Γ) c} {v : Val c}
    {a : Nat} (h : oneRead? ρ body v = .point a) : Derives (.cons (.ofNat a) ρ) (afterLead body) v := by
  obtain ⟨d, s, n, h1, h2, h3, h4, -, h6⟩ := oneRead?_view (by rw [h]; exact nofun)
  rw [h] at h6
  unfold oneOf at h6
  split at h6
  · rename_i b hb
    cases h6
    have he := (onePoint_iff h4).mp hb
    obtain ⟨m, w, hm, hw, -, hdw⟩ := sumView?_derives (σ := .cons (.ofNat a) ρ) _ d
      ((aff d.ts).ca * a + s) h1 (by rw [aff_linVal (PairSound.num?_ofNat a), h3]; rfl)
    have : m = n := by omega
    subst this
    exact SumFibre.num?_inj hw h2 ▸ hdw
  · split at h6 <;> cases h6

/-- **Below every result**. -/
theorem oneRead?_below {Γ : Ctx} {c : Ty} {ρ : Env Γ} {body : Tm (.nat :: Γ) c} {v : Val c} {l : Nat}
    (h : oneRead? ρ body v = .below l) :
    (∀ n, v.num? = some n → n < l) ∧
      ∀ u w, Total w → Derives (.cons u ρ) body w → ∃ m, w.num? = some m ∧ l ≤ m := by
  obtain ⟨d, s, n, h1, h2, h3, h4, h5, h6⟩ := oneRead?_view (by rw [h]; exact nofun)
  rw [h] at h6
  unfold oneOf at h6
  split at h6
  · cases h6
  · split at h6
    · cases h6
      refine ⟨fun n' hn => ?_, fun u w hw hd => ?_⟩
      · rw [h2] at hn; cases hn; omega
      · obtain ⟨a, m, -, hm, he⟩ := result_eq h1 h3 h4 hw hd
        have := Int.mul_nonneg (Int.le_of_lt h4) (Int.natCast_nonneg a)
        exact ⟨m, hm, by omega⟩
    · cases h6

/-- **Off the grid**: every result is `l` more than a multiple of `st`, and the value is not. -/
theorem oneRead?_offGrid {Γ : Ctx} {c : Ty} {ρ : Env Γ} {body : Tm (.nat :: Γ) c} {v : Val c}
    {l st : Nat} (h : oneRead? ρ body v = .offGrid l st) :
    (∀ n, v.num? = some n → ∀ j : Nat, n ≠ l + st * j) ∧
      ∀ u w, Total w → Derives (.cons u ρ) body w → ∃ j, w.num? = some (l + st * j) := by
  obtain ⟨d, s, n, h1, h2, h3, h4, h5, h6⟩ := oneRead?_view (by rw [h]; exact nofun)
  rw [h] at h6
  unfold oneOf at h6
  split at h6
  · cases h6
  · rename_i hno
    split at h6
    · cases h6
    · cases h6
      have hl : ((s + d.k).toNat : Int) = s + d.k := Int.toNat_of_nonneg h5
      have hst : ((aff d.ts).ca.toNat : Int) = (aff d.ts).ca := Int.toNat_of_nonneg (Int.le_of_lt h4)
      refine ⟨fun n' hn j hj => ?_, fun u w hw hd => ?_⟩
      · rw [h2] at hn; cases hn
        have he : (aff d.ts).ca * j + (s + d.k) = n := by
          rw [hj, Int.natCast_add, Int.natCast_mul, hl, hst]; omega
        rw [(onePoint_iff h4).mpr he] at hno
        cases hno
      · obtain ⟨a, m, -, hm, he⟩ := result_eq h1 h3 h4 hw hd
        refine ⟨a, hm.trans (congrArg some ?_)⟩
        apply Int.ofNat.inj
        show (m : Int) = ((_ + _ * a : Nat) : Int)
        rw [Int.natCast_add, Int.natCast_mul, hl, hst]; omega

end Cleap.Bridge.SumOne
