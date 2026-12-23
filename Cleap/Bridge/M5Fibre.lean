import Cleap.Bridge.AbsRules
import Cleap.Bridge.PairSound
import Cleap.Category
library_module bridge

/-!
# Cleap.Bridge.M5Fibre: the fibre of a sum, and its cover by failing guards (step M5)

doc/TASK-M5.md X1 to X4, X7, X10. A query with two private numbers `a`, `b` whose result is a sum
that reads each of them once, `a + b + (public numbers) + k`, has a line of preimages at a value.

* `sumView?` (X7): one small description of a recognised addition, the variables it reads and a
  constant, with both directions of its meaning (`sumView?_sound`, `sumView?_derives`).
* `End`, `Fibre` (X1): an interval of parameters whose ends are linear terms of the requested value
  and the public inputs, and a map from a parameter to the unknowns. `fibre?` reads it.
* `fibre?_represents`, `fibre?_reconstructs` (X2): the two obligations, apart.
* `Piece`, `coverOk` (X3): a finite list of pieces, each an interval of parameters with symbolic ends
  and the guard that fails throughout it, checked at the piece's ends. `coverOk_excl`: a checked cover
  excludes the value.
* `cover?` (X3): the search, at most two pieces. `cover?_complete`: it finds a cover whenever the
  guards it reads leave no parameter, so whenever any cover checks (`cover?_of_coverOk`).
-/

namespace Cleap.Bridge.SumFibre

open Cleap.Source (Ctx Ty Tm Var Val Env Total Derives Le Rel linVal)
open Cleap.Bridge.AbsRules (Atom leadAtoms leadAtoms_holds)

/-! ## Linear terms of the value and the public inputs -/

/-- The position of a variable, counted from the innermost binder. -/
def vix : {Γ : Ctx} → {a : Ty} → Var Γ a → Nat
  | _, _, .here => 0
  | _, _, .there x => vix x + 1

/-- The number at a position of an environment (`0` where there is none; a reading demands the
numbers it uses, `linVal … = some _`, so the default is never what an exclusion rests on). -/
def numIx : {Γ : Ctx} → Env Γ → Nat → Int
  | _, .nil, _ => 0
  | _, .cons u _, 0 => ((Val.num? u).getD 0 : Nat)
  | _, .cons _ ρ, i + 1 => numIx ρ i

theorem numIx_vix : ∀ {Γ : Ctx} (ρ : Env Γ) (x : Var Γ .nat) {n : Nat},
    (ρ.get x).num? = some n → numIx ρ (vix x) = n
  | _, .cons u _, .here, n, h => by
    have h' : Val.num? u = some n := h
    show (((Val.num? u).getD 0 : Nat) : Int) = n
    rw [h']; rfl
  | _, .cons _ ρ, .there x, _, h => numIx_vix ρ x h

/-- `Σ c · xᵢ` over positions. -/
def sumIx {Γ : Ctx} (ρ : Env Γ) : List (Int × Nat) → Int
  | [] => 0
  | (c, i) :: ts => c * numIx ρ i + sumIx ρ ts

/-- An atom's terms by position. -/
def ixs {Γ : Ctx} (ts : List (Int × Var Γ .nat)) : List (Int × Nat) := ts.map fun p => (p.1, vix p.2)

theorem sumIx_ixs {Γ : Ctx} {ρ : Env Γ} :
    ∀ {ts : List (Int × Var Γ .nat)} {s : Int}, linVal ρ ts = some s → sumIx ρ (ixs ts) = s
  | [], s, h => by cases h; rfl
  | (c, x) :: ts, s, h => by
    unfold linVal at h
    cases hx : (ρ.get x).num? with
    | none => rw [hx] at h; cases h
    | some n =>
      cases ht : linVal ρ ts with
      | none => rw [hx, ht] at h; cases h
      | some s' =>
        rw [hx, ht] at h; cases h
        show c * numIx ρ (vix x) + sumIx ρ (ixs ts) = _
        rw [numIx_vix ρ x hx, sumIx_ixs ht]

/-- **An end** (X1): `cv · v + Σ c · xᵢ + k`, for the requested value `v` and public inputs `xᵢ` by
position. -/
structure End where
  cv : Int
  ts : List (Int × Nat)
  k : Int
  deriving DecidableEq, Repr

/-- The number an end denotes, at an environment and a value. -/
def End.eval {Γ : Ctx} (ρ : Env Γ) (n : Nat) (e : End) : Int := e.cv * n + sumIx ρ e.ts + e.k

/-- A constant end. -/
def End.const (k : Int) : End := ⟨0, [], k⟩

/-- An end moved by a constant. -/
def End.shift (e : End) (d : Int) : End := { e with k := e.k + d }

/-- A multiple of an end. -/
def End.scale (c : Int) (e : End) : End :=
  if c = 0 then .const 0 else ⟨c * e.cv, e.ts.map fun p => (c * p.1, p.2), c * e.k⟩

/-- The sum of two ends. -/
def End.add (e f : End) : End := ⟨e.cv + f.cv, e.ts ++ f.ts, e.k + f.k⟩

section EndEval

variable {Γ : Ctx} (ρ : Env Γ) (n : Nat)

theorem End.eval_const (k : Int) : (End.const k).eval ρ n = k := by
  simp [End.eval, End.const, sumIx]

theorem End.eval_shift (e : End) (d : Int) : (e.shift d).eval ρ n = e.eval ρ n + d := by
  simp only [End.eval, End.shift]; omega

theorem sumIx_scale (c : Int) : ∀ ts, sumIx ρ (ts.map fun p => (c * p.1, p.2)) = c * sumIx ρ ts
  | [] => (Int.mul_zero c).symm
  | (d, i) :: ts => by
    show c * d * numIx ρ i + sumIx ρ (ts.map _) = c * (d * numIx ρ i + sumIx ρ ts)
    rw [sumIx_scale c ts, Int.mul_add, Int.mul_assoc]

theorem sumIx_append (us : List (Int × Nat)) : ∀ ts, sumIx ρ (ts ++ us) = sumIx ρ ts + sumIx ρ us
  | [] => (Int.zero_add _).symm
  | (d, i) :: ts => by
    show d * numIx ρ i + sumIx ρ (ts ++ us) = d * numIx ρ i + sumIx ρ ts + sumIx ρ us
    rw [sumIx_append us ts, Int.add_assoc]

theorem End.eval_scale (c : Int) (e : End) : (e.scale c).eval ρ n = c * e.eval ρ n := by
  unfold End.scale
  split
  · rename_i h; rw [h, Int.zero_mul, End.eval_const]
  · simp only [End.eval, sumIx_scale, Int.mul_add, Int.mul_assoc]

theorem End.eval_add (e f : End) : (e.add f).eval ρ n = e.eval ρ n + f.eval ρ n := by
  simp only [End.eval, End.add, sumIx_append, Int.add_mul]; omega

end EndEval

/-! ## The description of a recognised addition (X7) -/

/-- **A recognised sum**: the variables it reads (each with coefficient one, in the order of the
term) and its constant. `Tm.addM`, whose step drops the successor, has none. -/
structure SumView (Δ : Ctx) where
  ts : List (Int × Var Δ .nat)
  k : Nat

/-- **The recogniser** (X7): `R ::= variable | zero | succ R | R + R`. It says what the result
depends on; each reader keeps its own domain and agrees with it where both read
(`Cleap/Bridge/M5Tests.lean`). Structural, so it reduces in the kernel. -/
def sumView? {Δ : Ctx} : {c : Ty} → Tm Δ c → Option (SumView Δ)
  | .nat, .var x => some ⟨[(1, x)], 0⟩
  | _, .nzero => some ⟨[], 0⟩
  | _, .succ e => (sumView? e).map fun d => ⟨d.ts, d.k + 1⟩
  | _, .recNat e z (.succ (.var .here)) =>
    match sumView? e, sumView? z with
    | some d, some d' => some ⟨d.ts ++ d'.ts, d.k + d'.k⟩
    | _, _ => none
  | _, _ => none

theorem linVal_append {Γ : Ctx} {ρ : Env Γ} (us : List (Int × Var Γ .nat)) :
    ∀ ts, linVal ρ (ts ++ us) =
      match linVal ρ ts, linVal ρ us with
      | some s, some s' => some (s + s')
      | _, _ => none
  | [] => by
    show linVal ρ us = _
    cases linVal ρ us with
    | none => rfl
    | some s => simp [linVal]
  | (c, x) :: ts => by
    show (match (ρ.get x).num?, linVal ρ (ts ++ us) with
      | some n, some s => some (c * n + s) | _, _ => none) = _
    rw [linVal_append us ts, show linVal ρ ((c, x) :: ts) = (match (ρ.get x).num?, linVal ρ ts with
      | some n, some s => some (c * n + s) | _, _ => none) from rfl]
    generalize linVal ρ ts = p
    generalize linVal ρ us = q
    cases (ρ.get x).num? <;> cases p <;> cases q <;> simp [Int.add_assoc]

/-- **The description is sound**: a total value of a recognised sum is the number it describes. -/
theorem sumView?_sound {Δ : Ctx} {σ : Env Δ} {c : Ty} (t : Tm Δ c) (v : Val c) :
    ∀ d, sumView? t = some d → Total v → Derives σ t v →
      ∃ s n, linVal σ d.ts = some s ∧ v.num? = some n ∧ (n : Int) = s + d.k := by
  fun_induction sumView? t with
  | case1 Δ x =>
    intro d h hv hd
    cases h
    obtain ⟨n, rfl⟩ := hv.exists_ofNat
    have hx := (Total.ofNat n).le_eq (Derives.var_iff.mp hd)
    refine ⟨n, n, ?_, PairSound.num?_ofNat n, by simp⟩
    simp [linVal, ← hx, PairSound.num?_ofNat]
  | case2 =>
    intro d h hv hd
    cases h
    cases hv.le_eq (Derives.nzero_iff.mp hd)
    exact ⟨0, 0, rfl, rfl, rfl⟩
  | case3 Δ e ih =>
    intro d h hv hd
    cases he : sumView? e with
    | none => rw [he] at h; cases h
    | some d' =>
      rw [he] at h; cases h
      rcases Derives.succ_iff.mp hd with rfl | ⟨w, rfl, hw⟩
      · exact nomatch hv
      · obtain ⟨s, n, h1, h2, h3⟩ := ih w d' he (Total.succ_iff.mp hv) hw
        refine ⟨s, n + 1, h1, ?_, by simp only; omega⟩
        show Option.map (· + 1) w.num? = _
        rw [h2]; rfl
  | case4 Δ e z d₁ d₂ hz he ihe ihz =>
    intro d h hv hd
    cases h
    obtain ⟨a, b, ha, hb, rfl⟩ := Cleap.Source.Recursion.add_total hd hv
    obtain ⟨s, n, h1, h2, h3⟩ := ihe _ d₁ he (Total.ofNat a) ha
    obtain ⟨s', n', h1', h2', h3'⟩ := ihz _ d₂ hz (Total.ofNat b) hb
    rw [PairSound.num?_ofNat] at h2 h2'
    cases h2; cases h2'
    refine ⟨s + s', b + a, ?_, PairSound.num?_ofNat _, by simp only; omega⟩
    simp only [linVal_append, h1, h1']
  | case5 => intro d h; cases h
  | case6 => intro d h; cases h

/-- **The description is complete**: where the variables are numbers, the sum derives the number. -/
theorem sumView?_derives {Δ : Ctx} {σ : Env Δ} {c : Ty} (t : Tm Δ c) :
    ∀ d s, sumView? t = some d → linVal σ d.ts = some s →
      ∃ (n : Nat) (v : Val c), (n : Int) = s + d.k ∧ v.num? = some n ∧ Total v ∧ Derives σ t v := by
  fun_induction sumView? t with
  | case1 Δ x =>
    intro d s h hs
    cases h
    simp only [linVal] at hs
    cases hx : (σ.get x).num? with
    | none => rw [hx] at hs; cases hs
    | some n =>
      rw [hx] at hs
      have he := PairSound.eq_ofNat_of_num? hx
      refine ⟨n, .ofNat n, ?_, PairSound.num?_ofNat n, Total.ofNat n,
        Derives.var_iff.mpr (he ▸ Le.refl _)⟩
      cases hs; simp
  | case2 =>
    intro d s h hs
    cases h; cases hs
    exact ⟨0, .nzero, rfl, rfl, .nzero, Derives.nzero_iff.mpr (Le.refl _)⟩
  | case3 Δ e ih =>
    intro d s h hs
    cases he : sumView? e with
    | none => rw [he] at h; cases h
    | some d' =>
      rw [he] at h; cases h
      obtain ⟨n, v, h1, h2, h3, h4⟩ := ih d' s he hs
      refine ⟨n + 1, .succ v, by simp only; omega, ?_, .succ h3,
        Derives.succ_iff.mpr (.inr ⟨v, rfl, h4⟩)⟩
      show Option.map (· + 1) v.num? = _
      rw [h2]; rfl
  | case4 Δ e z d₁ d₂ hz he ihe ihz =>
    intro d s h hs
    cases h
    simp only [linVal_append] at hs
    cases h1 : linVal σ d₁.ts with
    | none => rw [h1] at hs; cases hs
    | some s₁ =>
      cases h2 : linVal σ d₂.ts with
      | none => rw [h1, h2] at hs; cases hs
      | some s₂ =>
        rw [h1, h2] at hs; cases hs
        obtain ⟨a, va, ha, hna, -, hda⟩ := ihe d₁ s₁ he h1
        obtain ⟨b, vb, hb, hnb, -, hdb⟩ := ihz d₂ s₂ hz h2
        cases PairSound.eq_ofNat_of_num? hna
        cases PairSound.eq_ofNat_of_num? hnb
        exact ⟨b + a, .ofNat (b + a), by simp only; omega, PairSound.num?_ofNat _, Total.ofNat _,
          Cleap.Source.Recursion.add_derives hda hdb⟩
  | case5 => intro d s h; cases h
  | case6 => intro d s h; cases h

/-! ## The term after its leading atoms -/

/-- The term after its leading atoms. -/
def afterLead {Γ : Ctx} {a : Ty} : Tm Γ a → Tm Γ a
  | .guard (.atom _ _ _) e => afterLead e
  | e => e

theorem derives_of_lead {Γ : Ctx} {a : Ty} {σ : Env Γ} {v : Val a} {e : Tm Γ a}
    (h : ∀ c ∈ leadAtoms e, c.Holds σ) (hd : Derives σ (afterLead e) v) : Derives σ e v := by
  fun_induction afterLead e with
  | case1 _ _ rel ts k e ih =>
    exact .guard (h ⟨rel, ts, k⟩ (.head _)) (ih (fun c hc => h c (.tail _ hc)) hd)
  | case2 => exact hd

theorem afterLead_derives {Γ : Ctx} {a : Ty} {σ : Env Γ} {v : Val a} (hv : Total v) {e : Tm Γ a}
    (hd : Derives σ e v) : Derives σ (afterLead e) v := by
  fun_induction afterLead e with
  | case1 _ _ rel ts k e ih =>
    rcases Derives.guard_iff.mp hd with rfl | ⟨_, he⟩
    · exact nomatch hv
    · exact ih hv he
  | case2 => exact hd

/-! ## Two private numbers -/

/-- The context under `let a := free; let b := free` (numbers): `b` innermost. -/
abbrev Two (Γ : Ctx) : Ctx := .nat :: .nat :: Γ

/-- The environment with `a := u`, `b := w`. -/
abbrev two {Γ : Ctx} (ρ : Env Γ) (u w : Val .nat) : Env (Two Γ) := .cons w (.cons u ρ)

/-- Linear terms split: the coefficients of `a` and of `b`, and the public terms. -/
structure Aff (Γ : Ctx) where
  ca : Int
  cb : Int
  pub : List (Int × Var Γ .nat)

/-- The split of a list of terms. -/
def aff {Γ : Ctx} : List (Int × Var (Two Γ) .nat) → Aff Γ
  | [] => ⟨0, 0, []⟩
  | (c, .here) :: ts => let r := aff ts; ⟨r.ca, c + r.cb, r.pub⟩
  | (c, .there .here) :: ts => let r := aff ts; ⟨c + r.ca, r.cb, r.pub⟩
  | (c, .there (.there x)) :: ts => let r := aff ts; ⟨r.ca, r.cb, (c, x) :: r.pub⟩

theorem aff_linVal {Γ : Ctx} {ρ : Env Γ} {u w : Val .nat} {a b : Nat} (hu : u.num? = some a)
    (hw : w.num? = some b) :
    ∀ ts, linVal (two ρ u w) ts =
      (linVal ρ (aff ts).pub).map fun s => (aff ts).ca * a + (aff ts).cb * b + s
  | [] => by simp [linVal, aff]
  | (c, .here) :: ts => by
    show (match w.num?, linVal (two ρ u w) ts with
      | some n, some s => some (c * n + s) | _, _ => none) = _
    rw [hw, aff_linVal hu hw ts]
    simp only [aff]
    cases linVal ρ (aff ts).pub with
    | none => rfl
    | some s => simp only [Option.map_some, Int.add_mul, Option.some.injEq]; omega
  | (c, .there .here) :: ts => by
    show (match u.num?, linVal (two ρ u w) ts with
      | some n, some s => some (c * n + s) | _, _ => none) = _
    rw [hu, aff_linVal hu hw ts]
    simp only [aff]
    cases linVal ρ (aff ts).pub with
    | none => rfl
    | some s => simp only [Option.map_some, Int.add_mul, Option.some.injEq]; omega
  | (c, .there (.there x)) :: ts => by
    show (match (ρ.get x).num?, linVal (two ρ u w) ts with
      | some n, some s => some (c * n + s) | _, _ => none) = _
    rw [aff_linVal hu hw ts]
    simp only [aff, linVal]
    cases (ρ.get x).num? <;> cases linVal ρ (aff ts).pub <;> simp <;> omega

/-- A term list with a value reads numbers wherever a coefficient is left. -/
theorem aff_reads {Γ : Ctx} {ρ : Env Γ} {u w : Val .nat} :
    ∀ ts {s : Int}, linVal (two ρ u w) ts = some s →
      ((aff ts).ca ≠ 0 → ∃ a, u.num? = some a) ∧ ((aff ts).cb ≠ 0 → ∃ b, w.num? = some b)
  | [], _, _ => ⟨fun h => absurd rfl h, fun h => absurd rfl h⟩
  | (c, x) :: ts, s, h => by
    unfold linVal at h
    cases hx : ((two ρ u w).get x).num? with
    | none => rw [hx] at h; cases h
    | some n =>
      cases ht : linVal (two ρ u w) ts with
      | none => rw [hx, ht] at h; cases h
      | some s' =>
        have ih := aff_reads ts ht
        match x, hx with
        | .here, hx => exact ⟨ih.1, fun _ => ⟨n, hx⟩⟩
        | .there .here, hx => exact ⟨fun _ => ⟨n, hx⟩, ih.2⟩
        | .there (.there _), _ => exact ih

/-! ## The fibre (X1) -/

/-- **A fibre** (X1): the parameters `t` from `lo` to `hi` (both included), and for each unknown,
outermost binder first, its value `s · t + e` at a parameter. The ends and the offsets are terms of
the value and the public inputs. -/
structure Fibre where
  lo : End
  hi : End
  maps : List (Int × End)
  deriving DecidableEq, Repr

/-- The unknowns at the parameter `t`. -/
def Fibre.unknowns {Γ : Ctx} (F : Fibre) (ρ : Env Γ) (n : Nat) (t : Int) : List Int :=
  F.maps.map fun m => m.1 * t + m.2.eval ρ n

/-- Whether `t` is a parameter of the fibre. -/
def Fibre.Mem {Γ : Ctx} (F : Fibre) (ρ : Env Γ) (n : Nat) (t : Int) : Prop :=
  F.lo.eval ρ n ≤ t ∧ t ≤ F.hi.eval ρ n

/-- **The fibre of a sum** `a + b + r = v`: `t` from `0` to `v - r`, and `(t, v - r - t)`. -/
def sumFibre (rest : End) : Fibre := ⟨.const 0, rest, [(1, .const 0), (-1, rest)]⟩

/-- **What the reader says of a value** (X4): the result is not read; no preimage, since every
result is at least `least`; or the fibre. -/
inductive FibRead where
  | unreadable
  | empty (least : Nat)
  | line (F : Fibre)
  deriving DecidableEq, Repr

/-- `v - (public terms) - k`. -/
def restEnd {Γ : Ctx} (pub : List (Int × Var Γ .nat)) (k : Nat) : End :=
  ⟨1, (ixs pub).map fun p => (-1 * p.1, p.2), -k⟩

/-- **The fibre reader**: the result after the leading atoms is a sum that reads each of the two
private numbers once, at public numbers. -/
def fibre? {Γ : Ctx} {c : Ty} (ρ : Env Γ) (body : Tm (Two Γ) c) (v : Val c) : FibRead :=
  match sumView? (afterLead body), v.num? with
  | some d, some n =>
    match linVal ρ (aff d.ts).pub with
    | some s =>
      if (aff d.ts).ca = 1 ∧ (aff d.ts).cb = 1 then
        if (n : Int) < s + d.k then .empty (s + d.k).toNat
        else .line (sumFibre (restEnd (aff d.ts).pub d.k))
      else .unreadable
    | none => .unreadable
  | _, _ => .unreadable

theorem num?_inj {c : Ty} {u v : Val c} {n : Nat} (hu : u.num? = some n) (hv : v.num? = some n) :
    u = v := by
  cases c with
  | nat => rw [PairSound.eq_ofNat_of_num? hu, PairSound.eq_ofNat_of_num? hv]
  | _ => cases u <;> cases hu

theorem restEnd_eval {Γ : Ctx} {ρ : Env Γ} {n k : Nat} {pub : List (Int × Var Γ .nat)} {s : Int}
    (h : linVal ρ pub = some s) : (restEnd pub k).eval ρ n = n - s - k := by
  simp only [End.eval, restEnd, sumIx_scale, sumIx_ixs h]; omega

/-- What the reader read, unfolded. -/
theorem fibre?_view {Γ : Ctx} {c : Ty} {ρ : Env Γ} {body : Tm (Two Γ) c} {v : Val c} {n : Nat}
    (hn : v.num? = some n) (h : fibre? ρ body v ≠ .unreadable) :
    ∃ d s, sumView? (afterLead body) = some d ∧ linVal ρ (aff d.ts).pub = some s ∧
      (aff d.ts).ca = 1 ∧ (aff d.ts).cb = 1 ∧
      fibre? ρ body v = if (n : Int) < s + d.k then .empty (s + d.k).toNat
        else .line (sumFibre (restEnd (aff d.ts).pub d.k)) := by
  unfold fibre? at h ⊢
  rw [hn] at h ⊢
  cases hd : sumView? (afterLead body) with
  | none => rw [hd] at h; exact absurd rfl h
  | some d =>
    rw [hd] at h
    simp only at h ⊢
    cases hs : linVal ρ (aff d.ts).pub with
    | none => rw [hs] at h; exact absurd rfl h
    | some s =>
      rw [hs] at h
      simp only at h ⊢
      by_cases hc : (aff d.ts).ca = 1 ∧ (aff d.ts).cb = 1
      · exact ⟨d, s, rfl, hs, hc.1, hc.2, by rw [ite_eq_left hc]⟩
      · rw [ite_eq_right hc] at h; exact absurd rfl h

/-- Every preimage of a value under a recognised sum: two numbers with the right sum. -/
theorem preimage_sum {Γ : Ctx} {c : Ty} {ρ : Env Γ} {body : Tm (Two Γ) c} {v : Val c}
    {d : SumView (Two Γ)} {s : Int} {u w : Val .nat}
    (hd : sumView? (afterLead body) = some d) (hs : linVal ρ (aff d.ts).pub = some s)
    (h1 : (aff d.ts).ca = 1) (h2 : (aff d.ts).cb = 1)
    (hv : Total v) (hder : Derives (two ρ u w) body v) :
    ∃ a b n : Nat, u = .ofNat a ∧ w = .ofNat b ∧ v.num? = some n ∧ (a : Int) + b + s + d.k = n := by
  obtain ⟨s', n, hl, hn, he⟩ := sumView?_sound _ _ d hd hv (afterLead_derives hv hder)
  obtain ⟨ha, hb⟩ := aff_reads d.ts hl
  obtain ⟨a, ha⟩ := ha (by rw [h1]; decide)
  obtain ⟨b, hb⟩ := hb (by rw [h2]; decide)
  rw [aff_linVal ha hb, hs, h1, h2] at hl
  simp only [Option.map_some, Option.some.injEq, Int.one_mul] at hl
  exact ⟨a, b, n, PairSound.eq_ofNat_of_num? ha, PairSound.eq_ofNat_of_num? hb, hn, by omega⟩

/-- **No preimage**: where the reader says `empty m`, every total result is at least `m`, and the
value is below it. -/
theorem fibre?_empty {Γ : Ctx} {c : Ty} {ρ : Env Γ} {body : Tm (Two Γ) c} {v : Val c} {m n : Nat}
    (hn : v.num? = some n) (h : fibre? ρ body v = .empty m) :
    n < m ∧ ∀ (u w : Val .nat) (v' : Val c), Total v' → Derives (two ρ u w) body v' →
      ∃ n', v'.num? = some n' ∧ m ≤ n' := by
  obtain ⟨d, s, hd, hs, h1, h2, he⟩ := fibre?_view hn (by rw [h]; exact nofun)
  rw [h] at he
  split at he
  · rename_i hlt
    cases he
    refine ⟨by omega, fun u w v' hv' hder => ?_⟩
    obtain ⟨a, b, n', -, -, hn', hsum⟩ := preimage_sum hd hs h1 h2 hv' hder
    exact ⟨n', hn', by omega⟩
  · cases he

/-- **H2, representation** (X2): every preimage of the value is a member of the fibre. -/
theorem fibre?_represents {Γ : Ctx} {c : Ty} {ρ : Env Γ} {body : Tm (Two Γ) c} {v : Val c} {n : Nat}
    {F : Fibre} (hn : v.num? = some n) (h : fibre? ρ body v = .line F) (hv : Total v)
    {u w : Val .nat} (hder : Derives (two ρ u w) body v) :
    ∃ (t : Int) (a b : Nat), F.Mem ρ n t ∧ u = .ofNat a ∧ w = .ofNat b ∧
      F.unknowns ρ n t = [(a : Int), (b : Int)] := by
  obtain ⟨d, s, hd, hs, h1, h2, he⟩ := fibre?_view hn (by rw [h]; exact nofun)
  rw [h] at he
  split at he
  · cases he
  · cases he
    obtain ⟨a, b, n', hu, hw, hn', hsum⟩ := preimage_sum hd hs h1 h2 hv hder
    rw [hn] at hn'; cases hn'
    refine ⟨a, a, b, ?_, hu, hw, ?_⟩
    · simp only [Fibre.Mem, sumFibre, End.eval_const, restEnd_eval hs]
      and_intros <;> omega
    · simp only [Fibre.unknowns, sumFibre, List.map_cons, List.map_nil, End.eval_const,
        restEnd_eval hs]
      rw [show (1 : Int) * a + 0 = a by omega, show (-1 : Int) * a + (n - s - d.k) = b by omega]

/-- **H2, reconstruction** (X2): every member of the fibre gives two numbers at which the result is
the value. The guards are not part of it. -/
theorem fibre?_reconstructs {Γ : Ctx} {c : Ty} {ρ : Env Γ} {body : Tm (Two Γ) c} {v : Val c} {n : Nat}
    {F : Fibre} (hn : v.num? = some n) (h : fibre? ρ body v = .line F) {t : Int}
    (ht : F.Mem ρ n t) :
    ∃ a b : Nat, F.unknowns ρ n t = [(a : Int), (b : Int)] ∧
      Derives (two ρ (.ofNat a) (.ofNat b)) (afterLead body) v := by
  obtain ⟨d, s, hd, hs, h1, h2, he⟩ := fibre?_view hn (by rw [h]; exact nofun)
  rw [h] at he
  split at he
  · cases he
  · cases he
    simp only [Fibre.Mem, sumFibre, End.eval_const, restEnd_eval hs] at ht
    have ha : (t.toNat : Int) = t := Int.toNat_of_nonneg ht.1
    have hb : ((n - s - d.k - t).toNat : Int) = n - s - d.k - t := Int.toNat_of_nonneg (by omega)
    refine ⟨t.toNat, (n - s - d.k - t).toNat, ?_, ?_⟩
    · simp only [Fibre.unknowns, sumFibre, List.map_cons, List.map_nil, End.eval_const,
        restEnd_eval hs, ha, hb]
      rw [show (1 : Int) * t + 0 = t by omega,
        show (-1 : Int) * t + (n - s - d.k) = n - s - d.k - t by omega]
    · obtain ⟨n', v', h3, h4, -, h5⟩ := sumView?_derives (σ := two ρ (.ofNat t.toNat)
        (.ofNat (n - s - d.k - t).toNat)) _ d _ hd
        (by rw [aff_linVal (PairSound.num?_ofNat _) (PairSound.num?_ofNat _), hs]; rfl)
      rw [h1, h2, ha, hb] at h3
      dsimp only at h3
      have : n' = n := by omega
      subst this
      rwa [num?_inj hn h4]

/-! ## The guards along the fibre -/

/-- A guard along a fibre: `c · t + r rel 0` at the parameter `t`, with `r` a term of the value and
the public inputs. -/
structure Along where
  rel : Rel
  c : Int
  r : End
  deriving DecidableEq

/-- Whether the guard holds at the parameter `t`. -/
def Along.at {Γ : Ctx} (g : Along) (ρ : Env Γ) (n : Nat) (t : Int) : Bool :=
  g.rel.test (g.c * t + g.r.eval ρ n)

/-- **An atom along the fibre**: the unknowns replaced by the fibre's map. `none` where a public
operand is not a number, or the fibre has other than two unknowns. -/
def along {Γ : Ctx} (F : Fibre) (ρ : Env Γ) (g : Atom (Two Γ)) : Option Along :=
  match linVal ρ (aff g.ts).pub, F.maps with
  | some _, [ma, mb] => some ⟨g.rel, (aff g.ts).ca * ma.1 + (aff g.ts).cb * mb.1,
      ((ma.2.scale (aff g.ts).ca).add (mb.2.scale (aff g.ts).cb)).add ⟨0, ixs (aff g.ts).pub, g.k⟩⟩
  | _, _ => none

/-- **The atom holds at the unknowns exactly when its reading holds at the parameter.** -/
theorem along_holds {Γ : Ctx} {F : Fibre} {ρ : Env Γ} {g : Atom (Two Γ)} {l : Along} {n a b : Nat}
    {t : Int} (h : along F ρ g = some l) (hu : F.unknowns ρ n t = [(a : Int), (b : Int)]) :
    g.Holds (two ρ (.ofNat a) (.ofNat b)) ↔ l.at ρ n t = true := by
  unfold along at h
  cases hs : linVal ρ (aff g.ts).pub with
  | none => rw [hs] at h; cases h
  | some s =>
    rw [hs] at h
    split at h
    · rename_i ma mb _ hm
      cases h
      simp only [Fibre.unknowns, hm, List.map_cons, List.map_nil, List.cons.injEq, and_true] at hu
      unfold Atom.Holds Atom.tm
      rw [Derives.atom_one_iff, aff_linVal (PairSound.num?_ofNat a) (PairSound.num?_ofNat b), hs]
      have key : (aff g.ts).ca * a + (aff g.ts).cb * b + s + g.k =
          ((aff g.ts).ca * ma.1 + (aff g.ts).cb * mb.1) * t +
            (((ma.2.scale (aff g.ts).ca).add (mb.2.scale (aff g.ts).cb)).add
              ⟨0, ixs (aff g.ts).pub, g.k⟩).eval ρ n := by
        rw [End.eval_add, End.eval_add, End.eval_scale, End.eval_scale, ← hu.1, ← hu.2]
        simp only [End.eval, sumIx_ixs hs, Int.mul_add, Int.add_mul, Int.mul_assoc, Int.zero_mul]
        omega
      simp only [Option.map_some, Option.some.injEq, exists_eq_left', key, Along.at]
    · cases h

/-! ## A cover of the fibre by failing guards (X3) -/

/-- **A piece of a cover** (X3): the parameters from `lo` to `hi`, throughout which the guard number
`guard` (counted from 1 along the chain) fails. -/
structure Piece where
  lo : End
  hi : End
  guard : Nat
  deriving DecidableEq, Repr

/-- The entry number `g`, counted from 1. -/
def entry? {α : Type} : List α → Nat → Option α
  | [] => fun _ => none
  | x :: xs => fun
    | 0 => none
    | 1 => some x
    | g + 2 => entry? xs (g + 1)

theorem entry?_mem {α : Type} : ∀ {l : List α} {g : Nat} {x : α}, entry? l g = some x → x ∈ l
  | [], _, _, h => nomatch h
  | _ :: _, 0, _, h => nomatch h
  | _ :: _, 1, _, h => by cases h; exact .head _
  | _ :: _, _ + 2, _, h => .tail _ (entry?_mem h)

/-- A relation false between two values of a linear term: false at both ends, on the same side. -/
def sameSide : Rel → Int → Int → Bool
  | .le, x, y => decide (0 < x) && decide (0 < y)
  | .eq, x, y => (decide (0 < x) && decide (0 < y)) || (decide (x < 0) && decide (y < 0))

/-- **The guard fails throughout** the interval, by its two ends, for every coefficient (step M6.3,
X4): a linear term between two values on one side of zero is on that side. -/
def Along.failsOn {Γ : Ctx} (g : Along) (ρ : Env Γ) (n : Nat) (p q : Int) : Bool :=
  sameSide g.rel (g.c * p + g.r.eval ρ n) (g.c * q + g.r.eval ρ n)

/-- A multiple of a number between two others is between their multiples. -/
theorem mul_between (c : Int) {p t q : Int} (h1 : p ≤ t) (h2 : t ≤ q) :
    (c * p ≤ c * t ∧ c * t ≤ c * q) ∨ (c * q ≤ c * t ∧ c * t ≤ c * p) := by
  rcases Int.le_total 0 c with hc | hc
  · exact .inl ⟨Int.mul_le_mul_of_nonneg_left h1 hc, Int.mul_le_mul_of_nonneg_left h2 hc⟩
  · exact .inr ⟨Int.mul_le_mul_of_nonpos_left hc h2, Int.mul_le_mul_of_nonpos_left hc h1⟩

theorem Along.failsOn_spec {Γ : Ctx} {g : Along} {ρ : Env Γ} {n : Nat} {p q : Int}
    (h : g.failsOn ρ n p q = true) {t : Int} (h1 : p ≤ t) (h2 : t ≤ q) : g.at ρ n t = false := by
  unfold Along.failsOn at h
  unfold Along.at
  have hb := mul_between g.c h1 h2
  generalize g.r.eval ρ n = r at *
  generalize g.c * p = x at *
  generalize g.c * q = y at *
  generalize g.c * t = z at *
  cases hr : g.rel with
  | le =>
    rw [hr] at h
    simp only [sameSide, Bool.and_eq_true, decide_eq_true_eq] at h
    simp only [Rel.test, decide_eq_false_iff_not]
    rcases hb with hb | hb <;> omega
  | eq =>
    rw [hr] at h
    simp only [sameSide, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at h
    simp only [Rel.test, decide_eq_false_iff_not]
    rcases hb with hb | hb <;> rcases h with h | h <;> omega

/-- **One piece, checked**: a nonempty interval inside the fibre's, throughout which the named guard
fails. -/
def pieceOk {Γ : Ctx} (F : Fibre) (ρ : Env Γ) (n : Nat) (gs : List (Option Along)) (p : Piece) : Bool :=
  decide (F.lo.eval ρ n ≤ p.lo.eval ρ n) && decide (p.lo.eval ρ n ≤ p.hi.eval ρ n) &&
    decide (p.hi.eval ρ n ≤ F.hi.eval ρ n) &&
    match entry? gs p.guard with
    | some (some g) => g.failsOn ρ n (p.lo.eval ρ n) (p.hi.eval ρ n)
    | _ => false

/-- The pieces, in order, leave no parameter from `cur` to `hi`. -/
def coversFrom {Γ : Ctx} (ρ : Env Γ) (n : Nat) (hi : Int) : Int → List Piece → Bool
  | cur, [] => decide (hi < cur)
  | cur, p :: ps => decide (p.lo.eval ρ n ≤ cur) && coversFrom ρ n hi (p.hi.eval ρ n + 1) ps

/-- **A cover, checked** (X3): every piece, and that together they cover the fibre's interval. Its
cost is that of the pieces and the guards, whatever the value. -/
def coverAt {Γ : Ctx} (F : Fibre) (ρ : Env Γ) (n : Nat) (gs : List (Option Along)) (ps : List Piece) :
    Bool :=
  ps.all (pieceOk F ρ n gs) && coversFrom ρ n (F.hi.eval ρ n) (F.lo.eval ρ n) ps

theorem coversFrom_spec {Γ : Ctx} {ρ : Env Γ} {n : Nat} {hi : Int} :
    ∀ {ps : List Piece} {cur : Int}, coversFrom ρ n hi cur ps = true → ∀ t, cur ≤ t → t ≤ hi →
      ∃ p ∈ ps, p.lo.eval ρ n ≤ t ∧ t ≤ p.hi.eval ρ n
  | [], cur, h, t, h1, h2 => by
    have := of_decide_eq_true h
    omega
  | p :: ps, cur, h, t, h1, h2 => by
    simp only [coversFrom, Bool.and_eq_true, decide_eq_true_eq] at h
    by_cases ht : t ≤ p.hi.eval ρ n
    · exact ⟨p, .head _, by omega, ht⟩
    · obtain ⟨p', hp, h'⟩ := coversFrom_spec h.2 t (by omega) h2
      exact ⟨p', .tail _ hp, h'⟩

/-- **Every parameter fails a guard that was read**, given a checked cover. -/
theorem coverAt_spec {Γ : Ctx} {F : Fibre} {ρ : Env Γ} {n : Nat} {gs : List (Option Along)}
    {ps : List Piece} (h : coverAt F ρ n gs ps = true) {t : Int} (ht : F.Mem ρ n t) :
    ∃ g : Along, some g ∈ gs ∧ g.at ρ n t = false := by
  simp only [coverAt, Bool.and_eq_true, List.all_eq_true] at h
  obtain ⟨p, hp, h1, h2⟩ := coversFrom_spec h.2 t ht.1 ht.2
  have hk := h.1 p hp
  simp only [pieceOk, Bool.and_eq_true] at hk
  have hk := hk.2
  split at hk
  · rename_i g hg
    exact ⟨g, entry?_mem hg, Along.failsOn_spec hk h1 h2⟩
  · cases hk

/-! ## The search: at most two pieces -/

/-- A bound a guard puts on the parameter: the guard's number and the end. -/
abbrev Bound : Type := Nat × End

/-- `x / m` rounded up, for a positive `m`. -/
def ceilDiv (x m : Int) : Int := -((-x) / m)

theorem le_floor {m x t : Int} (hm : 0 < m) : t ≤ x / m ↔ m * t ≤ x := by
  rw [Int.le_ediv_iff_mul_le hm, Int.mul_comm]

theorem ceil_le {m x t : Int} (hm : 0 < m) : ceilDiv x m ≤ t ↔ x ≤ m * t := by
  have h := le_floor (x := -x) (t := -t) hm
  rw [Int.mul_neg] at h
  unfold ceilDiv
  exact ⟨fun h' => by have := h.mp (by omega); omega, fun h' => by have := h.mpr (by omega); omega⟩

/-- **The lower bound** `L ≤ t` of a guard along the fibre, at an environment and a value (step M6.3,
X4): symbolic where the coefficient is `-1` or `1`; else the evaluated bound, divided and rounded up,
towards the interval. -/
def Along.lower {Γ : Ctx} (ρ : Env Γ) (n : Nat) (g : Along) : Option End :=
  if g.c < 0 then
    some (if g.c = -1 then g.r else .const (ceilDiv (g.r.eval ρ n) (-g.c)))
  else if g.rel = .eq ∧ 0 < g.c then
    some (if g.c = 1 then g.r.scale (-1) else .const (ceilDiv (-g.r.eval ρ n) g.c))
  else none

/-- **The upper bound** `t ≤ U` of a guard along the fibre: as `Along.lower`, rounded down. -/
def Along.upper {Γ : Ctx} (ρ : Env Γ) (n : Nat) (g : Along) : Option End :=
  if 0 < g.c then
    some (if g.c = 1 then g.r.scale (-1) else .const (-g.r.eval ρ n / g.c))
  else if g.rel = .eq ∧ g.c < 0 then
    some (if g.c = -1 then g.r else .const (g.r.eval ρ n / -g.c))
  else none

/-- Whether a guard that doesn't read the parameter is false. -/
def Along.flat {Γ : Ctx} (ρ : Env Γ) (n : Nat) (g : Along) : Bool :=
  decide (g.c = 0) && !g.rel.test (g.r.eval ρ n)

/-- The first guard, from number `i`, that is false whatever the parameter. -/
def flat? {Γ : Ctx} (ρ : Env Γ) (n : Nat) : Nat → List (Option Along) → Option Nat
  | _, [] => none
  | i, some g :: gs => if g.flat ρ n then some i else flat? ρ n (i + 1) gs
  | i, none :: gs => flat? ρ n (i + 1) gs

/-- The tightest bound that `f` reads, from guard number `i`: the largest for `s = 1`, the least for
`s = -1`. The first of equal bounds is kept. -/
def best? {Γ : Ctx} (ρ : Env Γ) (n : Nat) (f : Along → Option End) (s : Int) :
    Nat → List (Option Along) → Option Bound
  | _, [] => none
  | i, g :: gs =>
    match g.bind f, best? ρ n f s (i + 1) gs with
    | some e, some b => if s * b.2.eval ρ n ≤ s * e.eval ρ n then some (i, e) else some b
    | some e, none => some (i, e)
    | none, r => r

/-- **The search for a cover** (X3): one piece where a guard fails everywhere, or the piece below the
largest lower bound beside the piece above the least upper bound. Never more than two pieces. -/
def coverAt? {Γ : Ctx} (F : Fibre) (ρ : Env Γ) (n : Nat) (gs : List (Option Along)) :
    Option (List Piece) :=
  let lo := F.lo.eval ρ n
  let hi := F.hi.eval ρ n
  match flat? ρ n 1 gs with
  | some i => some [⟨F.lo, F.hi, i⟩]
  | none =>
    let L := best? ρ n (Along.lower ρ n) 1 1 gs
    let U := best? ρ n (Along.upper ρ n) (-1) 1 gs
    match L.filter fun l => decide (hi < l.2.eval ρ n), U.filter fun u => decide (u.2.eval ρ n < lo) with
    | some l, _ => some [⟨F.lo, F.hi, l.1⟩]
    | none, some u => some [⟨F.lo, F.hi, u.1⟩]
    | none, none =>
      match L, U with
      | some l, some u =>
        if u.2.eval ρ n < l.2.eval ρ n then
          some [⟨F.lo, l.2.shift (-1), l.1⟩, ⟨u.2.shift 1, F.hi, u.1⟩]
        else none
      | _, _ => none

section Search

variable {Γ : Ctx} {ρ : Env Γ} {n : Nat}

theorem sameSide_pos (rel : Rel) {x y : Int} (hx : 0 < x) (hy : 0 < y) : sameSide rel x y = true := by
  cases rel <;> simp [sameSide, hx, hy]

theorem sameSide_neg {x y : Int} (hx : x < 0) (hy : y < 0) : sameSide .eq x y = true := by
  simp [sameSide, hx, hy]

/-- **What the lower bound says**: at or above it the guard's term is on the side that holds. -/
theorem Along.lower_spec {g : Along} {L : End} (h : g.lower ρ n = some L) :
    (g.c < 0 ∧ ∀ t, L.eval ρ n ≤ t ↔ g.c * t + g.r.eval ρ n ≤ 0) ∨
      (g.rel = .eq ∧ 0 < g.c ∧ ∀ t, L.eval ρ n ≤ t ↔ 0 ≤ g.c * t + g.r.eval ρ n) := by
  unfold Along.lower at h
  split at h
  · rename_i hc
    cases h
    refine .inl ⟨hc, fun t => ?_⟩
    split
    · rename_i h1; rw [h1]; constructor <;> intro _ <;> omega
    · rw [End.eval_const, ceil_le (by omega), Int.neg_mul]; constructor <;> intro _ <;> omega
  · split at h
    · rename_i hc
      cases h
      refine .inr ⟨hc.1, hc.2, fun t => ?_⟩
      split
      · rename_i h1; rw [h1, End.eval_scale]; constructor <;> intro _ <;> omega
      · rw [End.eval_const, ceil_le hc.2]; constructor <;> intro _ <;> omega
    · cases h

/-- **What the upper bound says**. -/
theorem Along.upper_spec {g : Along} {U : End} (h : g.upper ρ n = some U) :
    (0 < g.c ∧ ∀ t, t ≤ U.eval ρ n ↔ g.c * t + g.r.eval ρ n ≤ 0) ∨
      (g.rel = .eq ∧ g.c < 0 ∧ ∀ t, t ≤ U.eval ρ n ↔ 0 ≤ g.c * t + g.r.eval ρ n) := by
  unfold Along.upper at h
  split at h
  · rename_i hc
    cases h
    refine .inl ⟨hc, fun t => ?_⟩
    split
    · rename_i h1; rw [h1, End.eval_scale]; constructor <;> intro _ <;> omega
    · rw [End.eval_const, le_floor hc]; constructor <;> intro _ <;> omega
  · split at h
    · rename_i hc
      cases h
      refine .inr ⟨hc.1, hc.2, fun t => ?_⟩
      split
      · rename_i h1; rw [h1]; constructor <;> intro _ <;> omega
      · rw [End.eval_const, le_floor (by omega), Int.neg_mul]; constructor <;> intro _ <;> omega
    · cases h

theorem Along.lower_fails {g : Along} {L : End} (h : g.lower ρ n = some L) {p q : Int} (hpq : p ≤ q)
    (hq : q < L.eval ρ n) : g.failsOn ρ n p q = true := by
  unfold Along.failsOn
  rcases Along.lower_spec h with ⟨_, hs⟩ | ⟨hr, _, hs⟩
  · have h1 := mt (hs p).mpr (by omega)
    have h2 := mt (hs q).mpr (by omega)
    exact sameSide_pos _ (by omega) (by omega)
  · have h1 := mt (hs p).mpr (by omega)
    have h2 := mt (hs q).mpr (by omega)
    rw [hr]
    exact sameSide_neg (by omega) (by omega)

theorem Along.upper_fails {g : Along} {U : End} (h : g.upper ρ n = some U) {p q : Int} (hpq : p ≤ q)
    (hp : U.eval ρ n < p) : g.failsOn ρ n p q = true := by
  unfold Along.failsOn
  rcases Along.upper_spec h with ⟨_, hs⟩ | ⟨hr, _, hs⟩
  · have h1 := mt (hs p).mpr (by omega)
    have h2 := mt (hs q).mpr (by omega)
    exact sameSide_pos _ (by omega) (by omega)
  · have h1 := mt (hs p).mpr (by omega)
    have h2 := mt (hs q).mpr (by omega)
    rw [hr]
    exact sameSide_neg (by omega) (by omega)

theorem Along.flat_fails {g : Along} (h : g.flat ρ n = true) (p q : Int) :
    g.failsOn ρ n p q = true := by
  simp only [Along.flat, Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at h
  obtain ⟨hc, h⟩ := h
  cases hr : g.rel with
  | le =>
    rw [hr] at h
    simp only [Rel.test, decide_eq_false_iff_not] at h
    simp [Along.failsOn, hc, hr, sameSide]; omega
  | eq =>
    rw [hr] at h
    simp only [Rel.test, decide_eq_false_iff_not] at h
    simp [Along.failsOn, hc, hr, sameSide]; omega

/-- **Why a guard fails at a parameter**: it is false whatever the parameter, or the parameter is
below its lower bound or above its upper bound. -/
theorem Along.fails_why {g : Along} {t : Int}
    (h : g.at ρ n t = false) : g.flat ρ n = true ∨ (∃ L, g.lower ρ n = some L ∧ t < L.eval ρ n) ∨
      ∃ U, g.upper ρ n = some U ∧ U.eval ρ n < t := by
  unfold Along.at at h
  -- A bound the guard has, from the side its term is on.
  have low : ∀ L, g.lower ρ n = some L → ¬ L.eval ρ n ≤ t →
      (∃ L, g.lower ρ n = some L ∧ t < L.eval ρ n) := fun L hL hn => ⟨L, hL, by omega⟩
  have upp : ∀ U, g.upper ρ n = some U → ¬ t ≤ U.eval ρ n →
      (∃ U, g.upper ρ n = some U ∧ U.eval ρ n < t) := fun U hU hn => ⟨U, hU, by omega⟩
  rcases Int.lt_trichotomy g.c 0 with hc | hc | hc
  · have hL : ∃ L, g.lower ρ n = some L := by unfold Along.lower; rw [ite_eq_left hc]; exact ⟨_, rfl⟩
    obtain ⟨L, hL⟩ := hL
    have hs : ∀ t, L.eval ρ n ≤ t ↔ g.c * t + g.r.eval ρ n ≤ 0 := by
      rcases Along.lower_spec hL with h' | h'
      · exact h'.2
      · exact absurd h'.2.1 (by omega)
    cases hr : g.rel with
    | le =>
      rw [hr] at h
      simp only [Rel.test, decide_eq_false_iff_not] at h
      exact .inr (.inl (low L hL (mt (hs t).mp h)))
    | eq =>
      rw [hr] at h
      simp only [Rel.test, decide_eq_false_iff_not] at h
      by_cases hp : g.c * t + g.r.eval ρ n ≤ 0
      · have hU : ∃ U, g.upper ρ n = some U := by
          unfold Along.upper
          rw [ite_eq_right (by omega), ite_eq_left ⟨hr, hc⟩]; exact ⟨_, rfl⟩
        obtain ⟨U, hU⟩ := hU
        refine .inr (.inr (upp U hU ?_))
        rcases Along.upper_spec hU with h' | h'
        · exact absurd h'.1 (by omega)
        · exact mt (h'.2.2 t).mp (by omega)
      · exact .inr (.inl (low L hL (mt (hs t).mp hp)))
  · refine .inl ?_
    rw [hc, Int.zero_mul, Int.zero_add] at h
    simp [Along.flat, hc, h]
  · have hU : ∃ U, g.upper ρ n = some U := by unfold Along.upper; rw [ite_eq_left hc]; exact ⟨_, rfl⟩
    obtain ⟨U, hU⟩ := hU
    have hs : ∀ t, t ≤ U.eval ρ n ↔ g.c * t + g.r.eval ρ n ≤ 0 := by
      rcases Along.upper_spec hU with h' | h'
      · exact h'.2
      · exact absurd h'.2.1 (by omega)
    cases hr : g.rel with
    | le =>
      rw [hr] at h
      simp only [Rel.test, decide_eq_false_iff_not] at h
      exact .inr (.inr (upp U hU (mt (hs t).mp h)))
    | eq =>
      rw [hr] at h
      simp only [Rel.test, decide_eq_false_iff_not] at h
      by_cases hp : g.c * t + g.r.eval ρ n ≤ 0
      · have hL : ∃ L, g.lower ρ n = some L := by
          unfold Along.lower
          rw [ite_eq_right (by omega), ite_eq_left ⟨hr, hc⟩]; exact ⟨_, rfl⟩
        obtain ⟨L, hL⟩ := hL
        refine .inr (.inl (low L hL ?_))
        rcases Along.lower_spec hL with h' | h'
        · exact absurd h'.1 (by omega)
        · exact mt (h'.2.2 t).mp (by omega)
      · exact .inr (.inr (upp U hU (mt (hs t).mp hp)))

theorem flat?_some : ∀ {gs : List (Option Along)} {i j : Nat}, flat? ρ n i gs = some j →
    ∃ m g, j = i + m ∧ entry? gs (m + 1) = some (some g) ∧ g.flat ρ n = true
  | [], _, _, h => nomatch h
  | none :: gs, i, j, h => by
    obtain ⟨m, g, h1, h2, h3⟩ := flat?_some (gs := gs) (i := i + 1) h
    exact ⟨m + 1, g, by omega, h2, h3⟩
  | some g :: gs, i, j, h => by
    unfold flat? at h
    split at h
    · rename_i hg; cases h; exact ⟨0, g, rfl, rfl, hg⟩
    · obtain ⟨m, g', h1, h2, h3⟩ := flat?_some (gs := gs) (i := i + 1) h
      exact ⟨m + 1, g', by omega, h2, h3⟩

theorem flat?_none : ∀ {gs : List (Option Along)} {i : Nat}, flat? ρ n i gs = none →
    ∀ g, some g ∈ gs → g.flat ρ n = false
  | [], _, _, _, hg => nomatch hg
  | none :: gs, i, h, g, hg => by
    cases hg with
    | tail _ hg => exact flat?_none (gs := gs) (i := i + 1) h g hg
  | some g' :: gs, i, h, g, hg => by
    unfold flat? at h
    split at h
    · cases h
    · rename_i hf
      cases hg with
      | head => exact Bool.eq_false_iff.mpr hf
      | tail _ hg => exact flat?_none (gs := gs) (i := i + 1) h g hg

theorem best?_some {f : Along → Option End} {s : Int} :
    ∀ {gs : List (Option Along)} {i : Nat} {b : Bound}, best? ρ n f s i gs = some b →
      ∃ m g, b.1 = i + m ∧ entry? gs (m + 1) = some (some g) ∧ f g = some b.2
  | [], _, _, h => nomatch h
  | g :: gs, i, b, h => by
    have next : best? ρ n f s (i + 1) gs = some b →
        ∃ m g', b.1 = i + m ∧ entry? (g :: gs) (m + 1) = some (some g') ∧ f g' = some b.2 := by
      intro h
      obtain ⟨m, g', h1, h2, h3⟩ := best?_some (gs := gs) (i := i + 1) h
      exact ⟨m + 1, g', by omega, h2, h3⟩
    have here : ∀ e, g.bind f = some e → (i, e) = b →
        ∃ m g', b.1 = i + m ∧ entry? (g :: gs) (m + 1) = some (some g') ∧ f g' = some b.2 := by
      rintro e he rfl
      cases g with
      | none => cases he
      | some g => exact ⟨0, g, rfl, rfl, he⟩
    unfold best? at h
    split at h
    · rename_i e b' he hb'
      split at h
      · exact here e he (Option.some.inj h)
      · exact next (hb'.trans h)
    · rename_i e he _; exact here e he (Option.some.inj h)
    · exact next h

theorem best?_tight {f : Along → Option End} {s : Int} :
    ∀ {gs : List (Option Along)} {i : Nat} {g : Along} {e : End}, some g ∈ gs → f g = some e →
      ∃ b, best? ρ n f s i gs = some b ∧ s * e.eval ρ n ≤ s * b.2.eval ρ n
  | g' :: gs, i, g, e, hg, he => by
    unfold best?
    cases hg with
    | head =>
      simp only [Option.bind_some, he]
      cases best? ρ n f s (i + 1) gs with
      | none => exact ⟨_, rfl, Int.le_refl _⟩
      | some b =>
        simp only
        split
        · exact ⟨_, rfl, Int.le_refl _⟩
        · exact ⟨_, rfl, by omega⟩
    | tail _ hg =>
      obtain ⟨b, hb, hl⟩ := best?_tight (s := s) (i := i + 1) hg he
      rw [hb]
      cases g'.bind f with
      | none => exact ⟨b, rfl, hl⟩
      | some e' =>
        simp only
        split
        · rename_i h'; exact ⟨_, rfl, Int.le_trans hl h'⟩
        · exact ⟨b, rfl, hl⟩

/-- **What the search finds checks.** -/
theorem coverAt?_ok {F : Fibre} {gs : List (Option Along)} {ps : List Piece}
    (hne : F.lo.eval ρ n ≤ F.hi.eval ρ n) (h : coverAt? F ρ n gs = some ps) :
    coverAt F ρ n gs ps = true := by
  have one : ∀ j g, entry? gs j = some (some g) →
      g.failsOn ρ n (F.lo.eval ρ n) (F.hi.eval ρ n) = true →
      coverAt F ρ n gs [⟨F.lo, F.hi, j⟩] = true := by
    intro j g hj hf
    simp [coverAt, pieceOk, coversFrom, hj, hf, hne]; omega
  simp only [coverAt?] at h
  split at h
  · rename_i j hj
    cases h
    obtain ⟨m, g, rfl, hg, hf⟩ := flat?_some hj
    exact one _ g (by rw [Nat.add_comm]; exact hg) (Along.flat_fails hf _ _)
  · split at h
    · rename_i l hl
      cases h
      obtain ⟨hl, hlt⟩ := Option.filter_eq_some_iff.mp hl
      obtain ⟨m, g, h1, h2, h3⟩ := best?_some hl
      exact one _ g (by rw [h1, Nat.add_comm]; exact h2)
        (Along.lower_fails h3 hne (of_decide_eq_true hlt))
    · rename_i u _ hu
      cases h
      obtain ⟨hu, hlt⟩ := Option.filter_eq_some_iff.mp hu
      obtain ⟨m, g, h1, h2, h3⟩ := best?_some hu
      exact one _ g (by rw [h1, Nat.add_comm]; exact h2)
        (Along.upper_fails h3 hne (of_decide_eq_true hlt))
    · rename_i hnl hnu
      split at h
      · rename_i l u hl hu
        split at h
        · rename_i hul
          cases h
          have h1 : l.2.eval ρ n ≤ F.hi.eval ρ n := by
            rw [hl] at hnl
            simpa [Option.filter] using hnl
          have h2 : F.lo.eval ρ n ≤ u.2.eval ρ n := by
            rw [hu] at hnu
            simpa [Option.filter] using hnu
          obtain ⟨m, g, e1, e2, e3⟩ := best?_some hl
          obtain ⟨m', g', e1', e2', e3'⟩ := best?_some hu
          rw [Nat.add_comm] at e1 e1'
          have k1 := Along.lower_fails (ρ := ρ) (n := n) e3 (p := F.lo.eval ρ n)
            (q := l.2.eval ρ n + -1) (by omega) (by omega)
          have k2 := Along.upper_fails (ρ := ρ) (n := n) e3' (p := u.2.eval ρ n + 1)
            (q := F.hi.eval ρ n) (by omega) (by omega)
          simp only [coverAt, List.all_cons, List.all_nil, pieceOk, coversFrom, End.eval_shift, e1,
            e1', e2, e2', k1, k2, Bool.and_true, Bool.and_eq_true, decide_eq_true_eq]
          and_intros <;> omega
        · cases h
      · cases h

/-- **The search is complete** (H3): where every parameter fails a guard that was read, it finds a
cover. -/
theorem coverAt?_complete {F : Fibre} {gs : List (Option Along)}
    (hne : F.lo.eval ρ n ≤ F.hi.eval ρ n)
    (hall : ∀ t, F.Mem ρ n t →
      ∃ g : Along, some g ∈ gs ∧ g.at ρ n t = false) :
    ∃ ps, coverAt? F ρ n gs = some ps := by
  simp only [coverAt?]
  split
  · exact ⟨_, rfl⟩
  · rename_i hf
    have hflat := flat?_none hf
    split
    · exact ⟨_, rfl⟩
    · exact ⟨_, rfl⟩
    · rename_i hnl hnu
      -- The tightest lower bound, or the fibre's start, is a parameter of the fibre.
      have why : ∀ t, F.Mem ρ n t →
          (∃ l, best? ρ n (Along.lower ρ n) 1 1 gs = some l ∧ t < l.2.eval ρ n) ∨
          ∃ u, best? ρ n (Along.upper ρ n) (-1) 1 gs = some u ∧ u.2.eval ρ n < t := by
        intro t ht
        obtain ⟨g, hg, hat⟩ := hall t ht
        rcases Along.fails_why hat with h | ⟨L, hL, hlt⟩ | ⟨U, hU, hlt⟩
        · rw [hflat g hg] at h; cases h
        · obtain ⟨b, hb, hle⟩ := best?_tight (ρ := ρ) (n := n) (s := 1) (i := 1) hg hL
          exact .inl ⟨b, hb, by omega⟩
        · obtain ⟨b, hb, hle⟩ := best?_tight (ρ := ρ) (n := n) (s := -1) (i := 1) hg hU
          exact .inr ⟨b, hb, by omega⟩
      have hU : ∀ u, best? ρ n (Along.upper ρ n) (-1) 1 gs = some u → F.lo.eval ρ n ≤ u.2.eval ρ n := by
        intro u hu
        rw [hu] at hnu
        simpa [Option.filter] using hnu
      cases hl : best? ρ n (Along.lower ρ n) 1 1 gs with
      | none =>
        rcases why _ ⟨Int.le_refl _, hne⟩ with ⟨l, h, _⟩ | ⟨u, h, hlt⟩
        · rw [hl] at h; cases h
        · have := hU u h; exact absurd hlt (by omega)
      | some l =>
        have hL : l.2.eval ρ n ≤ F.hi.eval ρ n := by
          rw [hl] at hnl
          simpa [Option.filter] using hnl
        by_cases hlo : F.lo.eval ρ n ≤ l.2.eval ρ n
        · rcases why _ ⟨hlo, hL⟩ with ⟨l', h, hlt⟩ | ⟨u, h, hlt⟩
          · rw [hl] at h; cases h; exact absurd hlt (by omega)
          · simp only [h, hlt, ite_true]; exact ⟨_, rfl⟩
        · rcases why _ ⟨Int.le_refl _, hne⟩ with ⟨l', h, hlt⟩ | ⟨u, h, hlt⟩
          · rw [hl] at h; cases h; exact absurd hlt (by omega)
          · have := hU u h; exact absurd hlt (by omega)

end Search

/-! ## The rule on a query with two private numbers -/

/-- The leading atoms along the fibre, by guard number. -/
def alongs {Γ : Ctx} {c : Ty} (F : Fibre) (ρ : Env Γ) (body : Tm (Two Γ) c) : List (Option Along) :=
  (leadAtoms body).map (along F ρ)

/-- The number of a value (`0` where it is none; the reader demands one). -/
def numOf {c : Ty} (v : Val c) : Nat := v.num?.getD 0

/-- **The reading of a term as a query with two private numbers**: `let a := free; let b := free; t`. -/
def readTwo {Γ : Ctx} {c : Ty} (ρ : Env Γ) : Tm Γ c → Val c → FibRead
  | .let_ (a := .nat) .free (.let_ (a := .nat) .free body), v => fibre? ρ body v
  | _, _ => .unreadable

/-- **A cover certificate checks** at an input and a value (X3). -/
def coverOk {Γ : Ctx} {c : Ty} (ρ : Env Γ) : Tm Γ c → Val c → List Piece → Bool
  | .let_ (a := .nat) .free (.let_ (a := .nat) .free body), v, ps =>
    match fibre? ρ body v with
    | .line F => coverAt F ρ (numOf v) (alongs F ρ body) ps
    | _ => false
  | _, _, _ => false

/-- **The cover found** at an input and a value. -/
def cover? {Γ : Ctx} {c : Ty} (ρ : Env Γ) : Tm Γ c → Val c → Option (List Piece)
  | .let_ (a := .nat) .free (.let_ (a := .nat) .free body), v =>
    match fibre? ρ body v with
    | .line F => coverAt? F ρ (numOf v) (alongs F ρ body)
    | _ => none
  | _, _ => none

theorem fibre?_num {Γ : Ctx} {c : Ty} {ρ : Env Γ} {body : Tm (Two Γ) c} {v : Val c}
    (h : fibre? ρ body v ≠ .unreadable) : v.num? = some (numOf v) := by
  cases hn : v.num? with
  | none => unfold fibre? at h; rw [hn] at h; split at h <;> simp_all
  | some n => simp [numOf, hn]

/-- The fibre's interval is not empty where the reader gives a fibre. -/
theorem fibre?_nonempty {Γ : Ctx} {c : Ty} {ρ : Env Γ} {body : Tm (Two Γ) c} {v : Val c} {F : Fibre}
    (h : fibre? ρ body v = .line F) : F.lo.eval ρ (numOf v) ≤ F.hi.eval ρ (numOf v) := by
  have hu : fibre? ρ body v ≠ .unreadable := by rw [h]; exact nofun
  obtain ⟨d, s, -, hs, -, -, he⟩ := fibre?_view (fibre?_num hu) hu
  rw [h] at he
  split at he
  · cases he
  · cases he
    simp only [sumFibre, End.eval_const, restEnd_eval hs]; omega

/-- **H3, soundness**: a checked cover excludes the value. -/
theorem coverOk_excl {Γ : Ctx} {c : Ty} {ρ : Env Γ} {e : Tm Γ c} {v : Val c} {ps : List Piece}
    (h : coverOk ρ e v ps = true) (hv : Total v) : ¬ Derives ρ e v := by
  intro hd
  unfold coverOk at h
  split at h
  · rename_i body _ _
    split at h
    · rename_i F hF
      obtain ⟨u, -, hd⟩ := Derives.let_iff.mp hd
      obtain ⟨w, -, hd⟩ := Derives.let_iff.mp hd
      obtain ⟨t, a, b, ht, rfl, rfl, hu⟩ :=
        fibre?_represents (fibre?_num (by rw [hF]; exact nofun)) hF hv hd
      obtain ⟨g, hg, hat⟩ := coverAt_spec h ht
      obtain ⟨at_, hm, hal⟩ := List.mem_map.mp hg
      have := (along_holds hal hu).mp (leadAtoms_holds hv hd at_ hm)
      rw [hat] at this; cases this
    · cases h
  · cases h

/-- What the search finds checks. -/
theorem cover?_ok {Γ : Ctx} {c : Ty} {ρ : Env Γ} {e : Tm Γ c} {v : Val c} {ps : List Piece}
    (h : cover? ρ e v = some ps) : coverOk ρ e v ps = true := by
  unfold cover? at h
  unfold coverOk
  split at h
  · split at h
    · rename_i F hF
      simp only [hF]
      exact coverAt?_ok (fibre?_nonempty hF) h
    · cases h
  · cases h

theorem coverAt?_size {Γ : Ctx} {F : Fibre} {ρ : Env Γ} {n : Nat} {gs : List (Option Along)}
    {ps : List Piece} (h : coverAt? F ρ n gs = some ps) : ps.length ≤ 2 := by
  simp only [coverAt?] at h
  repeat' split at h
  all_goals first | (cases h; simp only [List.length_cons, List.length_nil]; decide) | cases h

/-- **A cover found has at most two pieces**, whatever the value (X3). -/
theorem cover?_size {Γ : Ctx} {c : Ty} {ρ : Env Γ} {e : Tm Γ c} {v : Val c} {ps : List Piece}
    (h : cover? ρ e v = some ps) : ps.length ≤ 2 := by
  unfold cover? at h
  split at h
  · split at h
    · exact coverAt?_size h
    · cases h
  · cases h

/-- **H3, completeness**: where any cover checks, the search finds one. -/
theorem cover?_of_coverOk {Γ : Ctx} {c : Ty} {ρ : Env Γ} {e : Tm Γ c} {v : Val c} {ps : List Piece}
    (h : coverOk ρ e v ps = true) : ∃ ps', cover? ρ e v = some ps' := by
  unfold coverOk at h
  unfold cover?
  split at h
  · split at h
    · rename_i F hF
      simp only [hF]
      exact coverAt?_complete (fibre?_nonempty hF) fun t ht => coverAt_spec h ht
    · cases h
  · cases h

/-- Whether an atom is in the cover's scope at a fibre: its public operands are numbers (step M6.3,
X4: every coefficient is read). -/
def inScope {Γ : Ctx} (F : Fibre) (ρ : Env Γ) (g : Atom (Two Γ)) : Bool := (along F ρ g).isSome

theorem exists_of_all_false {α : Type} {p : α → Bool} :
    ∀ {l : List α}, l.all p = false → ∃ x ∈ l, p x = false
  | [], h => nomatch h
  | x :: xs, h => by
    cases hp : p x with
    | false => exact ⟨x, .head _, hp⟩
    | true =>
      rw [List.all_cons, hp, Bool.true_and] at h
      obtain ⟨y, hy, h'⟩ := exists_of_all_false h
      exact ⟨y, .tail _ hy, h'⟩

/-- **H3, the exact form**: where every guard is in scope, a cover is found exactly when the value is
excluded. -/
theorem cover?_iff {Γ : Ctx} {c : Ty} {ρ : Env Γ} {body : Tm (Two Γ) c} {v : Val c} {F : Fibre}
    (hv : Total v) (hF : fibre? ρ body v = .line F) (hs : ∀ g ∈ leadAtoms body, inScope F ρ g = true) :
    (∃ ps, cover? ρ (.let_ .free (.let_ .free body)) v = some ps) ↔
      ¬ Derives ρ (.let_ .free (.let_ .free body)) v := by
  constructor
  · rintro ⟨ps, h⟩; exact coverOk_excl (cover?_ok h) hv
  · intro hnd
    show ∃ ps, (match fibre? ρ body v with
      | .line F => coverAt? F ρ (numOf v) (alongs F ρ body) | _ => none) = some ps
    simp only [hF]
    have hn := fibre?_num (v := v) (ρ := ρ) (body := body) (by rw [hF]; exact nofun)
    refine coverAt?_complete (fibre?_nonempty hF) fun t ht => ?_
    obtain ⟨a, b, hu, hd⟩ := fibre?_reconstructs hn hF ht
    -- Some guard fails at the member: otherwise it is a preimage.
    cases hall : (leadAtoms body).all (fun g => ((along F ρ g).map (·.at ρ (numOf v) t)).getD false) with
    | true =>
      refine absurd (Derives.let_iff.mpr ⟨.ofNat a, .free, Derives.let_iff.mpr ⟨.ofNat b, .free,
        derives_of_lead (fun g hg => ?_) hd⟩⟩) hnd
      have h1 := List.all_eq_true.mp hall g hg
      cases hal : along F ρ g with
      | none => rw [hal] at h1; cases h1
      | some l => rw [hal] at h1; exact (along_holds hal hu).mpr h1
    | false =>
      obtain ⟨g, hg, h1⟩ := exists_of_all_false hall
      have h2 := hs g hg
      unfold inScope at h2
      cases hal : along F ρ g with
      | none => rw [hal] at h2; cases h2
      | some l =>
        rw [hal] at h1
        exact ⟨l, List.mem_map.mpr ⟨g, hg, hal⟩, by simpa using h1⟩

/-- **No preimage** (X4): the value is below every result. -/
theorem readTwo_empty {Γ : Ctx} {c : Ty} {ρ : Env Γ} {e : Tm Γ c} {v : Val c} {m : Nat}
    (h : readTwo ρ e v = .empty m) (hv : Total v) : numOf v < m ∧ ¬ Derives ρ e v := by
  unfold readTwo at h
  split at h
  · have hn := fibre?_num (fun e => nomatch h.symm.trans e)
    obtain ⟨h1, h2⟩ := fibre?_empty hn h
    refine ⟨h1, fun hd => ?_⟩
    obtain ⟨u, -, hd⟩ := Derives.let_iff.mp hd
    obtain ⟨w, -, hd⟩ := Derives.let_iff.mp hd
    obtain ⟨n', h3, h4⟩ := h2 u w v hv hd
    rw [hn] at h3; cases h3
    omega
  · cases h

end Cleap.Bridge.SumFibre
