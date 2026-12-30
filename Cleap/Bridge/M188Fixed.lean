import Cleap.Bridge.M180Nearest
import Cleap.Bridge.M179Ways

/-!
# Cleap.Bridge.M188Fixed: how an input has to change so that one requested number is a result (step M188)

doc/TASK-LEAN-AFTER-1440.md M188; doc/reports/REPORT-M188.md, doc/reports/REPORT-M188A.md. For a request for any result `#logic_neg_find (changing := x)` says how an input has to change so that there is one. Here the user keeps the requested number, and asks how the input has to change for that one.

**The question about one number is the question about any result, for the query with one more guard.** `pin m e` is the query `e` with the guard "the result is `m`" at each of its results. So nothing has to be searched, read or proved again:

* `pin_derives`: `pin m e` has exactly the result `m`, and has it exactly where `e` has it.
* `ways_pin`: its alternatives are those of `e`, each with the guard. So they keep their numbers.
* `Nearest.For`: what an answer says of the requested value. **It speaks of `e`, and never of `pin m e`.** The value stands once in it, and is the same before and after the change.
* `fixed_reading`: step M180's answer for `pin m e` says that. `again`: with the new number the request has a "yes".
* `no_nearer`: a change for one number is never nearer than the change for any result.

`#logic_neg_find (changing := x)` uses this for a request for one value (step M188A).
-/

namespace Cleap.Bridge.M188Fixed

open Cleap.Source (Ctx Ty Tm Val Env Total Derives Rel)
open Cleap.Bridge.M98Source (Side)
open Cleap.Bridge.M50Numbers (Nums Reads)
open Cleap.Bridge.M148Short (inputs)
open Cleap.Bridge.M157Reached (put)
open Cleap.Bridge.M167Repair (Far Works Found)
open Cleap.Bridge.M178Ways (ways)
open Cleap.Bridge.M180Nearest
open Cleap.Bridge.NegFind.Change (putN)

/-! ## One more guard -/

/-- "The innermost name is `m`". -/
def isNumber {Γ : Ctx} (m : Nat) : Tm (.nat :: Γ) .bit := .atom .eq [(1, .here)] (-m)

/-- **The query with the guard "the result is `m`".** The guard is put where the result is written, so the query stays a list of names, guards and choices. -/
def pin (m : Nat) : {Γ : Ctx} → Tm Γ .nat → Tm Γ .nat
  | _, .let_ e body => .let_ e (pin m body)
  | _, .guard c e => .guard c (pin m e)
  | _, .choice l r => .choice (pin m l) (pin m r)
  | _, e => .let_ e (.guard (isNumber m) (.var .here))

theorem isNumber_iff {Γ : Ctx} {ρ : Env Γ} {u : Val .nat} {m : Nat} : Derives (.cons u ρ) (isNumber m) .one ↔ u = .ofNat m := by
  constructor
  · intro h
    cases h with
    | atom hs ht =>
      have hs : (match u.num?, some (0 : Int) with | some n, some s => some ((1 : Int) * n + s) | _, _ => none) = some _ := hs
      cases hn : u.num? with
      | none => rw [hn] at hs; cases hs
      | some n =>
        rw [hn] at hs
        cases hs
        have ht : (1 : Int) * n + 0 + -(m : Int) = 0 := of_decide_eq_true ht
        rw [PairSound.eq_ofNat_of_num? hn, show n = m by omega]
  · rintro rfl
    refine .atom (s := (1 : Int) * m + 0) ?_ (decide_eq_true (?_ : _ + -(m : Int) = 0))
    · show (match (Val.ofNat m).num?, some (0 : Int) with | some n, some s => some ((1 : Int) * n + s) | _, _ => none) = some _
      rw [PairSound.num?_ofNat]
    · omega

/-- **The query with the guard has the result `m` and no other**, exactly where the query has it. -/
theorem pin_derives (m : Nat) {Γ : Ctx} (e : Tm Γ .nat) : ∀ {ρ : Env Γ} {v : Val .nat}, Total v → (Derives ρ (pin m e) v ↔ v = .ofNat m ∧ Derives ρ e v) := by
  fun_induction pin m e with
  | case1 _ _ e body ih =>
    intro ρ v ht
    constructor
    · intro h
      cases h with
      | bot => cases ht
      | let_ hu h => exact ⟨((ih ht).mp h).1, .let_ hu ((ih ht).mp h).2⟩
    · rintro ⟨hv, h⟩
      cases h with
      | bot => cases ht
      | let_ hu h => exact .let_ hu ((ih ht).mpr ⟨hv, h⟩)
  | case2 _ c e ih =>
    intro ρ v ht
    constructor
    · intro h
      cases h with
      | bot => cases ht
      | guard hc h => exact ⟨((ih ht).mp h).1, .guard hc ((ih ht).mp h).2⟩
    · rintro ⟨hv, h⟩
      cases h with
      | bot => cases ht
      | guard hc h => exact .guard hc ((ih ht).mpr ⟨hv, h⟩)
  | case3 _ l r hl hr =>
    intro ρ v ht
    constructor
    · intro h
      cases h with
      | bot => cases ht
      | choiceL h => exact ⟨((hl ht).mp h).1, .choiceL ((hl ht).mp h).2⟩
      | choiceR h => exact ⟨((hr ht).mp h).1, .choiceR ((hr ht).mp h).2⟩
    · rintro ⟨hv, h⟩
      cases h with
      | bot => cases ht
      | choiceL h => exact .choiceL ((hl ht).mpr ⟨hv, h⟩)
      | choiceR h => exact .choiceR ((hr ht).mpr ⟨hv, h⟩)
  | case4 =>
    intro ρ v ht
    constructor
    · intro h
      cases h with
      | bot => cases ht
      | let_ hu h => cases h with
        | bot => cases ht
        | guard hc h =>
          cases isNumber_iff.mp hc
          cases h with
          | bot => cases ht
          | var h => cases Cleap.Source.Total.le_eq ht h; exact ⟨rfl, hu⟩
    · rintro ⟨rfl, h⟩
      exact .let_ h (.guard (isNumber_iff.mpr rfl) (.var (Cleap.Source.Le.refl _)))

/-- **The alternatives stay the same, each with the guard**, and in their order. -/
theorem ways_pin (m : Nat) {Γ : Ctx} (e : Tm Γ .nat) : ways (pin m e) = (ways e).map (pin m) := by
  fun_induction pin m e with
  | case1 _ _ e body ih =>
    simp only [ways, ih, List.map_flatMap, List.map_map, Function.comp_def, pin]
  | case2 _ c e ih => simp only [ways, ih, List.map_map, Function.comp_def, pin]
  | case3 _ l r hl hr => simp only [ways, hl, hr, List.map_append]
  | case4 _ e h1 h2 h3 => cases e <;> first | exact (h1 _ _ _ rfl).elim | exact (h2 _ _ rfl).elim | exact (h3 _ _ rfl).elim | simp [ways, pin, isNumber]

/-! ## What is said of one number -/

section Meaning

variable {Γ : Ctx} {ρ : Env Γ} {ns : Nums Γ} {e : Tm Γ .nat} {v : Val .nat} {i : Nat} {side : Side}

/-- `n` is in this direction from today's number, and **with it `v` is a result**. All other inputs are as today. -/
def WorksFor (ρ : Env Γ) (e : Tm Γ .nat) (v : Val .nat) (i : Nat) (side : Side) (n : Nat) : Prop := Far side ((inputs ρ).getD i 0) n ∧ Derives (put ρ i n) e v

/-- Alternative `w` has the value at the number `n`. -/
def ByWayFor (ρ : Env Γ) (e : Tm Γ .nat) (v : Val .nat) (i : Nat) (side : Side) (w n : Nat) : Prop := ∃ b, (ways e)[w]? = some b ∧ WorksFor ρ b v i side n

/-- Every number that makes `v` a result is `n` or further, and `n` isn't today's. -/
def LeastFor (ρ : Env Γ) (e : Tm Γ .nat) (v : Val .nat) (i : Nat) (side : Side) (n : Nat) : Prop :=
  n ≠ (inputs ρ).getD i 0 ∧ Far side ((inputs ρ).getD i 0) n ∧ ∀ m, WorksFor ρ e v i side m → Far side n m

/-- **What the answer says of the value `v`.** -/
def _root_.Cleap.Bridge.M180Nearest.Nearest.For (ρ : Env Γ) (e : Tm Γ .nat) (v : Val .nat) (i : Nat) (side : Side) : Nearest → Prop
  | .exactly n w => LeastFor ρ e v i side n ∧ WorksFor ρ e v i side n ∧ ByWayFor ρ e v i side w n
  | .enough n w least => n ≠ (inputs ρ).getD i 0 ∧ WorksFor ρ e v i side n ∧ ByWayFor ρ e v i side w n ∧ ∀ l, least = some l → LeastFor ρ e v i side l
  | .atLeast n => LeastFor ρ e v i side n
  | .never => ∀ n, ¬ WorksFor ρ e v i side n

theorem works_pin {m n : Nat} : Works ρ (pin m e) i side n ↔ WorksFor ρ e (.ofNat m) i side n :=
  and_congr_right fun _ => ⟨fun ⟨_, ht, h⟩ => let ⟨hv, h⟩ := (pin_derives m e ht).mp h; hv ▸ h, fun h => ⟨_, Total.ofNat m, (pin_derives m e (Total.ofNat m)).mpr ⟨rfl, h⟩⟩⟩

theorem byWay_pin {m w n : Nat} (h : ByWay ρ (pin m e) i side w n) : ByWayFor ρ e (.ofNat m) i side w n := by
  obtain ⟨b, hb, h⟩ := h
  rw [ways_pin, List.getElem?_map] at hb
  obtain ⟨c, hc, rfl⟩ := Option.map_eq_some_iff.mp hb
  exact ⟨c, hc, works_pin.mp h⟩

/-- An alternative's value is the query's. -/
theorem ByWayFor.works {w n : Nat} (h : ByWayFor ρ e v i side w n) : WorksFor ρ e v i side n :=
  let ⟨b, hb, hf, h⟩ := h; ⟨hf, (M178Ways.derives_iff e).mpr ⟨b, List.mem_of_getElem? hb, h⟩⟩

/-- **From the query with the guard to the value.** -/
theorem for_pin {m : Nat} : ∀ {a : Nearest}, a.Means ρ (pin m e) i side → a.For ρ e (.ofNat m) i side
  | .exactly _ _, ⟨⟨h1, h2, h3⟩, h4⟩ => ⟨⟨h1, h2.1, fun k hk => h3 k (works_pin.mpr hk)⟩, works_pin.mp h2, byWay_pin h4⟩
  | .enough _ _ _, ⟨h1, h2, h3⟩ => ⟨h1, works_pin.mp h2.works, byWay_pin h2, fun l hl => let ⟨h4, h5, h6⟩ := h3 l hl; ⟨h4, h5, fun k hk => h6 k (works_pin.mpr hk)⟩⟩
  | .atLeast _, ⟨h1, h2, h3⟩ => ⟨h1, h2, fun k hk => h3 k (works_pin.mpr hk)⟩
  | .never, h => fun k hk => h k (works_pin.mpr hk)

/-- **What the kernel checks**: the answer for the query with the guard, computed on the request's own term, input and value. -/
theorem fixed_reading {input : NegTable.Inp Γ} {hv : Total v} {m : Nat} (h : NegFind.Reading input (.value v hv) ns (some m)) {fs : List (Option Found)} {plan : Option Plan} {a : Nearest}
    (ha : nearest? ns (pin m e) i side fs plan = .ok a) : a.For (NegTable.Inp.env input) e v i side := by
  rw [PairSound.eq_ofNat_of_num? (show v.num? = some m from h.value)]
  exact for_pin (nearest_ok h.inputs ha)

/-- **Asked again with the new number, the same value is a result.** -/
theorem again {hv : Total v} {n : Nat} (h : WorksFor ρ e v i side n) : M33First.Yes (put ρ i n) e (.value v hv) := h.2

/-- **For one number the input never has to change less than for any result.** -/
theorem no_nearer {n k : Nat} (hv : Total v) (h : ∀ m, Works ρ e i side m → Far side n m) (hk : WorksFor ρ e v i side k) : Far side n k := h k ⟨hk.1, v, hv, hk.2⟩

/-- And any result is the nearest of the results: what works for any works for one. -/
theorem works_some {n : Nat} : Works ρ e i side n ↔ ∃ v, Total v ∧ WorksFor ρ e v i side n :=
  ⟨fun ⟨hf, v, ht, h⟩ => ⟨v, ht, hf, h⟩, fun ⟨v, ht, hf, h⟩ => ⟨hf, v, ht, h⟩⟩

end Meaning

end Cleap.Bridge.M188Fixed
