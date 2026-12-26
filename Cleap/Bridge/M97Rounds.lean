import Cleap.Bridge.M76Loop
import Cleap.Bridge.M97Tables

/-!
# Cleap.Bridge.M97Rounds: a restart begins with no larger number than the round before it had (step M97)

doc/TASK-LEAN-AFTER-867.md M97; doc/reports/REPORT-M97.md.

* `made`: the tables of one round that its facts are read off, with its first one. They are computed as steps M30 and M41 compute them.
* `next_facts`, `next_peak`: **for steps M30 and M41**: one of these tables has a number at least as large as any in the next round's first table. The facts of the next
  round are named rows again, so this goes on from round to round.
* `find_start`: **for step M76's finder**: if its limit refuses the first table of any round, then it is that of the first round. So the check at a restart never refuses,
  which step M76 had seen and not proved.

A first table can still be larger than the first table before it (`M97Tests.grows`). It is a pivot or a sum of step M41 in the
table that first goes above an old maximum, and never the restart. **Nothing here is trusted**, and no rule, table or command reads this module.
-/

namespace Cleap.Bridge.M97Rounds

open Cleap.Bridge.LeastPoint hiding Row
open Cleap.Bridge.M23Round
open Cleap.Bridge.M30Bound
open Cleap.Bridge.M57Bits (numbers Wide Gauge Tab.all Tab.size Op len len_le longest_le foldl_max_le foldr_max_le foldr_max_mem le_longest enters_ok leaves_pos pivot_size foldl_some)
open Cleap.Bridge.M87Exact (Vec Good)
open Cleap.Bridge.M87Run (picked)
open Cleap.Bridge.M97Facts
open Cleap.Bridge.M97Tables
open Cleap.Bridge.AbsCases (unit)

variable {n : Nat} {gs : List Con} {st st₀ : State} {ρ : Src → Vec} {t : Tab}

/-! ## Sums with small coefficients -/

/-- Different unknowns, with coefficients of 1, 0 or -1. Step M41's sums are such (`directions_thin`). -/
structure Thin (n : Nat) (dir : M41Pair.Direction) : Prop where
  small : ∀ cj ∈ dir, cj.2 < n ∧ cj.1.natAbs ≤ 1
  apart : (dir.map (·.2)).Nodup

theorem sum_light {n : Nat} : ∀ {ds : M41Pair.Direction}, (∀ cj ∈ ds, cj.1.natAbs ≤ 1) → (ds.map (·.2)).Nodup → ∀ i,
    ((ds.map fun (c, j) => c * vec (unit n j (-1), 0) i).sum).natAbs ≤ 1 ∧
      ((∀ cj ∈ ds, i ≠ cj.2 + 1) → (ds.map fun (c, j) => c * vec (unit n j (-1), 0) i).sum = 0)
  | [], _, _, _ => ⟨Nat.zero_le _, fun _ => rfl⟩
  | (c, j) :: ds, h, hn, i => by
    obtain ⟨h1, h2⟩ := List.nodup_cons.mp hn
    obtain ⟨h3, h4⟩ := sum_light (n := n) (fun cj h' => h cj (.tail _ h')) h2 i
    show (c * vec (unit n j (-1), 0) i + (ds.map _).sum).natAbs ≤ 1 ∧ (_ → c * vec (unit n j (-1), 0) i + (ds.map _).sum = 0)
    by_cases e : i = j + 1
    · have hz := h4 fun cj hm e' => h1 (List.mem_map.mpr ⟨cj, hm, Nat.succ.inj (e'.symm.trans e)⟩)
      rw [hz, Int.add_zero, Int.natAbs_mul]
      refine ⟨Nat.le_trans (Nat.mul_le_mul (h _ (.head _)) ((unit_light n j).2 i)) (Nat.le_refl 1), fun h => absurd e (h _ (.head _))⟩
    · rw [unit_vec, ite_eq_right fun h => e h.1, Int.mul_zero, Int.zero_add]
      exact ⟨h3, fun h => h4 fun cj hm => h cj (.tail _ hm)⟩

theorem directions_thin (lim : M41Pair.Limits) (n : Nat) : ∀ dir ∈ M41Pair.directions lim n, Thin n dir := by
  have two : ∀ {i j : Nat} {a b : Int}, j < i → i < n → a.natAbs ≤ 1 → b.natAbs ≤ 1 → Thin n [(a, j), (b, i)] := by
    intro i j a b h1 h2 ha hb
    refine ⟨fun cj h => ?_, List.nodup_cons.mpr ⟨fun h => ?_, List.nodup_cons.mpr ⟨nofun, .nil⟩⟩⟩
    · cases h with
      | head => exact ⟨Nat.lt_trans h1 h2, ha⟩
      | tail _ h => cases h with
        | head => exact ⟨h2, hb⟩
        | tail _ h => cases h
    · have : j = i := List.mem_singleton.mp h
      omega
  intro dir h
  rcases List.mem_append.mp h with h | h
  · split at h
    · obtain ⟨j, hj, rfl⟩ := List.mem_map.mp h
      refine ⟨fun cj h => ?_, List.nodup_cons.mpr ⟨nofun, .nil⟩⟩
      rw [List.mem_singleton.mp h]; exact ⟨List.mem_range.mp hj, Nat.le_refl 1⟩
    · cases h
  · split at h
    · obtain ⟨i, hi, h⟩ := List.mem_flatMap.mp h
      obtain ⟨j, hj, h⟩ := List.mem_flatMap.mp h
      have hi := List.mem_range.mp hi
      have hj := List.mem_range.mp hj
      cases h with
      | head => exact two hj hi (Nat.le_refl 1) (Nat.le_refl 1)
      | tail _ h => cases h with
        | head => exact two hj hi (Nat.le_refl 1) (Nat.le_refl 1)
        | tail _ h => cases h with
          | head => exact two hj hi (Nat.le_refl 1) (Nat.le_refl 1)
          | tail _ h => cases h with
            | head => exact two hj hi (Nat.le_refl 1) (Nat.le_refl 1)
            | tail _ h => cases h
    · cases h

/-! ## The simplex method -/

/-- What a property has to survive in `Tab.bound j`: a pivot whose entry is positive, in a column where the wanted equation's entry is negative. -/
def Kept (j : Nat) (P : Tab → Prop) : Prop := ∀ (t : Tab) (p : Eqn) (q : Nat), P t → p ∈ t.eqns → 0 < p.entries.getD q 0 →
  (∀ r, t.eqns.find? (·.owner == .unknown j) = some r → r.entries.getD q 0 < 0) → P (t.pivot p q)

theorem settle_keeps {P : Tab → Prop} (step : ∀ t p q, P t → p ∈ t.eqns → p.entries.getD q 0 ≠ 0 → P (t.pivot p q)) :
    ∀ (fuel : Nat) {t u : Tab} {k : Nat}, P t → t.settle fuel = (.reached u, k) → P u := by
  intro fuel
  induction fuel with
  | zero =>
    intro t u k h e
    unfold Tab.settle at e
    dsimp only at e
    revert e
    generalize t.eqns.foldl _ _ = bad
    cases bad with
    | none => intro e; cases e; exact h
    | some r => dsimp only; cases t.enters r (· < 0) with
      | none => intro e; cases e
      | some q => intro e; cases e
  | succ fuel ih =>
    intro t u k h e
    unfold Tab.settle at e
    dsimp only at e
    revert e
    generalize e1 : t.eqns.foldl _ _ = bad
    cases bad with
    | none => intro e; cases e; exact h
    | some r =>
      have hr : r ∈ t.eqns := by
        refine picked (fun b r a h => ?_) e1
        split at h
        · exact .inl h
        · split at h
          · split at h
            · cases h; exact .inr rfl
            · exact .inl h
          · cases h; exact .inr rfl
      dsimp only
      cases e2 : t.enters r (· < 0) with
      | none => intro e; cases e
      | some q =>
        have nz : r.entries.getD q 0 ≠ 0 := by have := of_decide_eq_true (enters_ok e2); omega
        intro e; exact ih (step t r q h hr nz) e

/-- `leaves_pos` with its sign. -/
theorem leaves_above {t : Tab} {q : Nat} {f : Option Eqn → Eqn → Option Eqn}
    (hf : ∀ b r a, f b r = some a → b = some a ∨ (r = a ∧ 0 < r.entries.getD q 0)) {p : Eqn} (h : t.eqns.foldl f none = some p) : p ∈ t.eqns ∧ 0 < p.entries.getD q 0 :=
  foldl_some (P := fun p => p ∈ t.eqns ∧ 0 < p.entries.getD q 0) (fun b r hr hb a ha => (hf b r a ha).elim (hb a) fun e => e.1 ▸ ⟨hr, e.2⟩) (b := none) (fun _ h => nomatch h) p h

/-- What the end of `Tab.bound` gives. -/
def Ends (j : Nat) (P : Tab → Prop) : Best → Prop
  | .bounded u r => P u ∧ r ∈ u.eqns ∧ r.owner = .unknown j
  | .unbounded u => P u
  | .spent => True

theorem bound_keeps {j : Nat} {P : Tab → Prop} (step : Kept j P) : ∀ (fuel : Nat) {t : Tab}, P t → Ends j P (t.bound j fuel).1 := by
  have found : ∀ {t : Tab} {r : Eqn}, t.eqns.find? (·.owner == .unknown j) = some r → r ∈ t.eqns ∧ r.owner = .unknown j := fun {t r} e =>
    ⟨List.mem_of_find?_eq_some e, beq_iff_eq.mp (List.find?_some (p := fun x : Eqn => x.owner == .unknown j) e)⟩
  intro fuel
  induction fuel with
  | zero =>
    intro t h
    unfold Tab.bound
    dsimp only
    generalize e : t.eqns.find? _ = owned
    cases owned <;> dsimp only
    case' none => generalize t.columns.findIdx? _ = enters
    case' some => generalize t.enters _ _ = enters
    all_goals
      cases enters with
      | none => first | exact ⟨h, found e⟩ | exact h
      | some q =>
        dsimp only
        generalize t.eqns.foldl _ _ = leaves
        cases leaves with
        | none => exact h
        | some p => trivial
  | succ fuel ih =>
    intro t h
    unfold Tab.bound
    dsimp only
    generalize e : t.eqns.find? _ = owned
    have sign : ∀ {q : Nat}, (match owned with | some r => t.enters r (· < 0) | none => t.columns.findIdx? (· == Src.unknown j)) = some q →
        ∀ r, t.eqns.find? (·.owner == .unknown j) = some r → r.entries.getD q 0 < 0 := by
      intro q hq r hr
      rw [e] at hr
      cases hr
      exact of_decide_eq_true (enters_ok hq)
    revert sign
    cases owned <;> dsimp only
    case' none => generalize t.columns.findIdx? _ = enters
    case' some => generalize t.enters _ _ = enters
    all_goals
      intro sign
      cases enters with
      | none => first | exact ⟨h, found e⟩ | exact h
      | some q =>
        dsimp only
        generalize e1 : t.eqns.foldl _ _ = leaves
        cases leaves with
        | none => exact h
        | some p =>
          obtain ⟨hp, pos⟩ := leaves_above (q := q) (fun b r a h => by
            split at h
            · exact .inl h
            · next k =>
              have k := Int.not_le.mp k
              split at h
              · cases h; exact .inr ⟨rfl, k⟩
              · split at h
                · cases h; exact .inr ⟨rfl, k⟩
                · exact .inl h) e1
          exact ih (step t p q h hp pos (sign rfl))

/-! ## One round -/

/-- No equation belongs to the place `n` of a sum. -/
def Plain (n : Nat) (t : Tab) : Prop := ∀ r ∈ t.eqns, r.owner ≠ .unknown n

theorem Plain.pivot (h : Plain n t) (hr : Real n gs st ρ t) {p : Eqn} (hp : p ∈ t.eqns) {q : Nat} (ha : p.entries.getD q 0 ≠ 0) : Plain n (t.pivot p q) := by
  intro r hm e
  obtain ⟨_, _, _, hm⟩ := pivot_row hm
  rcases hm with ⟨_, _, _, ho, _⟩ | ⟨u, hu, _, ho, _⟩
  · have hq := column_lt hr.good hp ha
    rw [e, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hq] at ho
    have := hr.columns _ (List.getElem_mem hq)
    rw [show t.columns[q] = .unknown n from ho.symm] at this
    exact this.place
  · exact h u hu (ho.symm.trans e)

theorem start_plain (h : Told n gs st) : Plain n (start n st.facts) := by
  intro r hr e
  obtain ⟨f, hf, rfl⟩ := List.mem_map.mp hr
  have := meaning_eq (h.facts f hf)
  rw [show f.1 = .unknown n from e] at this
  exact this.place

/-- Where a state's facts are from: the round began with them, or no number of them is above `M`. -/
structure Grown (n : Nat) (gs : List Con) (M : Nat) (st₀ st : State) : Prop where
  told : Told n gs st
  longer : Longer st₀ st
  keeps : ∀ f ∈ st₀.facts, f ∈ st.facts
  facts : ∀ f ∈ st.facts, f ∈ st₀.facts ∨ Below M f.2

theorem Grown.refl {M : Nat} (h : Told n gs st) : Grown n gs M st st := ⟨h, .refl st, fun _ h => h, fun _ h => .inl h⟩

/-- **One new fact from a table** whose numbers are at most `M`. -/
theorem Grown.table {M : Nat} (h : Grown n gs M st₀ st) (hr : Real n gs st₀ ρ t) {r : Eqn} (hm : r ∈ t.eqns) (hl : Light (ρ r.owner))
    (hM : ∀ z ∈ Tab.all t, z.natAbs ≤ M) (limit : Nat) (divisor : Row → Nat) : Grown n gs M st₀ (st.add n gs limit (lowest (t.parts r)) divisor) := by
  obtain ⟨h1, h2, h3⟩ := add_facts h.told limit (lowest (t.parts r)) divisor
  refine ⟨h1, h.longer.trans h2, fun f hf => add_keeps limit _ _ f (h.keeps f hf), fun f hf => ?_⟩
  rcases h3 f hf with hf | hf
  · exact h.facts f hf
  · refine .inr fun i => Nat.le_trans ((hr.longer h.longer).made h.told hm hl hf i) (Nat.max_le.mpr ⟨hM _ (.head _), hM _ (.tail _ ?_)⟩)
    exact List.mem_flatMap.mpr ⟨r, hm, .head _⟩

/-- **The tables that the unknowns' bounds are read off**, computed as `bounds` does. -/
def read : List Nat → Nat → Tab → List Tab
  | [], _, _ => []
  | j :: js, fuel, t => match t.bound j fuel with
    | (.spent, _) => []
    | (.unbounded u, k) => u :: read js k u
    | (.bounded u _, k) => u :: read js k u

/-- The tables that the bounds of step M41's sums are read off, each with the row for its sum. -/
def readSums (n : Nat) : List M41Pair.Direction → Nat → Tab → List Tab
  | [], _, _ => []
  | dir :: dirs, fuel, t => match ({ t with eqns := t.eqns ++ [M41Pair.objective n t dir] } : Tab).bound n fuel with
    | (.spent, _) => []
    | (.unbounded u, k) => u :: readSums n dirs k { u with eqns := u.eqns.filter (·.owner != .unknown n) }
    | (.bounded u _, k) => u :: readSums n dirs k { u with eqns := u.eqns.filter (·.owner != .unknown n) }

/-- The unknowns' bounds, one after another. -/
theorem bounds_grow {M : Nat} (limit : Nat) : ∀ (js : List Nat) (fuel : Nat) {t : Tab} {st st' : State} {k : Nat},
    (∀ j ∈ js, j < n) → (∀ u ∈ read js fuel t, ∀ z ∈ Tab.all u, z.natAbs ≤ M) → Real n gs st₀ (meaning n gs st₀) t → Plain n t → Grown n gs M st₀ st → bounds n gs limit js fuel t st = (.inr st', k) → Grown n gs M st₀ st' := by
  intro js
  induction js with
  | nil => intro fuel t st st' k _ _ _ _ h e; cases e; exact h
  | cons j js ih =>
    intro fuel t st st' k hj hM hr hp h e
    unfold bounds at e
    unfold read at hM
    dsimp only at e
    have a := bound_keeps (j := j) (P := fun t => Real n gs st₀ (meaning n gs st₀) t ∧ Plain n t)
      (fun t p q ⟨a, b⟩ hp pos _ => ⟨a.pivot hp (Int.ne_of_gt pos) (b p hp), b.pivot a hp (Int.ne_of_gt pos)⟩) fuel ⟨hr, hp⟩
    revert a e hM
    generalize t.bound j fuel = b
    obtain ⟨b, left⟩ := b
    cases b with
    | spent => intro e; cases e
    | unbounded u =>
      intro e hM ⟨a, b⟩
      dsimp only at e
      split at e
      · cases e
      · exact ih _ (fun j h => hj j (.tail _ h)) (fun u h => hM u (.tail _ h)) a b h e
    | bounded u r =>
      intro e hM ⟨⟨a, b⟩, hm, ho⟩
      dsimp only at e
      split at e
      · cases e
      · refine ih _ (fun j h => hj j (.tail _ h)) (fun u h => hM u (.tail _ h)) a b (h.table a hm ?_ (hM u (.head _)) limit _) e
        have hj := hj j (.head _)
        rw [ho]
        unfold meaning
        rw [say_unknown hj]; exact unit_light n j

theorem objective_owner (n : Nat) (t : Tab) (dir : M41Pair.Direction) : (M41Pair.objective n t dir).owner = .unknown n := by
  have key : ∀ (F : Eqn → Int × Nat → Eqn), (∀ z cj, (F z cj).owner = z.owner) → ∀ (dir : M41Pair.Direction) (z : Eqn), (dir.foldl F z).owner = z.owner := by
    intro F h dir
    induction dir with
    | nil => intro _; rfl
    | cons cj dir ih => intro z; exact (ih _).trans (h z cj)
  exact key _ (fun z cj => by dsimp only; split <;> rfl) dir _

/-- Step M41's sums, one after another. -/
theorem sums_grow {M : Nat} (limit : Nat) : ∀ (dirs : List M41Pair.Direction) (fuel : Nat) {t : Tab} {st st' : State} {k : Nat},
    (∀ dir ∈ dirs, Thin n dir) → (∀ u ∈ readSums n dirs fuel t, ∀ z ∈ Tab.all u, z.natAbs ≤ M) → Real n gs st₀ (meaning n gs st₀) t → Plain n t → Grown n gs M st₀ st → M41Pair.sums n gs limit dirs fuel t st = (.inr st', k) → Grown n gs M st₀ st' := by
  intro dirs
  induction dirs with
  | nil => intro fuel t st st' k _ _ _ _ h e; cases e; exact h
  | cons dir dirs ih =>
    intro fuel t st st' k hd hM hr hp h e
    have thin := hd dir (.head _)
    obtain ⟨w, w0, hw, hr'⟩ := hr.objective hp dir fun cj h => (thin.small cj h).1
    have light : Light w := ⟨w0, fun i => by
      obtain ⟨ds, a, b⟩ := hw i
      rw [b]
      exact (sum_light (fun cj h => (thin.small cj (a.subset h)).2) ((a.map _).nodup thin.apart) i).1⟩
    have back : ∀ s, Knows n gs st₀ (aim n (meaning n gs st₀) w) s → Knows n gs st₀ (meaning n gs st₀) s := fun s ⟨r, a, _⟩ => meaning_eq a
    unfold M41Pair.sums at e
    unfold readSums at hM
    dsimp only at e
    have a := bound_keeps (j := n) (P := fun t => Real n gs st₀ (aim n (meaning n gs st₀) w) t ∧ ∃ r ∈ t.eqns, r.owner = .unknown n) (fun t p q ⟨a, r, hr, ho⟩ hp pos neg => by
      have ne : p.owner ≠ .unknown n := fun e => by
        cases f : t.eqns.find? (·.owner == .unknown n) with
        | none => exact absurd (beq_iff_eq.mpr ho) (List.find?_eq_none.mp f r hr)
        | some r' =>
          have := neg r' f
          have hr' := List.mem_of_find?_eq_some f
          have ho' : r'.owner = .unknown n := beq_iff_eq.mp (List.find?_some (p := fun x : Eqn => x.owner == .unknown n) f)
          have same := congrArg (fun z : List Int => z.getD (q + 1) 0) (a.lone p hp r' hr' e ho')
          have same : p.entries.getD q 0 = r'.entries.getD q 0 := same
          omega
      refine ⟨a.pivot hp (Int.ne_of_gt pos) ne, ?_⟩
      refine ⟨_, List.mem_map.mpr ⟨r, hr, rfl⟩, ?_⟩
      rw [ite_eq_right fun e => ne (e.symm.trans ho)]; exact ho) fuel ⟨hr', _, List.mem_append_right _ (.head _), objective_owner n t dir⟩
    revert a e hM
    generalize Tab.bound n fuel _ = b
    obtain ⟨b, left⟩ := b
    cases b with
    | spent => intro e; cases e
    | unbounded u =>
      intro e hM ⟨a, _⟩
      dsimp only at e
      obtain ⟨a', b'⟩ := a.drop back
      split at e
      · cases e
      · exact ih _ (fun j h => hd j (.tail _ h)) (fun u h => hM u (.tail _ h)) a' b' h e
    | bounded u r =>
      intro e hM ⟨⟨a, _⟩, hm, ho⟩
      dsimp only at e
      obtain ⟨a', b'⟩ := a.drop back
      split at e
      · cases e
      · refine ih _ (fun j h => hd j (.tail _ h)) (fun u h => hM u (.tail _ h)) a' b' (h.table a hm ?_ (hM u (.head _)) limit _) e
        rw [ho, show aim n (meaning n gs st₀) w (.unknown n) = w from ite_eq_left rfl]; exact light

theorem cuts_shape (facts : List (Src × Row)) : ∀ c ∈ cuts facts, ∃ f ∈ facts, 1 < c.2 ∧ c.1 = (1, f.1) :: remainders c.2 f.2.1 0 := by
  intro c hc
  obtain ⟨f, hf, hc⟩ := List.mem_flatMap.mp hc
  obtain ⟨i, _, rfl⟩ := List.mem_map.mp hc
  exact ⟨f, hf, Nat.succ_lt_succ (Nat.succ_pos i), rfl⟩

/-- **The cuts at the end of a round** add nothing larger. -/
theorem Grown.cuts {M : Nat} (h : Grown n gs M st₀ st) (hM : ∀ f ∈ st₀.facts, Below M f.2) (limit : Nat) :
    Told n gs ((cuts st₀.facts).foldl (fun st (parts, d) => st.add n gs limit parts fun _ => d) st) ∧
      ∀ f ∈ ((cuts st₀.facts).foldl (fun st (parts, d) => st.add n gs limit parts fun _ => d) st).facts, Below M f.2 := by
  obtain ⟨h1, h2⟩ := cuts_facts (st₀ := st₀) limit (M30Bound.cuts st₀.facts) h.told fun c hc => by
    obtain ⟨f, a, b⟩ := cuts_shape _ c hc; exact ⟨f, a, h.keeps f a, b⟩
  refine ⟨h1, fun f hf => ?_⟩
  rcases h2 f hf with hf | ⟨g, hg, hf⟩
  · exact (h.facts f hf).elim (hM f) id
  · exact fun i => Nat.le_trans (hf i) (hM g hg i)

theorem start_below {M : Nat} {facts : List (Src × Row)} (h1 : 1 ≤ M) : (∀ z ∈ Tab.all (start n facts), z.natAbs ≤ M) ↔ ∀ f ∈ facts, Below M f.2 := by
  constructor
  · intro h f hf i
    have h2 : ∀ z ∈ numbers ⟨f.1, f.2.1, -f.2.2⟩, z.natAbs ≤ M := fun z hz => h z (.tail _ (List.mem_flatMap.mpr ⟨_, List.mem_map_of_mem hf, hz⟩))
    cases i with
    | zero => have := h2 _ (.head _); rw [Int.natAbs_neg] at this; exact this
    | succ i =>
      show (f.2.1.getD i 0).natAbs ≤ M
      rw [List.getD_eq_getElem?_getD]
      cases e : f.2.1[i]? with
      | none => exact Nat.zero_le _
      | some c => exact h2 c (.tail _ (List.mem_of_getElem? e))
  · intro h z hz
    cases hz with
    | head => exact h1
    | tail _ hz =>
      obtain ⟨r, hr, hz⟩ := List.mem_flatMap.mp hz
      obtain ⟨f, hf, rfl⟩ := List.mem_map.mp hr
      cases hz with
      | head => show (-f.2.2).natAbs ≤ M; rw [Int.natAbs_neg]; exact h f hf 0
      | tail _ hz =>
        obtain ⟨i, hi⟩ := List.getElem?_of_mem hz
        have := h f hf (i + 1)
        rw [show vec f.2 (i + 1) = f.2.1.getD i 0 from rfl, List.getD_eq_getElem?_getD, hi] at this
        exact this

/-- **The tables of one round that facts come from**: its first one, and those that bounds are read off. `t` is the table of the corner, `k` the steps that are left there, and `k'` those
that are left before the sums. For step M30 there are no sums. -/
def made (n : Nat) (dirs : List M41Pair.Direction) (facts : List (Src × Row)) (t : Tab) (k k' : Nat) : List Tab :=
  start n facts :: (read (List.range n) k t ++ readSums n dirs k' t)

/-- **The next round's first table.** `h₁` to `h₃` are what steps M30 and M41 do in one round: to a corner, the unknowns' bounds, and the sums `dirs`, of which step M30
has none. If no table that facts come from has a number above `M`, then neither has the first table of the next round, whose facts are named rows again. -/
theorem next_facts {M : Nat} (h : Told n gs st) (limit : Nat) {dirs : List M41Pair.Direction}
    (hd : ∀ dir ∈ dirs, Thin n dir) {fuel k k' k'' : Nat} {t : Tab} {st₁ st₂ : State} (hM : ∀ u ∈ made n dirs st.facts t k k', ∀ z ∈ Tab.all u, z.natAbs ≤ M)
    (h₁ : (start n st.facts).settle fuel = (.reached t, k))
    (h₂ : bounds n gs limit (List.range n) k t st = (.inr st₁, k')) (h₃ : M41Pair.sums n gs limit dirs k' t st₁ = (.inr st₂, k'')) :
    let st₃ := (cuts st.facts).foldl (fun st (parts, d) => st.add n gs limit parts fun _ => d) st₂
    Told n gs st₃ ∧ ∀ z ∈ Tab.all (start n st₃.facts), z.natAbs ≤ M := by
  have h1 : 1 ≤ M := hM _ (.head _) 1 (.head _)
  obtain ⟨a, b⟩ := settle_keeps (P := fun t => Real n gs st (meaning n gs st) t ∧ Plain n t)
    (fun t p q ⟨a, b⟩ hp ha => ⟨a.pivot hp ha (b p hp), b.pivot a hp ha⟩) fuel ⟨.start h, start_plain h⟩ h₁
  have g1 := bounds_grow limit (List.range n) k (fun j hj => List.mem_range.mp hj) (fun u hu => hM u (.tail _ (List.mem_append_left _ hu))) a b (.refl h) h₂
  have g2 := sums_grow limit dirs k' hd (fun u hu => hM u (.tail _ (List.mem_append_right _ hu))) a b g1 h₃
  obtain ⟨g3, g4⟩ := g2.cuts ((start_below h1).mp (hM _ (.head _))) limit
  exact ⟨g3, (start_below h1).mpr g4⟩

/-- The largest number of a table. -/
def peak (t : Tab) : Nat := (Tab.all t).foldl (fun m z => max m z.natAbs) 0

theorem peak_le {t : Tab} {M : Nat} : peak t ≤ M ↔ ∀ z ∈ Tab.all t, z.natAbs ≤ M := foldl_max_le.trans ⟨fun h => h.2, fun h => ⟨Nat.zero_le _, h⟩⟩

/-- **No new maximum at a restart**: some table of the round before, from which facts came, has a number at least as large as any of the new first table. Nothing is assumed of
the sizes. -/
theorem next_peak (h : Told n gs st) (limit : Nat) {dirs : List M41Pair.Direction}
    (hd : ∀ dir ∈ dirs, Thin n dir) {fuel k k' k'' : Nat} {t : Tab} {st₁ st₂ : State} (h₁ : (start n st.facts).settle fuel = (.reached t, k))
    (h₂ : bounds n gs limit (List.range n) k t st = (.inr st₁, k')) (h₃ : M41Pair.sums n gs limit dirs k' t st₁ = (.inr st₂, k'')) :
    ∃ u ∈ made n dirs st.facts t k k', peak (start n ((cuts st.facts).foldl (fun st (parts, d) => st.add n gs limit parts fun _ => d) st₂).facts) ≤ peak u := by
  have all := foldr_max_le (f := peak) (rs := made n dirs st.facts t k k') |>.mp (Nat.le_refl _)
  have pos : 1 ≤ peak (start n st.facts) := peak_le.mp (Nat.le_refl _) 1 (.head _)
  obtain ⟨u, hu, e⟩ := foldr_max_mem (f := peak) (rs := made n dirs st.facts t k k') (Nat.ne_of_gt (Nat.lt_of_lt_of_le pos (all _ (.head _))))
  exact ⟨u, hu, e ▸ peak_le.mpr (next_facts h limit hd (fun v hv => peak_le.mp (all v hv)) h₁ h₂ h₃).2⟩

theorem initial_told (h : ∀ g ∈ gs, g.cs.length = n) : Told n gs (M76Loop.initial gs) := by
  refine ⟨M87Run.initial_even h, fun f hf => ?_⟩
  obtain ⟨⟨c, i⟩, hc, rfl⟩ := List.mem_map.mp hf
  have hi := List.mem_zipIdx_iff_getElem?.mp hc
  unfold say
  dsimp only [M23Round.find] at hi ⊢
  rw [hi]
  dsimp only
  rw [ite_eq_left (h c (List.mem_of_getElem? hi))]

/-! ## Step M76's finder -/

section Meter

open Cleap.Bridge.M76Loop (Meter)

variable {σ : Type}

theorem size_iff {t : Tab} {d : Nat} : Tab.size t ≤ d ↔ ∀ z ∈ Tab.all t, z.natAbs ≤ 2 ^ d - 1 := by
  have := Nat.two_pow_pos d
  refine longest_le.trans ⟨fun h z hz => ?_, fun h z hz => ?_⟩
  · have := len_le.mp (h z hz); omega
  · have := h z hz; exact len_le.mpr (by omega)

theorem gauge_pivot {g : Gauge σ} {t u : Tab} {p : Eqn} {q : Nat} {s s' : σ} (h : g.pivot t p q s = .ok (u, s')) :
    u = t.pivot p q ∧ p.entries.getD q 0 ≠ 0 ∧ (Op.pivot t p q).need ≤ g.digits := by
  unfold Gauge.pivot at h
  split at h
  · cases h
  · next ha =>
    unfold Gauge.allow at h
    split at h
    · cases h
    · next e =>
      split at e
      · next hk => cases h; exact ⟨rfl, ha, hk⟩
      · cases e

/-- What a pivot within the limit keeps. -/
def KeptIn (d : Nat) (P : Tab → Prop) : Prop := ∀ t p q, P t → p ∈ t.eqns → p.entries.getD q 0 ≠ 0 → (Op.pivot t p q).need ≤ d → P (t.pivot p q)

theorem gauge_settle {g : Gauge σ} {P : Tab → Prop} (step : KeptIn g.digits P) : ∀ (fuel : Nat) {t u : Tab} {k : Nat} {s s' : σ}, P t → g.settle fuel t s = .ok ((.reached u, k), s') → P u := by
  intro fuel
  induction fuel with
  | zero =>
    intro t u k s s' h e
    unfold Gauge.settle at e
    dsimp only at e
    revert e
    generalize t.eqns.foldl _ _ = bad
    cases bad with
    | none => intro e; cases e; exact h
    | some r => dsimp only; cases t.enters r (· < 0) with
      | none => intro e; cases e
      | some q => intro e; cases e
  | succ fuel ih =>
    intro t u k s s' h e
    unfold Gauge.settle at e
    dsimp only at e
    revert e
    generalize e1 : t.eqns.foldl _ _ = bad
    cases bad with
    | none => intro e; cases e; exact h
    | some r =>
      have hr : r ∈ t.eqns := by
        refine picked (fun b r a h => ?_) e1
        split at h
        · exact .inl h
        · split at h
          · split at h
            · cases h; exact .inr rfl
            · exact .inl h
          · cases h; exact .inr rfl
      dsimp only
      cases t.enters r (· < 0) with
      | none => intro e; cases e
      | some q =>
        dsimp only
        cases e2 : g.pivot t r q s with
        | error e => intro e; cases e
        | ok x =>
          obtain ⟨u', s₁⟩ := x
          obtain ⟨rfl, ha, hk⟩ := gauge_pivot e2
          intro e; exact ih (step t r q h hr ha hk) e

theorem gauge_bound {g : Gauge σ} {j : Nat} {P : Tab → Prop} (step : KeptIn g.digits P) : ∀ (fuel : Nat) {t : Tab} {b : Best} {k : Nat} {s s' : σ},
    P t → g.bound j fuel t s = .ok ((b, k), s') → Ends j P b := by
  have found : ∀ {t : Tab} {r : Eqn}, t.eqns.find? (·.owner == .unknown j) = some r → r ∈ t.eqns ∧ r.owner = .unknown j := fun {t r} e =>
    ⟨List.mem_of_find?_eq_some e, beq_iff_eq.mp (List.find?_some (p := fun x : Eqn => x.owner == .unknown j) e)⟩
  intro fuel
  induction fuel with
  | zero =>
    intro t b k s s' h e
    unfold Gauge.bound at e
    dsimp only at e
    revert e
    generalize e0 : t.eqns.find? _ = owned
    cases owned <;> dsimp only
    case' none => generalize t.columns.findIdx? _ = enters
    case' some => generalize t.enters _ _ = enters
    all_goals
      cases enters with
      | none => intro e; cases e; first | exact ⟨h, found e0⟩ | exact h
      | some q =>
        dsimp only
        cases g.allow (.ratio t q) s with
        | error _ => intro e; cases e
        | ok s₁ =>
          dsimp only
          generalize t.eqns.foldl _ _ = leaves
          cases leaves with
          | none => intro e; cases e; exact h
          | some p => intro e; cases e; trivial
  | succ fuel ih =>
    intro t b k s s' h e
    unfold Gauge.bound at e
    dsimp only at e
    revert e
    generalize e0 : t.eqns.find? _ = owned
    cases owned <;> dsimp only
    case' none => generalize t.columns.findIdx? _ = enters
    case' some => generalize t.enters _ _ = enters
    all_goals
      cases enters with
      | none => intro e; cases e; first | exact ⟨h, found e0⟩ | exact h
      | some q =>
        dsimp only
        cases g.allow (.ratio t q) s with
        | error _ => intro e; cases e
        | ok s₁ =>
          dsimp only
          generalize e1 : t.eqns.foldl _ _ = leaves
          cases leaves with
          | none => intro e; cases e; exact h
          | some p =>
            have hp := (leaves_above (q := q) (fun b r a h => by
              split at h
              · exact .inl h
              · next k =>
                have k := Int.not_le.mp k
                split at h
                · cases h; exact .inr ⟨rfl, k⟩
                · split at h
                  · cases h; exact .inr ⟨rfl, k⟩
                  · exact .inl h) e1).1
            dsimp only
            cases e2 : g.pivot t p q s₁ with
            | error e => intro e; cases e
            | ok x =>
              obtain ⟨u', s₂⟩ := x
              obtain ⟨rfl, ha, hk⟩ := gauge_pivot e2
              intro e; exact ih (step t p q h hp ha hk) e

/-- A true table within the limit. -/
def Fine (n : Nat) (gs : List Con) (st₀ : State) (d : Nat) (t : Tab) : Prop := (Real n gs st₀ (meaning n gs st₀) t ∧ Plain n t) ∧ Tab.size t ≤ d

theorem fine_kept (d : Nat) : KeptIn d (Fine n gs st₀ d) := fun _ p _ ⟨⟨a, b⟩, c⟩ hp ha hk =>
  ⟨⟨a.pivot hp ha (b p hp), b.pivot a hp ha⟩, Nat.le_trans (pivot_size hp) (Nat.max_le.mpr ⟨c, hk⟩)⟩

theorem gauge_bounds {g : Gauge σ} (limit : Nat) : ∀ (js : List Nat) (fuel : Nat) {t : Tab} {st st' : State} {k : Nat} {s s' : σ}, (∀ j ∈ js, j < n) →
    Fine n gs st₀ g.digits t → Grown n gs (2 ^ g.digits - 1) st₀ st → g.bounds n gs limit js fuel t st s = .ok ((.inr st', k), s') → Grown n gs (2 ^ g.digits - 1) st₀ st' := by
  intro js
  induction js with
  | nil => intro fuel t st st' k s s' _ _ h e; cases e; exact h
  | cons j js ih =>
    intro fuel t st st' k s s' hj hf h e
    unfold Gauge.bounds at e
    dsimp only at e
    revert e
    cases e1 : g.bound j fuel t s with
    | error e => intro e; cases e
    | ok x =>
      obtain ⟨⟨b, left⟩, s₁⟩ := x
      have a := gauge_bound (fine_kept g.digits) fuel hf e1
      cases b with
      | spent => intro e; cases e
      | unbounded u =>
        intro e
        dsimp only at e
        split at e
        · cases e
        · exact ih _ (fun j h => hj j (.tail _ h)) a h e
      | bounded u r =>
        intro e
        dsimp only at e
        obtain ⟨⟨⟨a, b⟩, c⟩, hm, ho⟩ := a
        split at e
        · cases e
        · refine ih _ (fun j h => hj j (.tail _ h)) ⟨⟨a, b⟩, c⟩ (h.table a hm ?_ (size_iff.mp c) limit _) e
          have hj := hj j (.head _)
          rw [ho]
          unfold meaning
          rw [say_unknown hj]; exact unit_light n j

/-- From a round whose first table is within the limit, no later first table is refused. -/
theorem rounds_start {g : Meter σ} (limit : Nat) : ∀ (k fuel : Nat) {st : State} {s s' : σ} {z : Nat}, Told n gs st → Tab.size (start n st.facts) ≤ g.digits →
    g.rounds n gs limit k fuel st s ≠ .error (.start z, s') := by
  intro k
  induction k with
  | zero => intro fuel st s s' z _ _ e; cases e
  | succ k ih =>
    intro fuel st s s' z h hz e
    unfold Meter.rounds at e
    revert e
    unfold Meter.solve Meter.enter
    rw [ite_eq_left hz]
    dsimp only
    cases e1 : g.settle fuel (start n st.facts) (g.begin (start n st.facts) s) with
    | error x => obtain ⟨_, _⟩ := x; intro e; cases e
    | ok x =>
      obtain ⟨⟨c, left⟩, s₁⟩ := x
      cases c with
      | spent => intro e; cases e
      | clash => intro e; cases e
      | reached t =>
        have a := gauge_settle (fine_kept (n := n) (gs := gs) (st₀ := st) g.digits) fuel ⟨⟨.start h, start_plain h⟩, hz⟩ e1
        intro e
        dsimp only [M76Loop.lift] at e
        split at e
        · cases e
        · split at e
          · cases e
          · cases e
          · next e2 =>
            have b := gauge_bounds limit (List.range n) left (fun j hj => List.mem_range.mp hj) a (.refl h) e2
            have h1 : 1 ≤ 2 ^ g.digits - 1 := size_iff.mp hz 1 (.head _)
            obtain ⟨b1, b2⟩ := b.cuts ((start_below h1).mp (size_iff.mp hz)) limit
            split at e
            · cases e
            · exact ih _ b1 (size_iff.mpr ((start_below h1).mpr b2)) e

/-- **The check at a restart never refuses.** If step M76's finder stops at the first table of a round, then the guards' own table was over the limit. -/
theorem find_start {g : Meter σ} (h : ∀ c ∈ gs, c.cs.length = n) {lim : Limits} {s s' : σ} {z : Nat} (e : M76Loop.find g s lim n gs = .error (.start z, s')) :
    g.digits < Tab.size (start n (M76Loop.initial gs).facts) := by
  refine Nat.not_le.mp fun hz => ?_
  unfold M76Loop.find at e
  split at e
  · next e1 => cases e; exact rounds_start _ _ _ (initial_told h) hz e1
  · cases e

end Meter

end Cleap.Bridge.M97Rounds
