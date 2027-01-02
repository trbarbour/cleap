import Cleap.Bridge.REP210Count

/-!
# Cleap.Bridge.REP223Two: counting paths over two unknown numbers, with a world of draws for each pair (step REP223)

doc/TASK-LEAN-AFTER-1702.md, "REP223"; doc/DESIGN.md D3, D12, D23, D24, Q22; doc/reports/REPORT-REP223.md. Steps REP201 and REP210 count the
paths of one call with one unknown number at a fixed place. Here a client has any list of unknown numbers, and its calls can share them.

* **`Case`**: values for the unknown numbers, and **the draws that exist for these values**. So the world of the draws is conditional on the
  numbers. An assignment is a case together with a bit for each of its draws.
* `Fine c`: the draws are all different, and no number stands at the place of a draw.
* **`Reads c t`**: under each assignment for `c` the term `t` asks only for the numbers and the draws of `c`, and says what `c` means or is cut.
  **`answers_between`**, **`failed_between`**, **`total_exact`**: the counts, for every such term. `uncut`: what is never cut has no cut path.
* **`Client`**: its calls of generated recursive definitions, each with its number and its bits, and a body over their answers.
  `Client.case v` is its case for the values `v`. **`reads`**: with any fuels, one for each call, the program is such a term.
  **`Apart c`**: the premise on labels, which can be computed. **`Apart.fine`**: then every case is fine.
* **`one_tag`**: a path that found all numbers has one tag at most. A path that left a number open has one for each value of it.

**No command, rule or table reads this module.**
-/

namespace Cleap.REP223

open KicsLean Cleap.REP59 Cleap.REP107 Cleap.REP157 Cleap.REP190
open Cleap.REP201 (says fails cuts opens kinds mem_says mem_fails mem_opens plain_next kept_along)
open Cleap.REP210 (spread Enough spread_along spread_says)
open Cleap.REP24 (round everywhere round_nodes round_honest)
open Cleap.REP31 (Settled)
open Cleap.REP37 (val val_coherent)
open Cleap.REP41 (Val all)
open Cleap.REP51 (record assign bitTy)

/-! ## A case: the numbers, and the draws that exist for them -/

/-- **Values for the unknown numbers and the draws for these values**, each a bit. `mean` is what the client means, by its draws. -/
structure Case where
  nums : List Supply
  value : Supply → Nat
  draws : List Supply
  mean : (ID → Option Bool) → Option Bool

namespace Case

variable (c : Case)

/-- **The world of this case.** Another pair of numbers has another one. -/
def world : REP51.World := REP51.nest (c.draws.map (·, [0, 0]))

/-- An assignment together with the numbers. -/
def put (ρ : REP37.Assign) : REP37.Assign := fun p => if p ∈ c.nums then number (c.value p) else ρ p
def with' (x : Point c.world) : Valuation := val (c.put (assign x))

/-- **What the client means for an assignment**: only the draws are read. -/
def at' (x : Point c.world) : Option Bool := c.mean (drawn (val (assign x)))

/-- **The counts of the meaning**, over all assignments, one by one. -/
def ways (v : Bool) : Nat := (all (record c.world)).countP fun x => decide (c.at' x = some v)
def dead : Nat := (all (record c.world)).countP fun x => decide (c.at' x = none)

/-- **The draws are all different, and no number stands at the place of one.** -/
structure Fine : Prop where
  nodup : c.draws.Nodup
  free : ∀ p ∈ c.nums, p ∉ c.draws

/-- What a path for this case may decide: the numbers, down to `zero`, and the draws. -/
def May (i : ID) : Prop := (∃ p ∈ c.nums, ∃ j, j ≤ c.value p ∧ i = part (.prog p) j) ∨ ∃ p ∈ c.draws, i = .prog p

/-! ### The tag of a path -/

def numberPart (e : ID × Decision) : Bool := c.nums.any fun p => (List.range (c.value p + 1)).any fun j =>
  decide (e.1 = part (.prog p) j) && match e.2 with
    | .ctor k a => (number (c.value p - j)).ctorIs k a
    | .alias _ => false
def drawPart (e : ID × Decision) : Bool :=
  c.draws.any fun p => decide (e.1 = .prog p) && (decide (e.2 = .ctor 0 0) || decide (e.2 = .ctor 1 0))

/-- **The path belongs to the case**: it has decided only what the numbers have, and draws that exist. -/
def fits (D : DecisionMap) : Bool := D.all fun e => c.numberPart e || c.drawPart e

/-- **The tag of a path**: the numbers, and the bit of each draw. `none` is a draw that the path didn't use. -/
def seen (D : DecisionMap) : List Nat × List (Option Bool) := (c.nums.map c.value, c.draws.map (bitOf D))

/-- **How many assignments of the case are on the path.** -/
def weight (D : DecisionMap) : Nat := if c.fits D then 2 ^ (c.seen D).2.countP (·.isNone) else 0
def mass (Ds : List DecisionMap) : Nat := (Ds.map c.weight).sum

variable {c}

theorem with_number (x : Point c.world) {p : Supply} (hp : p ∈ c.nums) : c.with' x (.prog p) = number (c.value p) := ite_eq_left hp

theorem part_number (x : Point c.world) {p : Supply} (hp : p ∈ c.nums) : ∀ {j : Nat}, j ≤ c.value p →
    c.with' x (part (.prog p) j) = number (c.value p - j)
  | 0, _ => with_number x hp
  | j + 1, hj => by
    show (nth (val (c.put (assign x)) (part (.prog p) j)).args 0).getD _ = _
    have ih := part_number x hp (Nat.le_of_succ_le hj)
    unfold with' at ih
    rw [ih, show c.value p - j = (c.value p - (j + 1)) + 1 by omega]; rfl

theorem world_keys : c.world.map Prod.fst = c.draws := by
  unfold world; rw [REP51.nest_keys, List.map_map]; exact List.map_id _

theorem world_bits : ∀ e ∈ c.world, e.2 = bitTy := by
  intro e he
  unfold world REP51.nest at he
  rw [List.map_map] at he
  obtain ⟨_, _, rfl⟩ := List.mem_map.mp he
  rfl

section Assignment

variable (h : c.Fine) (x : Point c.world)
include h

theorem with_same {p : Supply} (hp : p ∈ c.draws) : c.with' x (.prog p) = val (assign x) (.prog p) := ite_eq_right fun e => h.free p e hp

theorem with_bit {p : Supply} (hp : p ∈ c.draws) : c.with' x (.prog p) = .app (bitAt x p).toNat [] :=
  (with_same h x hp).trans (assign_bit world_bits x p)

theorem with_choose {p : Supply} (hp : p ∈ c.draws) : ∃ k, choose (c.with' x) (.prog p) [0, 0] = some k :=
  ⟨(bitAt x p).toNat, choose_eq_some_iff.mpr (by rw [with_bit h x hp]; cases bitAt x p <;> exact ⟨rfl, rfl⟩)⟩

end Assignment

/-! ### Terms that read as the case -/

/-- **All that the counts need of a term.** -/
structure Reads (c : Case) (t : Bit) : Prop where
  settled : Settled t
  along : ∀ x : Point c.world, Along (c.with' x) c.May t
  says : ∀ x : Point c.world, KicsLean.Bool.L.sem (c.with' x) t = .ofOption (c.at' x) ∨ KicsLean.Bool.L.sem (c.with' x) t = .cut

variable {t : Bit} {budget : Nat}

theorem holds_of_fits (x : Point c.world) {e : ID × Decision} (h : c.numberPart e = true) : e.2.holds (c.with' x) e.1 = true := by
  obtain ⟨p, hp, h⟩ := List.any_eq_true.mp h
  obtain ⟨j, hj, h⟩ := List.any_eq_true.mp h
  obtain ⟨h₁, h₂⟩ := Bool.and_eq_true_iff.mp h
  obtain ⟨i, dec⟩ := e
  obtain rfl : i = _ := of_decide_eq_true h₁
  cases dec with
  | alias => cases h₂
  | ctor k b =>
    show ((c.with' x) (part (.prog p) j)).ctorIs k b = true
    rw [part_number x hp (Nat.le_of_lt_succ (List.mem_range.mp hj))]; exact h₂

/-- What an assignment satisfies on a path belongs to its case. -/
theorem fits_of_holds (h : c.Fine) (x : Point c.world) {e : ID × Decision} (hm : c.May e.1) {k b : Nat} (he : e.2 = .ctor k b)
    (hh : e.2.holds (c.with' x) e.1 = true) : (c.numberPart e || c.drawPart e) = true := by
  obtain ⟨i, dec⟩ := e
  obtain rfl : dec = _ := he
  rcases hm with ⟨p, hp, j, hj, rfl⟩ | ⟨p, hp, rfl⟩
  · refine Bool.or_eq_true_iff.mpr (.inl (List.any_eq_true.mpr ⟨p, hp, List.any_eq_true.mpr ⟨j,
      List.mem_range.mpr (Nat.lt_succ_of_le hj), Bool.and_eq_true_iff.mpr ⟨decide_eq_true rfl, ?_⟩⟩⟩))
    change ((c.with' x) (part (.prog p) j)).ctorIs k b = true at hh
    rw [part_number x hp hj] at hh; exact hh
  · refine Bool.or_eq_true_iff.mpr (.inr (List.any_eq_true.mpr ⟨p, hp, Bool.and_eq_true_iff.mpr ⟨decide_eq_true rfl, ?_⟩⟩))
    obtain ⟨as, e, hl⟩ := Decision.holds_ctor_iff.mp hh
    rw [with_bit h x hp] at e
    cases hb : bitAt x p <;> rw [hb] at e <;> cases e <;> cases hl <;> rfl

/-- **An assignment is on a path exactly if the path fits the case and shows its bits.** -/
theorem sat_iff (h : c.Fine) (ht : Reads c t) (x : Point c.world) {l : Nat} {D : DecisionMap} (hD : D ∈ levels t l) :
    satB (c.with' x) D = (c.fits D && agrees (bitOf D) c.draws (bitAt x)) := by
  have hn := levels_nodup _ _ D hD
  refine Bool.eq_iff_iff.mpr ((satB_iff _ _).trans (Iff.trans ?_ Bool.and_eq_true_iff.symm))
  constructor
  · intro hs
    have hA := path_asks (ht.along x) l D hD hs
    refine ⟨List.all_eq_true.mpr fun e he => ?_, List.all_eq_true.mpr fun p hp => ?_⟩
    · obtain ⟨hm, k, b, hk⟩ := hA.only e he
      exact fits_of_holds h x hm hk (hs e he)
    · unfold bitOf
      cases hl : D.lookup (.prog p) with
      | none => rfl
      | some dec =>
        cases dec with
        | alias => rfl
        | ctor k b =>
          obtain ⟨as, e, _⟩ := Decision.holds_ctor_iff.mp (hs _ (DecisionMap.lookup_mem hl))
          rw [with_bit h x hp] at e
          show (bitAt x p == (k == 1)) = true
          cases hb : bitAt x p <;> rw [hb] at e <;> cases e <;> rfl
  · intro ⟨hf, hb⟩ e he
    rcases Bool.or_eq_true_iff.mp (List.all_eq_true.mp hf e he) with h' | h'
    · exact holds_of_fits x h'
    · obtain ⟨p, hp, h'⟩ := List.any_eq_true.mp h'
      obtain ⟨h₁, h₂⟩ := Bool.and_eq_true_iff.mp h'
      obtain ⟨i, dec⟩ := e
      obtain rfl : i = _ := of_decide_eq_true h₁
      have hl := DecisionMap.lookup_of_mem hn he
      have hb := List.all_eq_true.mp hb p hp
      unfold bitOf at hb
      rw [hl] at hb
      have hw := with_bit h x hp
      rcases Bool.or_eq_true_iff.mp h₂ with h₂ | h₂
      all_goals
        obtain rfl : dec = _ := of_decide_eq_true h₂
        refine Decision.holds_ctor_iff.mpr ⟨[], ?_, rfl⟩
        rw [hw]
      · exact congrArg (fun b : Bool => GTerm.app b.toNat []) (beq_iff_eq.mp hb)
      · exact congrArg (fun b : Bool => GTerm.app b.toNat []) (beq_iff_eq.mp hb)

/-- **`2 ^ k` assignments are on a path that fits and left `k` draws of the case open**, and none on another. -/
theorem weight_count (h : c.Fine) (ht : Reads c t) {l : Nat} {D : DecisionMap} (hD : D ∈ levels t l) :
    (all (record c.world)).countP (fun x => satB (c.with' x) D) = c.weight D := by
  have hc := agrees_count (bitOf D) c.world_bits (by rw [world_keys]; exact h.nodup)
  rw [world_keys] at hc
  refine (congrArg (List.countP · _) (funext fun x => sat_iff h ht x hD)).trans ((countP_and _ _ _).trans ?_)
  unfold weight seen
  rw [hc, List.countP_map]; rfl

theorem mass_count (h : c.Fine) (ht : Reads c t) {Ds : List DecisionMap} (hD : ∀ D ∈ Ds, D ∈ everywhere (round t budget)) :
    c.mass Ds = ((all (record c.world)).map fun x => Ds.countP (satB (c.with' x))).sum := by
  refine Eq.trans ?_ (countP_swap (fun x D => satB (c.with' x) D) _ Ds)
  refine congrArg List.sum (List.map_congr_left fun D hm => ?_)
  obtain ⟨l, hl⟩ := round_nodes _ budget D (hD D hm)
  exact (weight_count h ht hl).symm

/-- **The paths of a round share out the assignments of each case**, at every budget. -/
theorem all_paths (h : c.Fine) (ht : Reads c t) : c.mass (everywhere (round t budget)) = (all (record c.world)).length := by
  rw [mass_count h ht fun _ h => h, ← REP168.Ask.sum_ones]
  exact congrArg List.sum (List.map_congr_left fun x _ => on_one (ht.along x) budget)

section One

variable (ht : Reads c t) (x : Point c.world)
include ht

theorem path_stands {D : DecisionMap} (hD : D ∈ everywhere (round t budget)) (hs : satB (c.with' x) D = true) :
    Stands (c.with' x) c.May t (KicsLean.Bool.L.probe D t) := by
  have hs := (satB_iff _ _).mp hs
  obtain ⟨l, hl⟩ := round_nodes _ budget D hD
  exact along_probe (path_asks (ht.along x) l D hl hs).ctor hs (ht.along x)

/-- **On the path of an answer the client means that answer.** -/
theorem says_right {v : Bool} (hp : 0 < (says t budget v).countP (satB (c.with' x))) : c.at' x = some v := by
  obtain ⟨D, hD, hs⟩ := List.countP_pos_iff.mp hp
  have hst := path_stands ht x (mem_says D hD) hs
  obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hD
  obtain ⟨hb, hv⟩ := List.mem_filter.mp hb
  have hpr : KicsLean.Bool.L.probe b.map t = .value b.value := (round_honest _ budget).answers b hb
  rw [hpr] at hst
  cases hst with
  | value e =>
    have hw : KicsLean.Bool.L.sem (c.with' x) b.value = .value v := by
      have hv := beq_iff_eq.mp hv
      unfold REP31.bit at hv
      rcases REP31.probe_settled ht.settled hpr with e | e <;> rw [e] at hv ⊢ <;> cases hv <;> rfl
    rcases ht.says x with e' | e'
    · have := e'.symm.trans (e.trans hw)
      cases hx : c.at' x with
      | none => rw [hx] at this; cases this
      | some w => rw [hx] at this; cases this; rfl
    · exact nomatch e'.symm.trans (e.trans hw)

/-- **On a path that fails it means nothing.** A path that is cut is never one of these. -/
theorem fails_right (hp : 0 < (fails t budget).countP (satB (c.with' x))) : c.at' x = none := by
  obtain ⟨D, hD, hs⟩ := List.countP_pos_iff.mp hp
  have hst := path_stands ht x (mem_fails D hD) hs
  have hpr : KicsLean.Bool.L.probe D t = .fail := (round_honest _ budget).failed D hD
  rw [hpr] at hst
  cases hst with
  | fail e =>
    rcases ht.says x with e' | e'
    · have := e'.symm.trans e
      cases hx : c.at' x with
      | none => rfl
      | some w => rw [hx] at this; cases this
    · exact nomatch e'.symm.trans e

/-- The answers are right, and an assignment whose answer isn't found is on an open path. The same holds for the failures. -/
theorem one_bounds (v : Bool) :
    ((says t budget v).countP (satB (c.with' x)) ≤ (decide (c.at' x = some v)).toNat ∧
      (decide (c.at' x = some v)).toNat ≤ (says t budget v).countP (satB (c.with' x)) + (opens t budget).countP (satB (c.with' x))) ∧
    (fails t budget).countP (satB (c.with' x)) ≤ (decide (c.at' x = none)).toNat ∧
      (decide (c.at' x = none)).toNat ≤ (fails t budget).countP (satB (c.with' x)) + (opens t budget).countP (satB (c.with' x)) := by
  have h₁ := (kinds (satB (c.with' x))).symm.trans (on_one (ht.along x) budget)
  have ht' := says_right ht x (budget := budget) (v := true)
  have hf := says_right ht x (budget := budget) (v := false)
  have hn := fails_right ht x (budget := budget)
  generalize c.at' x = w at *
  match w with
  | none =>
    have t0 := Nat.eq_zero_of_not_pos fun h => nomatch ht' h
    have f0 := Nat.eq_zero_of_not_pos fun h => nomatch hf h
    rw [t0, f0] at h₁
    cases v
    · rw [f0]; exact ⟨⟨Nat.zero_le _, Nat.zero_le _⟩, by show _ ≤ 1; omega, by show 1 ≤ _; omega⟩
    · rw [t0]; exact ⟨⟨Nat.zero_le _, Nat.zero_le _⟩, by show _ ≤ 1; omega, by show 1 ≤ _; omega⟩
  | some true =>
    have n0 := Nat.eq_zero_of_not_pos fun h => nomatch hn h
    have f0 := Nat.eq_zero_of_not_pos fun h => nomatch hf h
    rw [n0, f0] at h₁
    rw [n0]
    refine ⟨?_, Nat.zero_le _, Nat.zero_le _⟩
    cases v
    · rw [f0]; exact ⟨Nat.zero_le _, Nat.zero_le _⟩
    · exact ⟨by show _ ≤ 1; omega, by show 1 ≤ _; omega⟩
  | some false =>
    have n0 := Nat.eq_zero_of_not_pos fun h => nomatch hn h
    have t0 := Nat.eq_zero_of_not_pos fun h => nomatch ht' h
    rw [n0, t0] at h₁
    rw [n0]
    refine ⟨?_, Nat.zero_le _, Nat.zero_le _⟩
    cases v
    · exact ⟨by show _ ≤ 1; omega, by show 1 ≤ _; omega⟩
    · rw [t0]; exact ⟨Nat.zero_le _, Nat.zero_le _⟩

end One

/-! ### The counts -/

/-- **The answers of a round for one case**, each with its weight, are never more than there are, and what is missing is on an open path. -/
theorem answers_between (h : c.Fine) (ht : Reads c t) (v : Bool) :
    c.mass (says t budget v) ≤ c.ways v ∧ c.ways v ≤ c.mass (says t budget v) + c.mass (opens t budget) := by
  unfold ways
  rw [mass_count h ht mem_says, mass_count h ht mem_opens, countP_sum, ← sum_add]
  exact ⟨sum_le fun x _ => (one_bounds ht x v).1.1, sum_le fun x _ => (one_bounds ht x v).1.2⟩

/-- **The same for the failures.** So a cut is never counted as one. -/
theorem failed_between (h : c.Fine) (ht : Reads c t) :
    c.mass (fails t budget) ≤ c.dead ∧ c.dead ≤ c.mass (fails t budget) + c.mass (opens t budget) := by
  unfold dead
  rw [mass_count h ht mem_fails, mass_count h ht mem_opens, countP_sum, ← sum_add]
  exact ⟨sum_le fun x _ => (one_bounds ht x true).2.1, sum_le fun x _ => (one_bounds ht x true).2.2⟩

/-- **If a term is never cut for this case, no path for it is.** -/
theorem uncut (h : c.Fine) (ht : Reads c t) (hc : ∀ x : Point c.world, KicsLean.Bool.L.sem (c.with' x) t ≠ .cut) :
    c.mass (cuts t budget) = 0 := by
  have hm : ∀ D ∈ cuts t budget, D ∈ everywhere (round t budget) := fun D hD => mem_opens D (List.mem_append_left _ hD)
  rw [mass_count h ht hm]
  suffices ∀ l : List (Point c.world), (l.map fun x => (cuts t budget).countP (satB (c.with' x))).sum = 0 from this _
  intro l
  induction l with
  | nil => rfl
  | cons x l ih =>
    rw [List.map_cons, List.sum_cons, ih, REP24.countP_zero fun D hD hs => ?_]
    have hst := path_stands ht x (hm D hD) hs
    have hpr : KicsLean.Bool.L.probe D t = .cut := (round_honest _ budget).cut D hD
    rw [hpr] at hst
    cases hst with
    | cut e => exact hc x e

/-! ### A list of cases -/

/-- **One search for a list of cases.** Each position has its own count, so a case that stands twice counts twice. -/
def massAll (cs : List Case) (Ds : List DecisionMap) : Nat := (cs.map (·.mass Ds)).sum
def total (cs : List Case) (v : Bool) : Nat := (cs.map (·.ways v)).sum
def deadAll (cs : List Case) : Nat := (cs.map (·.dead)).sum

/-- **The bounds for a list**, at every budget. -/
theorem total_between {cs : List Case} (h : ∀ c ∈ cs, c.Fine) (ht : ∀ c ∈ cs, Reads c t) (v : Bool) :
    (massAll cs (says t budget v) ≤ total cs v ∧ total cs v ≤ massAll cs (says t budget v) + massAll cs (opens t budget)) ∧
    massAll cs (fails t budget) ≤ deadAll cs ∧ deadAll cs ≤ massAll cs (fails t budget) + massAll cs (opens t budget) := by
  unfold massAll total deadAll
  rw [← sum_add, ← sum_add]
  exact ⟨⟨sum_le fun c hc => (answers_between (h c hc) (ht c hc) v).1, sum_le fun c hc => (answers_between (h c hc) (ht c hc) v).2⟩,
    sum_le fun c hc => (failed_between (h c hc) (ht c hc)).1, sum_le fun c hc => (failed_between (h c hc) (ht c hc)).2⟩

/-- **The counts are exact as soon as no open path belongs to the list.** -/
theorem total_exact {cs : List Case} (h : ∀ c ∈ cs, c.Fine) (ht : ∀ c ∈ cs, Reads c t) (ho : massAll cs (opens t budget) = 0) :
    (∀ v, massAll cs (says t budget v) = total cs v) ∧ massAll cs (fails t budget) = deadAll cs := by
  refine ⟨fun v => ?_, ?_⟩
  · have := (total_between (budget := budget) h ht v).1
    omega
  · have := (total_between (budget := budget) h ht true).2
    omega

/-- **All tags of a path**, one for each position of the list that it fits. -/
def tags (cs : List Case) (D : DecisionMap) : List (List Nat × List (Option Bool)) := (cs.filter (·.fits D)).map (·.seen D)

theorem part_prog {p q : Supply} : ∀ {j l : Nat}, part (.prog p) j = part (.prog q) l → p = q ∧ j = l
  | 0, 0, h => ⟨ID.prog.inj h, rfl⟩
  | 0, _ + 1, h | _ + 1, 0, h => nomatch h
  | _ + 1, _ + 1, h => (part_prog (ID.arg.inj h).2).imp_right (congrArg (· + 1))

/-- The path found the number at `p`: it reached `zero`, after `d` constructors. -/
def Found (D : DecisionMap) (p : Supply) (d : Nat) : Prop := (part (.prog p) d, .ctor 0 0) ∈ D

/-- **A path that found a number fits only cases with this value.** -/
theorem fits_value (h : c.Fine) {D : DecisionMap} {p : Supply} {d : Nat} (hp : p ∈ c.nums) (hD : Found D p d) (hf : c.fits D = true) :
    c.value p = d := by
  rcases Bool.or_eq_true_iff.mp (List.all_eq_true.mp hf _ hD) with h' | h'
  · obtain ⟨q, _, h'⟩ := List.any_eq_true.mp h'
    obtain ⟨j, hj, h'⟩ := List.any_eq_true.mp h'
    obtain ⟨h₁, h₂⟩ := Bool.and_eq_true_iff.mp h'
    obtain ⟨rfl, rfl⟩ := part_prog (of_decide_eq_true h₁)
    have hj := Nat.le_of_lt_succ (List.mem_range.mp hj)
    change (number (c.value p - d)).ctorIs 0 0 = true at h₂
    cases hk : c.value p - d with
    | zero => omega
    | succ k => rw [hk] at h₂; cases h₂
  · obtain ⟨q, hq, h'⟩ := List.any_eq_true.mp h'
    have h₁ : part (.prog p) d = .prog q := of_decide_eq_true (Bool.and_eq_true_iff.mp h').1
    cases d with
    | zero => cases h₁; exact absurd hq (h.free _ hp)
    | succ d => cases h₁

/-- **A path that found all numbers has one tag at most**, in a list whose cases differ in some number. So its assignments are counted once.
A path that left a number open can have more. Each of them counts assignments of its own. -/
theorem one_tag {cs : List Case} (h : ∀ c ∈ cs, c.Fine) {D : DecisionMap}
    (apart : cs.Pairwise fun a b => ∃ p d, p ∈ a.nums ∧ p ∈ b.nums ∧ a.value p ≠ b.value p ∧ Found D p d) : (tags cs D).length ≤ 1 := by
  unfold tags
  rw [List.length_map]
  have hp := apart.filter fun c => c.fits D
  have hf : ∀ c ∈ cs.filter fun c => c.fits D, c.Fine ∧ c.fits D = true := fun c hc =>
    ⟨h c (List.mem_filter.mp hc).1, (List.mem_filter.mp hc).2⟩
  generalize cs.filter (fun c => c.fits D) = l at hp hf
  match l with
  | [] => exact Nat.zero_le _
  | [_] => exact Nat.le_refl _
  | a :: b :: _ =>
    obtain ⟨p, d, ha, hb, hne, hd⟩ := (List.pairwise_cons.mp hp).1 b List.mem_cons_self
    have h₁ := hf a List.mem_cons_self
    have h₂ := hf b (List.mem_cons_of_mem _ List.mem_cons_self)
    exact absurd ((fits_value h₁.1 ha hd h₁.2).trans (fits_value h₂.1 hb hd h₂.2).symm) hne

end Case

/-! ## The meaning reads only the draws -/

section Mean

variable {rec : Bool} {m : Nat} {draw draw' : ID → Option Bool}

theorem text_mean {self self' : Calls m (Option Bool)} {below : Supply → List Supply}
    (hs : ∀ s e, (∀ p ∈ below s, draw (.prog p) = draw' (.prog p)) → self s e = self' s e) : ∀ {Γ : Nat} (a : REP190.Text rec m Γ)
      (s : Supply) (env : Fin Γ → Option Bool) (k : Nat), (∀ p ∈ a.plain.places below s k, draw (.prog p) = draw' (.prog p)) →
      a.mean draw self s env k = a.mean draw' self' s env k
  | _, .lit _, _, _, _, _ | _, .var _, _, _, _, _ => rfl
  | _, .free, _, _, _, h => h _ List.mem_cons_self
  | _, .test e t f, s, env, k, h => by
    have h : ∀ p ∈ e.plain.places below s k ++ (f.plain.places below s (e.plain.next k) ++
      t.plain.places below s (f.plain.next (e.plain.next k))), draw (.prog p) = draw' (.prog p) := h
    rw [plain_next e, plain_next f] at h
    show (e.mean draw self s env k).bind _ = (e.mean draw' self' s env k).bind _
    rw [text_mean hs e s env k fun p hp => h p (List.mem_append_left _ hp)]
    refine congrArg _ (funext fun v => ?_)
    rw [text_mean hs f s env _ fun p hp => h p (List.mem_append_right _ (List.mem_append_left _ hp)),
      text_mean hs t s env _ fun p hp => h p (List.mem_append_right _ (List.mem_append_right _ hp))]
  | _, .bind a b, s, env, k, h => by
    have h : ∀ p ∈ a.plain.places below s k ++ b.plain.places below s (a.plain.next k), draw (.prog p) = draw' (.prog p) := h
    rw [plain_next a] at h
    show b.mean draw self s (REP31.push (a.mean draw self s env k) env) _ = _
    rw [text_mean hs a s env k fun p hp => h p (List.mem_append_left _ hp),
      text_mean hs b s _ _ fun p hp => h p (List.mem_append_right _ hp)]; rfl
  | _, .post a b, s, env, k, h => by
    have h : ∀ p ∈ a.plain.places below s k ++ b.plain.places below s (a.plain.next k), draw (.prog p) = draw' (.prog p) := h
    rw [plain_next a] at h
    show (a.mean draw self s env k).bind _ = (a.mean draw' self' s env k).bind _
    rw [text_mean hs a s env k fun p hp => h p (List.mem_append_left _ hp),
      text_mean hs b s env _ fun p hp => h p (List.mem_append_right _ hp)]
  | _, .inside a, _, env, _, h => text_mean hs a _ env 0 h
  | _, .self _ _, _, _, _, h => hs _ _ h
  | _, .enter q, s, env, k, h | _, .leave q, s, env, k, h => text_mean hs q s env k h

theorem rec_mean (r : REP190.Rec m) : ∀ (d : Nat) (s : Supply) (e : Fin m → Option Bool),
    (∀ p ∈ r.plain.places d s, draw (.prog p) = draw' (.prog p)) → r.mean draw d s e = r.mean draw' d s e
  | 0, s, e, h => text_mean (fun _ _ _ => rfl) r.base s e 0 h
  | d + 1, s, e, h => text_mean (below := r.plain.places d) (rec_mean r d) r.step s e _ (by rw [← plain_next]; exact h)

end Mean

/-! ## A client with calls on its unknown numbers -/

/-- The unknown at a label of the client. -/
abbrev at₀ (l : Nat) : Supply := Supply.site l Supply.root

/-- **A call** of a recursive definition: on the unknown number at the label `num`, at the label `label`, with a known bit or a draw of the
client for each other argument. -/
structure Call where
  {m : Nat}
  text : REP190.Rec m
  num : Nat
  label : Nat
  args : Fin m → Bool ⊕ Nat

namespace Call

variable (q : Call)

def arg (i : Fin q.m) : Bit := match q.args i with
  | .inl b => bif b then .true else .false
  | .inr l => .hole (.prog (at₀ l))
def given (draw : ID → Option Bool) (i : Fin q.m) : Option Bool := match q.args i with
  | .inl b => some b
  | .inr l => draw (.prog (at₀ l))

/-- The call, with its fuels: `l` constructors of the number can be opened, and `F` has the fuels for the matches at each of them. -/
def run (F : Nat → Nat × Nat) (l : Nat) : Bit := spread q.text F l (.hole (.prog (at₀ q.num))) (at₀ q.label) q.arg
def mean (d : Nat) (draw : ID → Option Bool) : Option Bool := q.text.mean draw d (at₀ q.label) (q.given draw)
/-- **The draws that the call has for the number `d`.** -/
def places (d : Nat) : List Supply := q.text.plain.places d (at₀ q.label)

end Call

/-- **A client**: the labels of its unknown numbers and of its bits, its calls, and a body over their answers. The body can draw bits too, from
the label `start` on. -/
structure Client where
  nums : List Nat
  bits : List Nat
  {size : Nat}
  calls : Fin size → Call
  body : REP190.Text false 0 size
  start : Nat

/-- **Fuels for a client**, each on its own: for every call, for the body, and for the match on the answer. -/
structure Fuels (size : Nat) where
  matches' : Fin size → Nat → Nat × Nat
  opened : Fin size → Nat
  body : Nat × Nat
  last : Nat

/-- One fuel for all, as the generated program has it. -/
def Fuels.all (size n : Nat) : Fuels size := ⟨fun _ j => (j, j), fun _ => n, (n, n), n⟩

namespace Client

variable (c : Client)

/-- **The program**, with its fuels apart. -/
def run (G : Fuels c.size) : Bit := REP31.test .true .false G.last
  (c.body.run REP157.Rec.none G.body.1 G.body.2 Supply.root (fun i => (c.calls i).run (G.matches' i) (G.opened i)) c.start)

/-- The draws of the calls for the values `v` of the numbers. -/
def drawsOf (v : Nat → Nat) : List Supply := (List.finRange c.size).flatMap fun i => (c.calls i).places (v (c.calls i).num)
def ends : List Supply := c.body.plain.places (fun _ => []) Supply.root c.start

/-- **The client for the values `v`** of its numbers. Its draws depend on `v`. -/
def case (v : Nat → Nat) : Case where
  nums := c.nums.map at₀
  value p := v (p.headD 0)
  draws := c.bits.map at₀ ++ (c.drawsOf v ++ c.ends)
  mean draw := c.body.mean draw (fun _ _ => none) Supply.root (fun i => (c.calls i).mean (v (c.calls i).num) draw) c.start

/-- **The labels of a client are apart**, and the calls use its own numbers and bits. This is computed. -/
def apart : Bool :=
  decide (c.bits ++ (List.finRange c.size).map fun i => (c.calls i).label).Nodup &&
  (c.bits ++ (List.finRange c.size).map fun i => (c.calls i).label).all (fun l => !c.nums.contains l && decide (l < c.start)) &&
  c.nums.all (fun l => decide (l < c.start)) &&
  (List.finRange c.size).all fun i => c.nums.contains (c.calls i).num &&
    (List.finRange (c.calls i).m).all fun j => match (c.calls i).args j with
      | .inl _ => true
      | .inr l => c.bits.contains l

/-- The same as a proposition. -/
structure Apart : Prop where
  nodup : (c.bits ++ (List.finRange c.size).map fun i => (c.calls i).label).Nodup
  label : ∀ l ∈ c.bits ++ (List.finRange c.size).map fun i => (c.calls i).label, l ∉ c.nums ∧ l < c.start
  num : ∀ l ∈ c.nums, l < c.start
  called : ∀ i, (c.calls i).num ∈ c.nums
  given : ∀ i j l, (c.calls i).args j = .inr l → l ∈ c.bits

variable {c}

theorem apart_sound (h : c.apart = true) : Apart c := by
  obtain ⟨h, h₄⟩ := Bool.and_eq_true_iff.mp h
  obtain ⟨h, h₃⟩ := Bool.and_eq_true_iff.mp h
  obtain ⟨h₁, h₂⟩ := Bool.and_eq_true_iff.mp h
  have h₄ := fun i => Bool.and_eq_true_iff.mp (List.all_eq_true.mp h₄ i (List.mem_finRange i))
  refine ⟨of_decide_eq_true h₁, fun l hl => ?_, fun l hl => of_decide_eq_true (List.all_eq_true.mp h₃ l hl),
    fun i => List.contains_iff_mem.mp (h₄ i).1, fun i j l e => ?_⟩
  · obtain ⟨h, h'⟩ := Bool.and_eq_true_iff.mp (List.all_eq_true.mp h₂ l hl)
    refine ⟨fun hm => ?_, of_decide_eq_true h'⟩
    rw [List.contains_iff_mem.mpr hm] at h; cases h
  · have := List.all_eq_true.mp (h₄ i).2 j (List.mem_finRange j)
    rw [e] at this; exact List.contains_iff_mem.mp this

/-! ### Every draw is below its label -/

theorem below_one {l l' : Nat} {p : Supply} (h : REP168.Below (at₀ l) p) (h' : REP168.Below (at₀ l') p) : l = l' := by
  obtain ⟨q, e⟩ := h
  obtain ⟨q', e'⟩ := h'
  exact (List.cons.inj (List.append_inj_right' (e.symm.trans e') rfl)).1

theorem below_bit {l : Nat} {ls : List Nat} {p : Supply} (hp : p ∈ ls.map at₀) (h : REP168.Below (at₀ l) p) : l ∈ ls := by
  obtain ⟨l', hl, rfl⟩ := List.mem_map.mp hp
  exact below_one (l := l) h ⟨[], rfl⟩ ▸ hl

theorem below_call {v : Nat → Nat} {p : Supply} (hp : p ∈ c.drawsOf v) : ∃ i, REP168.Below (at₀ (c.calls i).label) p :=
  (List.mem_flatMap.mp hp).imp fun _ h => REP168.rec_below _ _ _ p h.2

theorem below_end {p : Supply} (hp : p ∈ c.ends) : ∃ l, c.start ≤ l ∧ REP168.Below (at₀ l) p := by
  obtain ⟨l, h, hl, _⟩ := REP168.places_among (fun _ _ h => (List.not_mem_nil h).elim) _ _ _ p hp
  exact ⟨l, hl, h⟩

theorem call_label (i : Fin c.size) : (c.calls i).label ∈ c.bits ++ (List.finRange c.size).map fun i => (c.calls i).label :=
  List.mem_append_right _ (List.mem_map_of_mem (f := fun i => (c.calls i).label) (List.mem_finRange i))

theorem calls_nodup (v : Nat → Nat) : ∀ l : List (Fin c.size), (l.map fun i => (c.calls i).label).Nodup →
    (l.flatMap fun i => (c.calls i).places (v (c.calls i).num)).Nodup
  | [], _ => .nil
  | i :: l, h => by
    obtain ⟨hi, h⟩ := List.nodup_cons.mp h
    rw [List.flatMap_cons]
    refine List.nodup_append.mpr ⟨REP168.rec_nodup _ _ _, calls_nodup v l h, fun p hp q hq e => hi ?_⟩
    obtain ⟨j, hj, hq⟩ := List.mem_flatMap.mp hq
    subst e
    exact List.mem_map.mpr ⟨j, hj, below_one (REP168.rec_below _ _ _ _ hq) (REP168.rec_below _ _ _ _ hp)⟩

/-- **If the labels are apart, every case is fine**, whatever the numbers are. -/
theorem Apart.fine (h : Apart c) (v : Nat → Nat) : (c.case v).Fine where
  nodup := by
    obtain ⟨h₁, h₂, h₃⟩ := List.nodup_append.mp h.nodup
    refine List.nodup_append.mpr ⟨List.pairwise_map.mpr (h₁.imp fun h e => h (List.cons.inj e).1), List.nodup_append.mpr
      ⟨calls_nodup v _ h₂, REP168.places_nodup (fun _ _ h => (List.not_mem_nil h).elim) (fun _ => .nil) _ _ _, ?_⟩, ?_⟩
    · intro p hp q hq e
      subst e
      obtain ⟨i, hi⟩ := below_call hp
      obtain ⟨l, hl, hq⟩ := below_end hq
      have := below_one hi hq
      have := (h.label _ (call_label i)).2
      omega
    · intro p hp q hq e
      subst e
      rcases List.mem_append.mp hq with hq | hq
      · obtain ⟨i, hi⟩ := below_call hq
        exact h₃ _ (below_bit hp hi) _ (List.mem_map_of_mem (f := fun i => (c.calls i).label) (List.mem_finRange i)) rfl
      · obtain ⟨l, hl, hq⟩ := below_end hq
        have := (h.label _ (List.mem_append_left _ (below_bit hp hq))).2
        omega
  free p hp hq := by
    obtain ⟨l, hl, rfl⟩ := List.mem_map.mp hp
    have self : REP168.Below (at₀ l) (at₀ l) := ⟨[], rfl⟩
    rcases List.mem_append.mp hq with hq | hq
    · exact (h.label l (List.mem_append_left _ (below_bit hq self))).1 hl
    · rcases List.mem_append.mp hq with hq | hq
      · obtain ⟨i, hi⟩ := below_call hq
        have := (h.label _ (call_label i)).1
        rw [below_one hi self] at this; exact this hl
      · obtain ⟨l', hl', hq⟩ := below_end hq
        have := below_one hq self
        have := h.num l hl
        omega

/-! ### What the program does -/

section Run

variable (h : Apart c) {v : Nat → Nat} (x : Point (c.case v).world)
include h

/-- **The numbers don't replace the bit of a draw**, so the client means the same with and without them. Here the premise is used. -/
theorem mean_with : (c.case v).mean (drawn ((c.case v).with' x)) = (c.case v).at' x := by
  have hd : ∀ p ∈ (c.case v).draws, drawn ((c.case v).with' x) (.prog p) = drawn (val (assign x)) (.prog p) := fun p hp => by
    unfold drawn; rw [Case.with_same (h.fine v) x hp]
  show c.body.mean _ _ _ _ _ = c.body.mean _ _ _ _ _
  rw [show (fun i => (c.calls i).mean (v (c.calls i).num) (drawn ((c.case v).with' x))) =
      fun i => (c.calls i).mean (v (c.calls i).num) (drawn (val (assign x))) from funext fun i => ?_]
  · exact text_mean (below := fun _ => []) (fun _ _ _ => rfl) c.body _ _ _ fun p hp =>
      hd p (List.mem_append_right _ (List.mem_append_right _ hp))
  · unfold Call.mean
    rw [show (c.calls i).given (drawn ((c.case v).with' x)) = (c.calls i).given (drawn (val (assign x))) from funext fun j => ?_]
    · exact rec_mean _ _ _ _ fun p hp => hd p (List.mem_append_right _ (List.mem_append_left _
        (List.mem_flatMap.mpr ⟨i, List.mem_finRange i, hp⟩)))
    · unfold Call.given
      split
      · rfl
      · next l e => exact hd _ (List.mem_append_left _ (List.mem_map_of_mem (h.given i j l e)))

theorem decoded (i : Fin c.size) : KicsLean.N.L.decode ((c.case v).with' x (.prog (at₀ (c.calls i).num))) = some (v (c.calls i).num) :=
  (congrArg _ (Case.with_number x (List.mem_map_of_mem (h.called i)))).trans (number_decode _)

/-- **Under an assignment the program asks for the numbers and the draws of its case**, with any fuels. -/
theorem along (G : Fuels c.size) : Along ((c.case v).with' x) (c.case v).May (c.run G) := by
  have ok : ∀ p ∈ (c.case v).draws, (c.case v).May (.prog p) ∧ ∃ k, choose ((c.case v).with' x) (.prog p) [0, 0] = some k := fun p hp =>
    ⟨.inr ⟨p, hp, rfl⟩, Case.with_choose (h.fine v) x hp⟩
  refine kept_along.one _ (kept_along.text (self' := fun _ => []) (fun _ _ _ _ => .fail) c.body _ _ _ _ _
    (fun p hp => ok p (List.mem_append_right _ (List.mem_append_right _ hp))) fun i => ?_) .true .false
  refine spread_along (val_coherent _) _ _ _ _ _ (decoded h x i) (fun j hj => .inl ⟨_, List.mem_map_of_mem (h.called i), j, hj, rfl⟩)
    (fun p hp => ok p (List.mem_append_right _ (List.mem_append_left _ (List.mem_flatMap.mpr ⟨i, List.mem_finRange i, hp⟩)))) fun j => ?_
  unfold Call.arg
  split
  · next b _ => cases b <;> constructor
  · next l e =>
    obtain ⟨h₁, _, h₂⟩ := ok _ (List.mem_append_left _ (List.mem_map_of_mem (h.given i j l e)))
    exact .hole h₁ h₂

variable (c) in
omit h in
/-- **What is enough** for the values `v`: for each call what its number takes, for the body what its matches cost, and one unit for the last. -/
def Enough (G : Fuels c.size) (v : Nat → Nat) : Prop :=
  (∀ i, REP210.Enough (c.calls i).text (G.matches' i) (G.opened i) (v (c.calls i).num)) ∧
    (c.body.costs.1 ≤ G.body.1 ∧ c.body.costs.2 ≤ G.body.2) ∧ 0 < G.last

/-- **It says what the client means, or is cut.** -/
theorem says_case (G : Fuels c.size) :
    Says (c.Enough G v) (KicsLean.Bool.L.sem ((c.case v).with' x) (c.run G)) ((c.case v).at' x) := by
  have h₁ := c.body.says (σ := (c.case v).with' x) (live := c.Enough G v) (self := REP157.Rec.none) (self' := fun _ _ => none)
    (fun _ _ _ _ => .inl rfl) G.body.1 G.body.2 (·.2.1.1) (·.2.1.2) Supply.root (fun i => (c.calls i).run (G.matches' i) (G.opened i))
    (fun i => (c.calls i).mean (v (c.calls i).num) (drawn ((c.case v).with' x))) c.start fun i =>
      spread_says (val_coherent _) _ _ _ (decoded h x i) (fun h => h.1 i) _ _ _ fun j => by
        unfold Call.arg Call.given
        split
        · next b _ => exact .inl (by cases b <;> rfl)
        · exact .inl rfl
  have h₂ := Says.test (t := .true) (f := .false) (n := G.last) (·.2.2) h₁
    (.inl rfl : Says _ _ (some true)) (.inl rfl : Says _ _ (some false))
  have same : ∀ v : Option Bool, (v.bind fun v => bif v then some true else some false) = v
    | none | some false | some true => rfl
  rw [same] at h₂
  rw [← mean_with h x]; exact h₂

omit x in
/-- **With any fuels the program reads as its case**, for every pair of numbers. So the bounds hold, whichever fuel is short. -/
theorem reads (G : Fuels c.size) : Case.Reads (c.case v) (c.run G) where
  settled := REP31.test_settled .true .false _ _
  along x := along h x G
  says x := (says_case h x G).imp_right (·.2)

omit x in
/-- **With enough fuel of each kind no path for these values is cut.** -/
theorem cut_none {G : Fuels c.size} (hG : c.Enough G v) (budget : Nat) : (c.case v).mass (cuts (c.run G) budget) = 0 :=
  Case.uncut (h.fine v) (reads h G) fun x e => by
    have := e.symm.trans ((says_case h x G).resolve_right fun h => h.1 hG)
    generalize (c.case v).at' x = w at this
    cases w <;> cases this

end Run

/-! ## Two numbers -/

/-- The values `d` and `e` for the numbers at the labels `i` and `j`. -/
def pair (i : Nat) (d e : Nat) : Nat → Nat := fun l => if l = i then d else e

/-- **The cases for a list of pairs**, for a client whose first number is at the label `i`. -/
def pairs (c : Client) (i : Nat) (l : List (Nat × Nat)) : List Case := l.map fun p => c.case (pair i p.1 p.2)

theorem pairs_fine (h : Apart c) {i : Nat} {l : List (Nat × Nat)} : ∀ b ∈ c.pairs i l, b.Fine := fun b hb => by
  obtain ⟨p, _, rfl⟩ := List.mem_map.mp hb; exact h.fine _

theorem pairs_reads (h : Apart c) (G : Fuels c.size) {i : Nat} {l : List (Nat × Nat)} : ∀ b ∈ c.pairs i l, Case.Reads b (c.run G) :=
  fun b hb => by obtain ⟨p, _, rfl⟩ := List.mem_map.mp hb; exact reads h G

/-- All pairs of two lists, with each repetition. -/
def grid (ds es : List Nat) : List (Nat × Nat) := ds.flatMap fun d => es.map fun e => (d, e)

end Client
end Cleap.REP223
