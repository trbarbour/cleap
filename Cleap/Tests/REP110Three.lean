import Cleap.Tests.REP100Cases
import Cleap.Tests.REP110Data

/-!
# Cleap.Tests.REP110Three: two absent tails with the same three fields (step REP110)

doc/TASK-LEAN-AFTER-1033.md; results in doc/reports/REPORT-REP110.md. A table with two tails too many, as in step REP100,
lacks both lists `p` and `q` of its surplus, and `p` has three fields.

* **`not_same_three`**: with six fields or more, `q` doesn't have the same three fields. `not_same_fields`: the same for any
  type of fields. **`seven`**: the same from the equations of step REP100, for its 1,959 tails.
* **`classes`**: the ordered pairs of orders of three fields, up to names, exchange and direction. There are four classes.
* **`exactly`**: such a table for `n` fields exists exactly if `n ≤ 5` and `q` is `p` read backwards.
* Controls. `equal`: the same list twice. `present`: both lists there. `lost`, `left_out`, `open_demand`, `third`, `second`:
  a certificate without one of its steps, a start without a certificate, a start with an open demand, a third and a second
  word for a demand are refused.
-/

namespace Cleap.Tests.REP110

open Cleap.Trace Cleap.Trace.Obs Cleap.Trace.Obs.FieldsEnv Cleap.Trace.Obs.FieldsEnv.Pairs Reuse

attribute [-instance] Fin.instLinearOrderPackage

/-! ## Six fields or more -/

/-- **No table in the form of the search.** -/
theorem no_normal (ws : List (List Nat)) : ¬ Normal ws := fun N => by
  obtain ⟨C, hC, P⟩ := contexts_sound N.table gone_ok N.table.absent mem_asked (Gs := [given])
    ⟨_, List.mem_cons_self, by decide, (List.forall_mem_cons.mpr ⟨N.table.empty, List.forall_mem_cons.mpr ⟨N.one,
      List.forall_mem_cons.mpr ⟨N.two, List.forall_mem_cons.mpr ⟨N.low, List.forall_mem_cons.mpr ⟨N.mid,
      List.forall_mem_cons.mpr ⟨N.high, nofun⟩⟩⟩⟩⟩⟩ : ∀ v ∈ given, v ∈ ws)⟩
  exact closed_sound (Z := S₆) good₆ (by decide) gone_ok all_closed C hC ws N.table P

/-- **With six numbers or more as fields, two absent tails don't have the same three fields.** They may be equal, and
nothing is assumed about the pairs. -/
theorem not_same_three {ws : List (List Nat)} {xs p q : List Nat} (hx : xs.Nodup) (hl : 6 ≤ xs.length)
    (S : Lacks ws [p, q] xs) (hp : p.Nodup) (hq : q.Nodup) (ho : ∀ x ∈ p, x ∈ xs) (h₃ : p.length = 3) :
    ¬ ∀ x, x ∈ p ↔ x ∈ q := fun same => by
  obtain ⟨ws', N⟩ := normal_of hx hl S hp hq ho h₃ same
  exact no_normal ws' N

section
variable {α : Type} [DecidableEq α] {ws : List (List α)} {xs p q : List α}

/-- **The same for any fields**, from the equations of step REP100. That no tail is there twice isn't assumed. -/
theorem not_same_fields (hx : xs.Nodup) (all : ∀ x, x ∈ xs) (hl : 6 ≤ xs.length) (S : Rest.Surplus ws xs [p, q])
    (he : [] ∈ ws) (hp : p.Nodup) (hq : q.Nodup) (ap : p ∉ ws) (aq : q ∉ ws) (h₃ : p.length = 3) :
    ¬ ∀ x, x ∈ p ↔ x ∈ q := fun same => by
  have hf : ∀ x y, Absent.pos x xs = Absent.pos y xs → x = y := fun x y => Absent.pos_inj (all x) (all y)
  have L := (Lacks.of_surplus_five S hx (Nat.le_of_succ_le hl) he ap aq).map hf
  refine not_same_three (nodup_map hx fun x _ y _ => hf x y) (by rw [List.length_map]; exact hl) L
    (nodup_map hp fun x _ y _ => hf x y) (nodup_map hq fun x _ y _ => hf x y) (fun y hy => ?_)
    ((List.length_map _).trans h₃) fun y => ?_
  · obtain ⟨x, _, rfl⟩ := List.mem_map.mp hy
    exact List.mem_map_of_mem (all x)
  · rw [List.mem_map, List.mem_map]
    exact ⟨fun ⟨x, h, e⟩ => ⟨x, (same x).mp h, e⟩, fun ⟨x, h, e⟩ => ⟨x, (same x).mpr h, e⟩⟩

end

/-- **Seven fields and 1,959 tails**: if both lists of step REP100 are absent and one has three fields, the other has
others. That such tails exist isn't known. -/
theorem seven {ws : List (List (Fin 7))} (h : Passes ws (wanted (digits 7)) (digits 7)) (hl : ws.length = 1959) :
    let vs := ws.map (Extra.clean (digits 7))
    ∃ p q : List (Fin 7), Rest.Surplus vs (digits 7) [p, q] ∧
      (p ∉ vs → q ∉ vs → p.length = 3 ∨ q.length = 3 → ¬ ∀ x, x ∈ p ↔ x ∈ q) := by
  intro vs
  obtain ⟨p, q, hp, hq, S, _⟩ := REP100Cases.seven h hl
  have hn : (digits 7).Nodup := List.nodup_finRange 7
  refine ⟨p, q, S, fun ap aq h₃ same => ?_⟩
  have h₃ : p.length = 3 := h₃.elim id fun h =>
    Nat.le_antisymm (h ▸ length_le_of_nodup hp fun x hx => (same x).mp hx) (h ▸ length_le_of_nodup hq fun x hx => (same x).mpr hx)
  refine not_same_fields hn List.mem_finRange (by decide) S ?_ hp hq ap aq h₃ same
  exact List.mem_map.mpr ⟨[], h.1, rfl⟩

/-! ## The classes -/

/-- All pairs that `p, q` is another writing of: other names, `p` and `q` exchanged, both read backwards. -/
def writings (p q : List Nat) : List (List Nat × List Nat) := threes.flatMap fun f =>
  let v := fun w : List Nat => w.map fun i => f.getD i 0
  [(v p, v q), (v q, v p), ((v p).reverse, (v q).reverse), ((v q).reverse, (v p).reverse)]

/-- One pair of each class: equal; the last two exchanged; turned round; read backwards. -/
def kinds : List (List Nat × List Nat) :=
  [([0, 1, 2], [0, 1, 2]), ([0, 1, 2], [0, 2, 1]), ([0, 1, 2], [1, 2, 0]), ([0, 1, 2], [2, 1, 0])]

/-- **Each pair of orders is a writing of exactly one of the four.** -/
theorem classes : ∀ p ∈ threes, ∀ q ∈ threes, (kinds.filter fun k => (writings k.1 k.2).contains (p, q)).length = 1 := by
  decide +kernel

/-! ## Five fields or fewer -/

/-- **For the letters below `n` there is a table without `p` and `q` exactly if `n` is at most five and `q` is `p` read
backwards.** -/
theorem exactly {n : Nat} {p q : List Nat} (hp : p.Nodup) (hq : q.Nodup) (ho : ∀ x ∈ p, x ∈ List.range n)
    (h₃ : p.length = 3) (same : ∀ x, x ∈ p ↔ x ∈ q) :
    (∃ ws, Lacks ws [p, q] (List.range n)) ↔ n ≤ 5 ∧ q = p.reverse := by
  constructor
  · rintro ⟨ws, S⟩
    refine ⟨Nat.le_of_not_lt fun h => ?_, turned_back S hp hq ho h₃ same⟩
    exact not_same_three (Absent.range_nodup n) (by rw [List.length_range]; exact h) S hp hq ho h₃ same
  · rintro ⟨hn, rfl⟩
    have A := REP100Cases.apart
    have T := (Lacks.of_surplus_five A.surplus (List.nodup_finRange 5) (by decide) A.two.passes.1 (by decide +kernel)
      (by decide +kernel)).swap.map (f := Fin.val) fun _ _ => Fin.eq_of_val_eq
    have T : Lacks _ [[0, 1, 2], [2, 1, 0]] (List.range 5) := T
    -- the letters of `p` and then the others are new names for `0`, `1`, `2` and so on
    have hr : ((List.range n).filter fun x => decide (x ∉ p)).Nodup := (Absent.range_nodup n).sublist List.filter_sublist
    have hq : (p ++ (List.range n).filter fun x => decide (x ∉ p)).Nodup := List.nodup_append.mpr
      ⟨hp, hr, fun x hx y hy e => of_decide_eq_true (List.mem_filter.mp hy).2 (e ▸ hx)⟩
    have P : (List.range n).Perm (p ++ (List.range n).filter fun x => decide (x ∉ p)) :=
      Absent.perm_of (Absent.range_nodup n) hq fun x => by
        rw [List.mem_append, List.mem_filter, decide_eq_true_iff]
        by_cases e : x ∈ p
        · exact ⟨fun _ => .inl e, fun _ => ho x e⟩
        · exact ⟨fun h => .inr ⟨h, e⟩, fun h => (h.resolve_left e).1⟩
    generalize (List.range n).filter (fun x => decide (x ∉ p)) = r at P hq
    have inj := move_inj P hq
    have m := move_list P.length_eq (Absent.range_nodup n)
    have hm : ∀ x, x ∈ (List.range n).map (move (List.range n) (p ++ r)) ↔ x ∈ List.range n := fun x => by
      rw [m]; exact P.mem_iff.symm
    have S := ((T.within (ys := List.range n) fun y hy =>
      List.mem_range.mpr (Nat.lt_of_lt_of_le (List.mem_range.mp hy) hn)).map inj).congr hm
    have h₃' : 3 ≤ n := by
      have := P.length_eq; rw [List.length_range, List.length_append] at this; omega
    have e : List.range n = [0, 1, 2] ++ List.range' 3 (n - 3) := by
      rcases (by omega : n = 3 ∨ n = 4 ∨ n = 5) with rfl | rfl | rfl <;> rfl
    have m' : ([0, 1, 2] ++ List.range' 3 (n - 3)).map (move (List.range n) (p ++ r)) = p ++ r := e ▸ m
    rw [List.map_append] at m'
    obtain ⟨m', _⟩ := List.append_inj m' (by rw [List.length_map, h₃]; rfl)
    rw [show [[0, 1, 2], [2, 1, 0]].map (List.map (move (List.range n) (p ++ r))) =
      [[0, 1, 2].map (move (List.range n) (p ++ r)), ([0, 1, 2].map (move (List.range n) (p ++ r))).reverse] from rfl, m'] at S
    exact ⟨_, S⟩

/-! ## Controls -/

/-- **The same list twice** can't be absent for any number of fields. With both copies there it is a surplus
(`REP100Cases.copies`). -/
theorem equal {ws : List (List Nat)} {xs p : List Nat} (S : Lacks ws [p, p] xs) (hp : p.Nodup) (ho : ∀ x ∈ p, x ∈ xs) :
    p.length ≠ 3 := fun h₃ => by
  have e := turned_back S hp hp ho h₃ fun _ => Iff.rfl
  match p, h₃, hp, e with
  | [a, b, c], _, hp, e =>
    exact (List.nodup_cons.mp hp).1 ((List.cons.inj e).1 ▸ List.mem_cons_of_mem _ List.mem_cons_self)

/-- **Both lists there**: a least table for six fields with `0, 1, 2` and `2, 1, 0` once more. So the premise that both
lists are absent is needed. -/
theorem present : let p : List (Fin 6) := [0, 1, 2]
    Rest.Surplus (p :: p.reverse :: REP53Six.six) (digits 6) [p, p.reverse] ∧ [] ∈ p :: p.reverse :: REP53Six.six := by
  have hn : (digits 6).Nodup := List.nodup_finRange 6
  obtain ⟨S, ho⟩ := (Rest.tight_iff_none hn (by decide)).mp REP61Six.six_tight
  have over : ∀ v : List (Fin 6), ∀ x ∈ v, x ∈ digits 6 := fun _ x _ => List.mem_finRange x
  exact ⟨(S.cons (v := [2, 1, 0]) (by decide) (over _)).cons (by decide) (over _),
    List.mem_cons_of_mem _ (List.mem_cons_of_mem _ ho)⟩

theorem starts_length : starts.length = 729 := by decide +kernel

/-- Some starts and their certificates. -/
def few : List (List (List Nat)) := (starts.drop 1).take 3
def fewCerts : List (List Nat) := ((cut certs []).drop 1).take 3

def closes : List (List (List Nat)) → List (List Nat) → Bool := closed S₆ (S₆.masks 11) (S₆.rows 11) gone

/-- **A lost step**: a certificate of 24 steps is refused without any one of them, except three that it
doesn't need. -/
theorem lost : closes few fewCerts = true ∧ fewCerts.map List.length = [1, 1, 24] ∧ ∀ i < 24,
    closes (few.drop 2) ((fewCerts.drop 2).map (·.eraseIdx i)) = [0, 2, 15].contains i := by decide +kernel

/-- A start without a certificate is refused, and so is a start that leaves a demand of an absent tail open. -/
theorem left_out : closes few (fewCerts.take 2) = false := by decide +kernel
theorem open_demand : ∀ C ∈ few, enough (List.range 6) gone (C.erase [1, 0, 2]) = false := by decide +kernel

/-- **A false quota**: a third word for a demand of an absent tail, and a second one for another demand. -/
theorem third : put (List.range 6) gone [1, 2] [[1, 0, 2], [1, 2, 0]] = none ∧
    (put (List.range 6) gone [1, 2] [[1, 0, 2]]).isSome = true := by decide +kernel
theorem second : put (List.range 6) gone [4, 3] [[3, 4]] = none := by decide +kernel

end Cleap.Tests.REP110

/-! ## Axioms -/

/-- info: 'Cleap.Trace.Obs.FieldsEnv.Lacks.serving_count' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Trace.Obs.FieldsEnv.Lacks.serving_count
/-- info: 'Cleap.Trace.Obs.FieldsEnv.Lacks.of_surplus' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Trace.Obs.FieldsEnv.Lacks.of_surplus
/-- info: 'Cleap.Trace.Obs.FieldsEnv.Lacks.of_surplus_five' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Trace.Obs.FieldsEnv.Lacks.of_surplus_five
/-- info: 'Cleap.Trace.Obs.FieldsEnv.Lacks.within' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Trace.Obs.FieldsEnv.Lacks.within
/-- info: 'Cleap.Trace.Obs.FieldsEnv.Lacks.congr' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Trace.Obs.FieldsEnv.Lacks.congr
/-- info: 'Cleap.Trace.Obs.FieldsEnv.Lacks.perm' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Trace.Obs.FieldsEnv.Lacks.perm
/-- info: 'Cleap.Trace.Obs.FieldsEnv.Lacks.swap' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Trace.Obs.FieldsEnv.Lacks.swap
/-- info: 'Cleap.Trace.Obs.FieldsEnv.Lacks.serving_reverse' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Trace.Obs.FieldsEnv.Lacks.serving_reverse
/-- info: 'Cleap.Trace.Obs.FieldsEnv.Lacks.mirror' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Trace.Obs.FieldsEnv.Lacks.mirror
/-- info: 'Cleap.Trace.Obs.FieldsEnv.Lacks.serving_map' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Trace.Obs.FieldsEnv.Lacks.serving_map
/-- info: 'Cleap.Trace.Obs.FieldsEnv.Lacks.map' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Trace.Obs.FieldsEnv.Lacks.map
/-- info: 'Cleap.Trace.Obs.FieldsEnv.Lacks.each' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Trace.Obs.FieldsEnv.Lacks.each
/-- info: 'Cleap.Trace.Obs.FieldsEnv.Lacks.most' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Trace.Obs.FieldsEnv.Lacks.most
/-- info: 'Cleap.Trace.Obs.FieldsEnv.Lacks.once' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Trace.Obs.FieldsEnv.Lacks.once
/-- info: 'Cleap.Trace.Obs.FieldsEnv.Lacks.single' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Trace.Obs.FieldsEnv.Lacks.single
/-- info: 'Cleap.Trace.Obs.FieldsEnv.Pairs.among_eq' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Trace.Obs.FieldsEnv.Pairs.among_eq
/-- info: 'Cleap.Trace.Obs.FieldsEnv.Pairs.mem_picks' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Trace.Obs.FieldsEnv.Pairs.mem_picks
/-- info: 'Cleap.Trace.Obs.FieldsEnv.Pairs.goes_sound' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Trace.Obs.FieldsEnv.Pairs.goes_sound
/-- info: 'Cleap.Trace.Obs.FieldsEnv.Pairs.put_sound' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Trace.Obs.FieldsEnv.Pairs.put_sound
/-- info: 'Cleap.Trace.Obs.FieldsEnv.Pairs.puts_sound' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Trace.Obs.FieldsEnv.Pairs.puts_sound
/-- info: 'Cleap.Trace.Obs.FieldsEnv.Pairs.grow_sound' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Trace.Obs.FieldsEnv.Pairs.grow_sound
/-- info: 'Cleap.Trace.Obs.FieldsEnv.Pairs.contexts_sound' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Trace.Obs.FieldsEnv.Pairs.contexts_sound
/-- info: 'Cleap.Trace.Obs.FieldsEnv.Pairs.mem_asked' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Trace.Obs.FieldsEnv.Pairs.mem_asked
/-- info: 'Cleap.Trace.Obs.FieldsEnv.Pairs.in_words' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Trace.Obs.FieldsEnv.Pairs.in_words
/-- info: 'Cleap.Trace.Obs.FieldsEnv.Pairs.fits_start' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Trace.Obs.FieldsEnv.Pairs.fits_start
/-- info: 'Cleap.Trace.Obs.FieldsEnv.Pairs.Fits.add' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Trace.Obs.FieldsEnv.Pairs.Fits.add
/-- info: 'Cleap.Trace.Obs.FieldsEnv.Pairs.fits_push' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Trace.Obs.FieldsEnv.Pairs.fits_push
/-- info: 'Cleap.Trace.Obs.FieldsEnv.Pairs.walk_sound' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Trace.Obs.FieldsEnv.Pairs.walk_sound
/-- info: 'Cleap.Trace.Obs.FieldsEnv.Pairs.closed_sound' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Trace.Obs.FieldsEnv.Pairs.closed_sound
/-- info: 'Cleap.Trace.Obs.FieldsEnv.Lacks.face' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Trace.Obs.FieldsEnv.Lacks.face
/-- info: 'Cleap.Trace.Obs.FieldsEnv.Lacks.either' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Trace.Obs.FieldsEnv.Lacks.either
/-- info: 'Cleap.Trace.Obs.FieldsEnv.Pairs.name_inj' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Trace.Obs.FieldsEnv.Pairs.name_inj
/-- info: 'Cleap.Trace.Obs.FieldsEnv.Pairs.name_list' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Trace.Obs.FieldsEnv.Pairs.name_list
/-- info: 'Cleap.Trace.Obs.FieldsEnv.Pairs.named' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Trace.Obs.FieldsEnv.Pairs.named
/-- info: 'Cleap.Trace.Obs.FieldsEnv.Pairs.none_of' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Trace.Obs.FieldsEnv.Pairs.none_of
/-- info: 'Cleap.Trace.Obs.FieldsEnv.Pairs.three_ok' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Trace.Obs.FieldsEnv.Pairs.three_ok
/-- info: 'Cleap.Trace.Obs.FieldsEnv.Pairs.turned_back' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Trace.Obs.FieldsEnv.Pairs.turned_back
/-- info: 'Cleap.Trace.Obs.FieldsEnv.Pairs.gone_ok' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Trace.Obs.FieldsEnv.Pairs.gone_ok
/-- info: 'Cleap.Trace.Obs.FieldsEnv.Pairs.forwards' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Trace.Obs.FieldsEnv.Pairs.forwards
/-- info: 'Cleap.Trace.Obs.FieldsEnv.Pairs.crossed_crossed' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Trace.Obs.FieldsEnv.Pairs.crossed_crossed
/-- info: 'Cleap.Trace.Obs.FieldsEnv.Pairs.back' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Trace.Obs.FieldsEnv.Pairs.back
/-- info: 'Cleap.Trace.Obs.FieldsEnv.Pairs.across' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Trace.Obs.FieldsEnv.Pairs.across
/-- info: 'Cleap.Trace.Obs.FieldsEnv.Pairs.mem_back' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Trace.Obs.FieldsEnv.Pairs.mem_back
/-- info: 'Cleap.Trace.Obs.FieldsEnv.Pairs.mem_across' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Trace.Obs.FieldsEnv.Pairs.mem_across
/-- info: 'Cleap.Trace.Obs.FieldsEnv.Pairs.no_way' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Trace.Obs.FieldsEnv.Pairs.no_way
/-- info: 'Cleap.Trace.Obs.FieldsEnv.Pairs.normal' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Trace.Obs.FieldsEnv.Pairs.normal
/-- info: 'Cleap.Trace.Obs.FieldsEnv.Pairs.normal_of' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Trace.Obs.FieldsEnv.Pairs.normal_of
/-- info: 'Cleap.Tests.REP110.good₆' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP110.good₆
/-- info: 'Cleap.Tests.REP110.all_closed' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP110.all_closed
/-- info: 'Cleap.Tests.REP110.no_normal' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP110.no_normal
/-- info: 'Cleap.Tests.REP110.not_same_three' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP110.not_same_three
/-- info: 'Cleap.Tests.REP110.not_same_fields' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP110.not_same_fields
/-- info: 'Cleap.Tests.REP110.seven' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP110.seven
/-- info: 'Cleap.Tests.REP110.classes' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP110.classes
/-- info: 'Cleap.Tests.REP110.exactly' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP110.exactly
/-- info: 'Cleap.Tests.REP110.equal' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP110.equal
/-- info: 'Cleap.Tests.REP110.present' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP110.present
/-- info: 'Cleap.Tests.REP110.starts_length' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP110.starts_length
/-- info: 'Cleap.Tests.REP110.lost' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP110.lost
/-- info: 'Cleap.Tests.REP110.left_out' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP110.left_out
/-- info: 'Cleap.Tests.REP110.open_demand' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP110.open_demand
/-- info: 'Cleap.Tests.REP110.third' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP110.third
/-- info: 'Cleap.Tests.REP110.second' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP110.second
