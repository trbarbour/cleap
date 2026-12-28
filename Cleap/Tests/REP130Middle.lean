import Cleap.Tests.REP120Three
import Cleap.Tests.REP130Data

/-!
# Cleap.Tests.REP130Middle: a known pair of surplus lists with the common fields `2`, `3` and `4` (step REP130)

doc/TASK-LEAN-AFTER-1201.md; results in doc/reports/REPORT-REP130.md. Step REP120 leaves five kinds of faces for a table whose
surplus lists have the three middle fields in common. Its weights don't know the lists. Here they do.

* `pairs`: 37 pairs of lists. `Left p q`, **`listed`**: a pair whose lists are among the known single ones, `places`, is one of
  them, or it is one with the two lists exchanged, or one backwards.
* `certs`, **`cover`**: eight sets of weights are enough for the five kinds with all 37 pairs.
* **`no_set`**: a set of weights excludes its kind with its pairs.
* **`no_table`**: so no table has such surplus lists, if they are absent. That is a second proof for these pairs, without words
  that other parts of a table must have.
* Controls: `wrong_set`, `light_pair`, `present`: what the weights don't show.
-/

namespace Cleap.Tests.REP130

open Cleap.Trace.Obs Cleap.Trace.Obs.FieldsEnv Cleap.Trace.Obs.FieldsEnv.Rest Cleap.Trace.Obs.FieldsEnv.Rest.Pack
open Cleap.Trace.Obs.FieldsEnv.Absent (Word Kind Upto upto has has_iff nth and_iff)
open Cleap.Tests.REP94 (words skip)
open Cleap.Tests.REP120 (Normal Has lacks left same same_iff turn back_has normal_left)

/-! ## The pairs -/

/-- Pairs of surplus lists, one for each class up to exchange and direction. -/
def pairs : List (Word × Word) := [
  ([4, 3, 2, 0], [4, 3, 2, 1]), ([4, 3, 2, 1], [5, 4, 3, 2]), ([0, 2, 1, 3, 4], [5, 4, 3, 2]),
  ([0, 2, 4, 6, 3], [5, 4, 3, 2]), ([0, 3, 2, 4, 5], [4, 3, 2, 1]), ([3, 4, 0, 1, 2], [5, 4, 3, 2]),
  ([3, 4, 6, 1, 2], [5, 4, 3, 2]), ([4, 3, 2, 1, 0], [5, 4, 3, 2]), ([4, 3, 6, 0, 2], [4, 3, 2, 1]),
  ([5, 4, 3, 2, 0], [4, 3, 2, 1]), ([0, 2, 1, 3, 4], [2, 3, 5, 4, 6]), ([0, 2, 1, 3, 4], [4, 5, 6, 2, 3]),
  ([0, 2, 1, 3, 4], [6, 5, 4, 3, 2]), ([3, 4, 0, 1, 2], [4, 5, 6, 2, 3]), ([3, 4, 0, 1, 2], [6, 5, 4, 3, 2]),
  ([4, 3, 2, 1, 0], [6, 5, 4, 3, 2]), ([0, 1, 2, 3, 4, 6], [5, 4, 3, 2]), ([0, 1, 2, 6, 3, 4], [5, 4, 3, 2]),
  ([0, 2, 3, 6, 4, 5], [4, 3, 2, 1]), ([1, 0, 2, 3, 6, 4], [5, 4, 3, 2]), ([1, 0, 3, 2, 6, 4], [5, 4, 3, 2]),
  ([1, 0, 6, 2, 3, 4], [5, 4, 3, 2]), ([1, 2, 3, 0, 6, 4], [5, 4, 3, 2]), ([1, 2, 6, 0, 3, 4], [5, 4, 3, 2]),
  ([2, 0, 4, 1, 6, 3], [5, 4, 3, 2]), ([2, 1, 0, 6, 4, 3], [5, 4, 3, 2]), ([3, 0, 4, 1, 6, 2], [5, 4, 3, 2]),
  ([3, 2, 4, 1, 6, 0], [5, 4, 3, 2]), ([3, 2, 6, 4, 1, 0], [5, 4, 3, 2]), ([4, 3, 5, 2, 6, 0], [4, 3, 2, 1]),
  ([4, 3, 6, 5, 2, 0], [4, 3, 2, 1]), ([4, 6, 2, 3, 0, 1], [5, 4, 3, 2]), ([4, 6, 3, 2, 0, 1], [5, 4, 3, 2]),
  ([6, 1, 3, 2, 4, 0], [5, 4, 3, 2]), ([6, 2, 4, 1, 3, 0], [5, 4, 3, 2]), ([6, 3, 4, 1, 2, 0], [5, 4, 3, 2]),
  ([6, 4, 3, 2, 1, 0], [5, 4, 3, 2])]

/-- The single lists of four to six fields that a table for six fields can lack, by the solver of step REP121. Only the first
three are proved to be all of their length. Nothing here says so for the others. -/
def places : List Word := [
  [3, 2, 1, 0], [4, 3, 2, 1], [5, 4, 3, 2], [0, 1, 4, 3, 5], [0, 2, 1, 3, 4], [0, 2, 1, 4, 5], [0, 2, 4, 5, 3],
  [1, 2, 4, 3, 5], [2, 0, 1, 3, 5], [3, 2, 5, 0, 1], [3, 4, 0, 1, 2], [3, 4, 5, 0, 1], [3, 4, 5, 1, 2],
  [4, 3, 2, 1, 0], [4, 5, 0, 1, 2], [4, 5, 0, 3, 2], [5, 4, 3, 2, 1], [0, 1, 2, 3, 4, 5], [0, 1, 2, 5, 3, 4],
  [1, 0, 2, 3, 5, 4], [1, 0, 3, 2, 5, 4], [1, 0, 5, 2, 3, 4], [1, 2, 0, 3, 4, 5], [1, 2, 3, 0, 5, 4],
  [1, 2, 5, 0, 3, 4], [2, 0, 4, 1, 5, 3], [2, 1, 0, 5, 4, 3], [3, 0, 4, 1, 5, 2], [3, 2, 4, 1, 5, 0],
  [3, 2, 5, 4, 1, 0], [4, 5, 2, 3, 0, 1], [4, 5, 3, 2, 0, 1], [5, 0, 4, 1, 3, 2], [5, 1, 3, 2, 4, 0],
  [5, 2, 4, 1, 3, 0], [5, 3, 4, 1, 2, 0], [5, 4, 1, 0, 3, 2], [5, 4, 3, 2, 1, 0]]

/-- Without the field `a`, the list `p` is one of these. -/
def Single (a : Nat) (p : Word) : Prop := ∃ l ∈ places, l.map (skip a) = p

/-- What the known single lists leave for two surplus lists with the common fields `2`, `3` and `4`. -/
structure Left (p q : Word) : Prop where
  common : ∀ m, m ∈ p ∧ m ∈ q ↔ m ∈ [2, 3, 4]
  first : ∀ a ∈ q, a ∉ p → Single a p
  second : ∀ b ∈ p, b ∉ q → Single b q
  more : ∃ a ∈ q, a ∉ p
  other : ∃ b ∈ p, b ∉ q

/-- Whether two pairs are the same. -/
def twin (x y : Word × Word) : Bool := Absent.same x.1 y.1 && Absent.same x.2 y.2

/-- Whether a pair is one of `pairs`, or one with the lists exchanged, or one of these backwards. -/
def known (p q : Word) : Bool := pairs.any fun x => twin x (p, q) || twin x (q, p) || twin x (REP94.flip p, REP94.flip q) ||
  twin x (REP94.flip q, REP94.flip p)

/-- A field that is missing, with a list. -/
def slots : List (Nat × Word) := ((Upto 6).flatMap fun a => places.map fun l => (a, l.map (skip a))).filter fun s =>
  has 2 s.2 && has 3 s.2 && has 4 s.2

/-- Whether `Left` fails for two lists. -/
def bad (p q : Word) : Bool := (Upto 6).any fun a => bif has a p then
    bif has a q then !has a [2, 3, 4] else !slots.any fun s => Nat.beq s.1 a && Absent.same s.2 q
  else has a q && !slots.any fun s => Nat.beq s.1 a && Absent.same s.2 p

theorem all_slots : (slots.all fun s => slots.all fun r => !has s.1 r.2 || !has r.1 s.2 || bad s.2 r.2 ||
    known s.2 r.2) = true := by decide +kernel

theorem twin_iff {x y : Word × Word} : twin x y = true ↔ x = y := by
  unfold twin
  rw [and_iff, Absent.same_iff, Absent.same_iff]
  exact ⟨fun h => Prod.ext h.1 h.2, fun h => h ▸ ⟨rfl, rfl⟩⟩

theorem mem_slots {a : Nat} {p : Word} (ha : a ∈ Upto 6) (h : Single a p) (h₂ : 2 ∈ p) (h₃ : 3 ∈ p) (h₄ : 4 ∈ p) :
    (a, p) ∈ slots := by
  obtain ⟨l, hl, rfl⟩ := h
  exact List.mem_filter.mpr ⟨List.mem_flatMap.mpr ⟨a, ha, List.mem_map.mpr ⟨l, hl, rfl⟩⟩,
    and_iff.mpr ⟨and_iff.mpr ⟨has_iff.mpr h₂, has_iff.mpr h₃⟩, has_iff.mpr h₄⟩⟩

theorem slots_any {a : Nat} {p : Word} (h : (a, p) ∈ slots) : (slots.any fun s => Nat.beq s.1 a && Absent.same s.2 p) = true :=
  List.any_eq_true.mpr ⟨_, h, and_iff.mpr ⟨Absent.beq_iff.mpr rfl, Absent.same_iff.mpr rfl⟩⟩

/-- **There are no other pairs.** -/
theorem listed {p q : Word} (hp : ∀ x ∈ p, x ∈ Upto 6) (hq : ∀ x ∈ q, x ∈ Upto 6) (L : Left p q) :
    ∃ x ∈ pairs, x = (p, q) ∨ x = (q, p) ∨ x = (REP94.flip p, REP94.flip q) ∨ x = (REP94.flip q, REP94.flip p) := by
  have two := (L.common 2).mpr (by decide)
  have three := (L.common 3).mpr (by decide)
  have four := (L.common 4).mpr (by decide)
  have sp {a : Nat} (h : a ∈ q) (h' : a ∉ p) := mem_slots (hq a h) (L.first a h h') two.1 three.1 four.1
  have sq {b : Nat} (h : b ∈ p) (h' : b ∉ q) := mem_slots (hp b h) (L.second b h h') two.2 three.2 four.2
  have not_has {a : Nat} {v : Word} (h : a ∉ v) : has a v = false := Bool.eq_false_iff.mpr fun e => h (has_iff.mp e)
  obtain ⟨a, ha, ha'⟩ := L.more
  obtain ⟨b, hb, hb'⟩ := L.other
  have h := List.all_eq_true.mp (List.all_eq_true.mp all_slots _ (sp ha ha')) _ (sq hb hb')
  dsimp only at h
  rw [has_iff.mpr ha, has_iff.mpr hb] at h
  have fine : bad p q = false := Bool.eq_false_iff.mpr fun h => by
    obtain ⟨c, _, h⟩ := List.any_eq_true.mp h
    by_cases h₁ : c ∈ p <;> by_cases h₂ : c ∈ q
    · rw [has_iff.mpr h₁, has_iff.mpr h₂, has_iff.mpr ((L.common c).mp ⟨h₁, h₂⟩)] at h; cases h
    · rw [has_iff.mpr h₁, not_has h₂, slots_any (sq h₁ h₂)] at h; cases h
    · rw [not_has h₁, has_iff.mpr h₂, slots_any (sp h₂ h₁)] at h; cases h
    · rw [not_has h₁, not_has h₂] at h; cases h
  rw [fine] at h
  obtain ⟨x, hx, h⟩ := List.any_eq_true.mp h
  refine ⟨x, hx, ?_⟩
  rcases Bool.or_eq_true_iff.mp h with h | h
  · rcases Bool.or_eq_true_iff.mp h with h | h
    · rcases Bool.or_eq_true_iff.mp h with h | h
      · exact .inl (twin_iff.mp h)
      · exact .inr (.inl (twin_iff.mp h))
    · exact .inr (.inr (.inl (twin_iff.mp h)))
  · exact .inr (.inr (.inr (twin_iff.mp h)))

/-! ## The weights -/

/-- Both lists are neighbours, and only this pair needs weights by which they weigh more than `0`. -/
def equal : Word × Word := ([4, 3, 2, 1], [5, 4, 3, 2])

/-- The two lists have the same first three fields. -/
def close : Word × Word := ([4, 3, 2, 0], [4, 3, 2, 1])

/-- For each set of weights its kind and its pairs. -/
def certs : List (Nat × Kind × List (Word × Word)) := [
  (0, [(2, 0), (3, 0), (4, 0)], pairs.filter fun x => Absent.same x.2 [4, 3, 2, 1]),
  (1, [(2, 0), (3, 0), (4, 0)], pairs.filter fun x => !Absent.same x.2 [4, 3, 2, 1] && !twin x equal),
  (2, [(2, 0), (3, 0), (4, 4)], pairs), (3, [(2, 1), (3, 1), (4, 1)], [close]),
  (4, [(2, 1), (3, 1), (4, 1)], pairs.filter fun x => !twin x close), (5, [(2, 2), (3, 2), (4, 2)], pairs),
  (6, [(2, 4), (3, 0), (4, 0)], pairs), (7, [(2, 0), (3, 0), (4, 0)], [equal])]

/-- **Five kinds with 37 pairs each** are 185 combinations, and each has a set of weights. -/
theorem sizes : pairs.length = 37 ∧ certs.map (·.2.2.length) = [7, 29, 37, 1, 36, 37, 37, 1] ∧
    (certs.flatMap fun c => c.2.2).length = 5 * 37 := by decide +kernel

/-- Every kind with these three missing fields that step REP120 leaves is there with every pair. -/
theorem cover : (REP120.left.all fun k => !same (k.map fun b => (b.1, 0)) [(2, 0), (3, 0), (4, 0)] ||
    pairs.all fun x => certs.any fun c => same c.2.1 k && c.2.2.any (twin x)) = true := by decide +kernel

/-- Whether the demands and two lists weigh more than the words of a kind, which weigh `h` and are `n`. -/
noncomputable def over (j h n : Nat) (x : Word × Word) : Bool := Nat.blt (h + 449347584)
  (dig j all + dig j (look demands tails full x.1) + dig j (look demands tails full x.2) + 229376 * n)

/-- The same for all pairs of a set. What the kind weighs is added up once. -/
noncomputable def excludes (j : Nat) (k : Kind) (xs : List (Word × Word)) : Bool := Nat.ble (words [] k).length 9000 &&
  force (dig j (sum (look demands tails full) (words [] k))) fun h => force (words [] k).length fun n => xs.all (over j h n)

theorem certs_ok : (certs.all fun c => excludes c.1 c.2.1 c.2.2) = true := by decide +kernel

theorem certs_fields : ∀ c ∈ certs, c.1 < 8 ∧ c.2.1.map (·.1) = [2, 3, 4] ∧ (c.1 = 7 → c.2.2 = [equal]) := by decide +kernel

theorem pairs_fine : ∀ c ∈ certs, ∀ x ∈ c.2.2, (x.1.Nodup ∧ ∀ y ∈ x.1, y ∈ Upto 6) ∧ x.2.Nodup ∧ ∀ y ∈ x.2, y ∈ Upto 6 := by
  decide +kernel

variable {ws rs : List Word} {p q : Word}

/-- **No table with the surplus lists of a set has its kind**, if the lists are absent. -/
theorem no_set {c : Nat × Kind × List (Word × Word)} (hc : c ∈ certs) (hx : (p, q) ∈ c.2.2) (N : Normal ws rs (c.2.1.map (·.1)))
    (hr : rs.Perm [p, q]) (hp : p ∉ ws) (hq : q ∉ ws) : ¬ Has ws c.2.1 := fun h => by
  obtain ⟨hj, hf, h₇⟩ := certs_fields c hc
  obtain ⟨⟨hp₁, hp₂⟩, hq₁, hq₂⟩ := pairs_fine c hc _ hx
  obtain ⟨hl, hw⟩ := and_iff.mp (List.all_eq_true.mp certs_ok c hc)
  rw [force_eq, force_eq] at hw
  have hw := Nat.le_of_ble_eq_true (List.all_eq_true.mp hw _ hx)
  have P : (ws.filter (lacks c.2.1)).Perm (words [] c.2.1) := N.known_perm [] (fun b hb => List.mem_map_of_mem hb) h
  have inside : ∀ v ∈ words [] c.2.1, v ∈ ws := fun v hv => (List.mem_filter.mp (P.mem_iff.mpr hv)).1
  have heavy := books.over hj (fun v hv => ⟨N.surplus.nodup v (inside v hv), N.surplus.over v (inside v hv)⟩) ⟨hp₁, hp₂⟩
    ⟨hq₁, hq₂⟩ (Nat.le_of_ble_eq_true hl) hw
  have b := N.surplus.fixed (weight (demands.find 0) c.1) (List.filter_append_perm (lacks c.2.1) ws).symm fun v hv => by
    obtain ⟨hv, n⟩ := List.mem_filter.mp hv
    have hm : ∀ m ∈ [2, 3, 4], m ∈ v := fun m hm => by
      obtain ⟨b, hb, rfl⟩ := List.mem_map.mp (hf ▸ hm)
      refine has_iff.mp (Decidable.byContradiction fun e => ?_)
      have : lacks c.2.1 v = true := List.any_eq_true.mpr ⟨b, hb, by rw [Bool.eq_false_iff.mpr e]; rfl⟩
      rw [this] at n; cases n
    by_cases e : c.1 = 7
    · cases List.mem_singleton.mp (h₇ e ▸ hx)
      rw [e]
      exact atMost_seven (fun e => hp (e ▸ hv)) (fun e => hq (e ▸ hv)) (N.surplus.nodup v hv) (N.surplus.over v hv) hm
    · exact atMost (Nat.lt_of_le_of_ne (Nat.le_of_lt_succ hj) e) (N.surplus.nodup v hv) (N.surplus.over v hv) hm
  rw [total_perm P, total_perm hr] at b
  exact Int.not_lt.mpr b heavy

/-- The same for each of the 37 pairs, whatever the kind. -/
theorem no_listed (N : Normal ws rs [2, 3, 4]) (hx : (p, q) ∈ pairs) (hr : rs.Perm [p, q]) (hp : p ∉ ws) (hq : q ∉ ws) : False := by
  obtain ⟨k, hk, e, h⟩ := normal_left N rfl (by decide)
  have g := List.all_eq_true.mp cover k hk
  have e' : k.map (fun b => (b.1, 0)) = [(2, 0), (3, 0), (4, 0)] := by
    rw [show k.map (fun b => (b.1, 0)) = (k.map (·.1)).map (·, 0) by rw [List.map_map]; rfl, e]; rfl
  rw [e', same_iff.mpr rfl] at g
  obtain ⟨c, hc, g⟩ := List.any_eq_true.mp (List.all_eq_true.mp g _ hx)
  obtain ⟨g₁, g₂⟩ := and_iff.mp g
  obtain ⟨y, hy, g₂⟩ := List.any_eq_true.mp g₂
  cases twin_iff.mp g₂
  cases same_iff.mp g₁
  exact no_set hc hy (e ▸ N) hr hp hq h

theorem flip_flip {v : Word} (h : ∀ x ∈ v, x ∈ Upto 6) : REP94.flip (REP94.flip v) = v := by
  unfold REP94.flip
  rw [List.map_reverse, List.reverse_reverse, List.map_map]
  exact (List.map_congr_left fun x hx => Nat.sub_sub_self (upto.mp (h x hx))).trans (List.map_id v)

/-- **No table for seven fields has two absent surplus lists with the common fields `2`, `3` and `4`**, if the lists are among
the known single ones. -/
theorem no_table (N : Normal ws rs [2, 3, 4]) (hr : rs.Perm [p, q]) (hp : p ∉ ws) (hq : q ∉ ws) (L : Left p q) : False := by
  have op := N.over p (hr.mem_iff.mpr List.mem_cons_self)
  have oq := N.over q (hr.mem_iff.mpr (List.mem_cons_of_mem _ List.mem_cons_self))
  have hr' : rs.Perm [q, p] := hr.trans (.swap ..)
  have gone {v : Word} (o : ∀ x ∈ v, x ∈ Upto 6) (h : v ∉ ws) : REP94.flip v ∉ ws.map REP94.flip := fun hv => by
    obtain ⟨u, hu, e⟩ := List.mem_map.mp hv
    have := congrArg REP94.flip e
    rw [flip_flip (N.surplus.over u hu), flip_flip o] at this
    exact h (this ▸ hu)
  obtain ⟨x, hx, rfl | rfl | rfl | rfl⟩ := listed op oq L
  · exact no_listed N hx hr hp hq
  · exact no_listed N hx hr' hq hp
  · exact no_listed N.back hx (hr.map REP94.flip) (gone op hp) (gone oq hq)
  · exact no_listed N.back hx (hr'.map REP94.flip) (gone oq hq) (gone op hp)

/-! ## Controls -/

/-- **Other weights don't do**: those of the sets `0` and `1` with each other's pairs, and those of the set `4` with `close`. -/
theorem wrong_set : excludes 0 [(2, 0), (3, 0), (4, 0)] [([0, 2, 1, 3, 4], [5, 4, 3, 2])] = false ∧
    excludes 1 [(2, 0), (3, 0), (4, 0)] [close] = false ∧ excludes 4 [(2, 1), (3, 1), (4, 1)] [close] = false := by decide +kernel

/-- **The pair matters**: with two other lists no set excludes anything. -/
theorem light_pair : (certs.all fun c => !excludes c.1 c.2.1 [([0, 2, 3, 4], [6, 4, 2, 3])]) = true := by decide +kernel

/-- **That the two lists are absent is needed** for the set `7`: there they weigh more than `0`. -/
theorem present : 229376 < dig 7 (look demands tails full equal.1) ∧ 229376 < dig 7 (look demands tails full equal.2) := by
  decide +kernel

end Cleap.Tests.REP130

/-! ## Axioms -/

/-- info: 'Cleap.Trace.Obs.FieldsEnv.Rest.Surplus.fixed' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Trace.Obs.FieldsEnv.Rest.Surplus.fixed
/-- info: 'Cleap.Trace.Obs.FieldsEnv.Rest.Pack.Trie.find_put' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Trace.Obs.FieldsEnv.Rest.Pack.Trie.find_put
/-- info: 'Cleap.Trace.Obs.FieldsEnv.Rest.Pack.Books.atMost' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Trace.Obs.FieldsEnv.Rest.Pack.Books.atMost
/-- info: 'Cleap.Trace.Obs.FieldsEnv.Rest.Pack.Books.over' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Trace.Obs.FieldsEnv.Rest.Pack.Books.over
/-- info: 'Cleap.Tests.REP130.block₀' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP130.block₀
/-- info: 'Cleap.Tests.REP130.block₁' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP130.block₁
/-- info: 'Cleap.Tests.REP130.block₂' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP130.block₂
/-- info: 'Cleap.Tests.REP130.block₃' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP130.block₃
/-- info: 'Cleap.Tests.REP130.block₄' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP130.block₄
/-- info: 'Cleap.Tests.REP130.block₅' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP130.block₅
/-- info: 'Cleap.Tests.REP130.block₆' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP130.block₆
/-- info: 'Cleap.Tests.REP130.part₀' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP130.part₀
/-- info: 'Cleap.Tests.REP130.part₁' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP130.part₁
/-- info: 'Cleap.Tests.REP130.part₂' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP130.part₂
/-- info: 'Cleap.Tests.REP130.part₃' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP130.part₃
/-- info: 'Cleap.Tests.REP130.part₄' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP130.part₄
/-- info: 'Cleap.Tests.REP130.part₅' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP130.part₅
/-- info: 'Cleap.Tests.REP130.part₆' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP130.part₆
/-- info: 'Cleap.Tests.REP130.free₀' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP130.free₀
/-- info: 'Cleap.Tests.REP130.free₁' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP130.free₁
/-- info: 'Cleap.Tests.REP130.free₂' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP130.free₂
/-- info: 'Cleap.Tests.REP130.free₃' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP130.free₃
/-- info: 'Cleap.Tests.REP130.free₄' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP130.free₄
/-- info: 'Cleap.Tests.REP130.free₅' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP130.free₅
/-- info: 'Cleap.Tests.REP130.free₆' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP130.free₆
/-- info: 'Cleap.Tests.REP130.last₀' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP130.last₀
/-- info: 'Cleap.Tests.REP130.last₁' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP130.last₁
/-- info: 'Cleap.Tests.REP130.last₂' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP130.last₂
/-- info: 'Cleap.Tests.REP130.last₃' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP130.last₃
/-- info: 'Cleap.Tests.REP130.last₄' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP130.last₄
/-- info: 'Cleap.Tests.REP130.last₅' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP130.last₅
/-- info: 'Cleap.Tests.REP130.last₆' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP130.last₆
/-- info: 'Cleap.Tests.REP130.books' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP130.books
/-- info: 'Cleap.Tests.REP130.two_fields' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP130.two_fields
/-- info: 'Cleap.Tests.REP130.free_all' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP130.free_all
/-- info: 'Cleap.Tests.REP130.last_all' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP130.last_all
/-- info: 'Cleap.Tests.REP130.atMost' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP130.atMost
/-- info: 'Cleap.Tests.REP130.others_same' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP130.others_same
/-- info: 'Cleap.Tests.REP130.atMost_seven' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP130.atMost_seven
/-- info: 'Cleap.Tests.REP130.all_slots' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP130.all_slots
/-- info: 'Cleap.Tests.REP130.twin_iff' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP130.twin_iff
/-- info: 'Cleap.Tests.REP130.mem_slots' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP130.mem_slots
/-- info: 'Cleap.Tests.REP130.slots_any' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP130.slots_any
/-- info: 'Cleap.Tests.REP130.listed' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP130.listed
/-- info: 'Cleap.Tests.REP130.sizes' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP130.sizes
/-- info: 'Cleap.Tests.REP130.cover' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP130.cover
/-- info: 'Cleap.Tests.REP130.certs_ok' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP130.certs_ok
/-- info: 'Cleap.Tests.REP130.certs_fields' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP130.certs_fields
/-- info: 'Cleap.Tests.REP130.pairs_fine' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP130.pairs_fine
/-- info: 'Cleap.Tests.REP130.no_set' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP130.no_set
/-- info: 'Cleap.Tests.REP130.no_listed' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP130.no_listed
/-- info: 'Cleap.Tests.REP130.flip_flip' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP130.flip_flip
/-- info: 'Cleap.Tests.REP130.no_table' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP130.no_table
/-- info: 'Cleap.Tests.REP130.wrong_set' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP130.wrong_set
/-- info: 'Cleap.Tests.REP130.light_pair' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP130.light_pair
/-- info: 'Cleap.Tests.REP130.present' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP130.present
