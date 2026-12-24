import Cleap.Bridge.M11Trial
import Cleap.Category
library_module bridge

/-!
# Cleap.Bridge.M12Trial: shares within the upper bounds of the single unknowns (step M12.2)

doc/TASK-M12.md O4, O5. Like the lists of `M11Trial.lean` these are points to look at and nothing else: **no theorem says
that they cover the solutions, and nothing is concluded where there are none**.

* `cap?`: the bound that the guards with one unknown give for an unknown.
* `boundedShares`: what a guard lacks, shared among the unknowns that it pushes up, each within its bound.
  `boundedShares_ok`: every share is enough and within the bounds. `boundedShares_ne_nil`: wherever the bounds leave room
  there is one, and that is what makes every prefix one that can succeed.
* `Con.within`: the points of those shares.
-/

namespace Cleap.Bridge.LeastPoint

/-- The one unknown of a constraint, with its coefficient, where there is exactly one. -/
def only? : List Int → Option (Nat × Int)
  | [] => none
  | c :: cs => if c = 0 then (only? cs).map fun p => (p.1 + 1, p.2) else if cs.all (· = 0) then some (0, c) else none

/-- **The bound of the unknown at a position**: the least that a constraint with no other unknown gives it. -/
def cap? (gs : List Con) (i : Nat) : Option Nat :=
  (gs.filterMap fun c => match only? c.cs with
    | some (j, a) => if j = i ∧ 0 < a then some ((-c.k) / a).toNat else none
    | none => none).min?

/-- An unknown that a constraint pushes up: its position and size, as in `pushed`, and how far it may be raised. -/
abbrev Raise : Type := (Nat × Int) × Nat

/-- What the unknowns make up of a constraint, each raised as far as it may be. -/
def room : List Raise → Int
  | [] => 0
  | p :: ps => p.1.2 * p.2 + room ps

/-- At most `m` of the numbers from `lo` to `hi`: the two ends first, then those spread evenly between. All of them, where
they are no more than `m`. -/
def places (m lo hi : Nat) : List Nat :=
  (([lo, hi] ++ (List.range (m - 2)).map fun i => lo + (i + 1) * (hi - lo) / (m - 1)).eraseDups).take m

/-- How many shares are tried for one unknown. -/
def spread : Nat := 5

/-- **Shares of `s` within the bounds**, about `m` of them. The share of the first unknown begins where the others, raised
as far as they may be, can just make up the rest (O4). The lists of its shares take turns. -/
def boundedShares : List Raise → Nat → Int → List (List Nat)
  | [], _, s => if s ≤ 0 then [[]] else []
  | p :: ps, m, s =>
    let lo := up (s - room ps) p.1.2
    let hi := min p.2 (up s p.1.2)
    if lo ≤ hi then
      let ds := places (min spread m) lo hi
      let n := (m + ds.length - 1) / ds.length
      inTurn n (ds.map fun (d : Nat) => (boundedShares ps n (s - p.1.2 * (d : Int))).map (d :: ·))
    else []

/-- What a constraint pushes up at a point, with the bounds from there. An unknown without a bound may be raised by all
that the constraint lacks. -/
def Con.raises (gs : List Con) (c : Con) (y : List Nat) : List Raise :=
  (pushed 0 c.cs).map fun p => (p, ((cap? gs p.1).map (· - at0 y p.1)).getD (up (dot c.cs y + c.k) p.2))

/-- **The trial within the bounds**: a constraint that pushes up two unknowns or more, its lack shared out. -/
def Con.within (gs : List Con) (c : Con) (y : List Nat) : List (List Nat) :=
  let ps := c.raises gs y
  (boundedShares ps wide (dot c.cs y + c.k)).map fun ds => raiseEach (ps.map (·.1)) ds y

/-! ## What every share is -/

/-- Each raise is within its bound, one for each unknown. -/
def Bounded : List Raise → List Nat → Prop
  | [], [] => True
  | p :: ps, d :: ds => d ≤ p.2 ∧ Bounded ps ds
  | _, _ => False

theorem mem_places {m lo hi d : Nat} (h : lo ≤ hi) (hd : d ∈ places m lo hi) : lo ≤ d ∧ d ≤ hi := by
  have hd := List.mem_eraseDups.mp (List.mem_of_mem_take hd)
  rcases List.mem_append.mp hd with hd | hd
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl
    · exact ⟨Nat.le_refl _, h⟩
    · exact ⟨h, Nat.le_refl _⟩
  · obtain ⟨i, h1, rfl⟩ := List.mem_map.mp hd
    have h1 := List.mem_range.mp h1
    have : (i + 1) * (hi - lo) / (m - 1) ≤ hi - lo :=
      Nat.div_le_of_le_mul (Nat.mul_le_mul_right _ (by omega))
    exact ⟨Nat.le_add_right .., Nat.le_trans (Nat.add_le_add_left this lo) (Nat.le_of_eq (Nat.add_sub_cancel' h))⟩

theorem places_ne_nil {m lo hi : Nat} (h : 0 < m) : places m lo hi ≠ [] := by
  obtain ⟨m, rfl⟩ : ∃ n, m = n + 1 := ⟨m - 1, by omega⟩
  unfold places
  rw [List.cons_append, List.eraseDups_cons, List.take_succ_cons]
  exact nofun

theorem mem_inTurn {α : Type} {a : α} : ∀ {n : Nat} {ls : List (List α)}, a ∈ inTurn n ls → ∃ l ∈ ls, a ∈ l
  | 0, _, h => nomatch h
  | n + 1, ls, h => by
    rcases List.mem_append.mp h with h | h
    · obtain ⟨l, hl, ha⟩ := List.mem_filterMap.mp h
      exact ⟨l, hl, List.mem_of_mem_head? ha⟩
    · obtain ⟨t, ht, ha⟩ := mem_inTurn h
      obtain ⟨l, hl, rfl⟩ := List.mem_map.mp ht
      exact ⟨l, hl, List.mem_of_mem_tail ha⟩

theorem inTurn_ne_nil {α : Type} {n : Nat} {ls : List (List α)} (hn : 0 < n) {l : List α} (hl : l ∈ ls) (h : l ≠ []) :
    inTurn n ls ≠ [] := by
  obtain ⟨n, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  obtain ⟨a, t, rfl⟩ := List.exists_cons_of_ne_nil h
  exact List.ne_nil_of_mem (List.mem_append_left _ (List.mem_filterMap.mpr ⟨a :: t, hl, rfl⟩))

/-- **Every share makes up what is lacked, and is within the bounds.** -/
theorem boundedShares_ok : ∀ {ps : List Raise} {m : Nat} {s : Int} {ds : List Nat},
    ds ∈ boundedShares ps m s → s ≤ gain (ps.map (·.1)) ds ∧ Bounded ps ds
  | [], _, s, ds, h => by
    unfold boundedShares at h
    split at h
    · cases List.mem_singleton.mp h
      exact ⟨‹s ≤ 0›, trivial⟩
    · cases h
  | p :: ps, m, s, ds, h => by
    unfold boundedShares at h
    dsimp only at h
    split at h
    · rename_i hle
      obtain ⟨l, hl, hd⟩ := mem_inTurn h
      obtain ⟨d, hp, rfl⟩ := List.mem_map.mp hl
      obtain ⟨es, he, rfl⟩ := List.mem_map.mp hd
      obtain ⟨h1, h2⟩ := boundedShares_ok he
      have := mem_places hle hp
      refine ⟨?_, by omega, h2⟩
      show s ≤ p.1.2 * (d : Int) + gain (ps.map (·.1)) es
      omega
    · cases h

theorem room_nonneg : ∀ {ps : List Raise}, (∀ p ∈ ps, 0 < p.1.2) → 0 ≤ room ps
  | [], _ => Int.le_refl 0
  | p :: ps, h => by
    have h1 := Int.mul_nonneg (Int.le_of_lt (h p (.head _))) (Int.natCast_nonneg p.2)
    have h2 := room_nonneg fun q hq => h q (.tail _ hq)
    show 0 ≤ p.1.2 * (p.2 : Int) + room ps
    omega

/-- **Where the bounds leave room there is a share**: no prefix is begun that can't succeed, since this holds for what is
left after each share of the first unknown too. -/
theorem boundedShares_ne_nil : ∀ {ps : List Raise} {m : Nat} {s : Int},
    (∀ p ∈ ps, 0 < p.1.2) → 0 < m → s ≤ room ps → boundedShares ps m s ≠ []
  | [], _, s, _, _, h => by
    unfold boundedShares
    rw [ite_eq_left (show s ≤ 0 from h)]
    exact nofun
  | p :: ps, m, s, hp, hm, h => by
    have ha := hp p (.head _)
    have h : s ≤ p.1.2 * (p.2 : Int) + room ps := h
    have hr := room_nonneg fun q hq => hp q (.tail _ hq)
    have hle : up (s - room ps) p.1.2 ≤ min p.2 (up s p.1.2) :=
      Nat.le_min.mpr ⟨Int.ofNat_le.mp (up_le ha (Int.natCast_nonneg _) (by omega)),
        Int.ofNat_le.mp (up_le ha (Int.natCast_nonneg _) (by have := le_up ha (s := s); omega))⟩
    unfold boundedShares
    dsimp only
    rw [ite_eq_left hle]
    obtain ⟨d, ds, he⟩ := List.exists_cons_of_ne_nil
      (places_ne_nil (m := min spread m) (lo := up (s - room ps) p.1.2) (hi := min p.2 (up s p.1.2))
        (Nat.lt_min.mpr ⟨by decide, hm⟩))
    have hd := mem_places hle (he ▸ List.mem_cons_self : d ∈ places _ _ _)
    have hn : 0 < (m + (d :: ds).length - 1) / (d :: ds).length :=
      Nat.div_pos (by rw [List.length_cons]; omega) (Nat.succ_pos _)
    rw [he]
    refine inTurn_ne_nil hn (List.mem_map.mpr ⟨d, .head _, rfl⟩) ?_
    refine fun hc => boundedShares_ne_nil (fun q hq => hp q (.tail _ hq)) hn ?_ (List.map_eq_nil_iff.mp hc)
    have h1 := le_up ha (s := s - room ps)
    have h2 := Int.mul_le_mul_of_nonneg_left (Int.ofNat_le.mpr hd.1) (Int.le_of_lt ha)
    omega

end Cleap.Bridge.LeastPoint
