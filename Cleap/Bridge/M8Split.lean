import Cleap.Bridge.M7Least
import Cleap.Category
library_module bridge

/-!
# Cleap.Bridge.M8Split: a guard that pushes up two unknowns (step M8.3)

doc/TASK-M8.md D8, D9, H3. Where `k ≤ a + b` fails at lower bounds of `a` and `b`, no one of the two has to
rise; but what the sum lacks is shared between them in one of finitely many ways, and each way gives new lower
bounds. So a witness is looked for on each branch in turn, by step M7's search from the raised point.

* `pairs?`: the two unknowns that a constraint pushes up, with their coefficients.
* `share`, `share_cover` (H3): the raised points, and that every solution is above one of them.
* `shareBy`: the same by the other unknown first; the larger coefficient gives fewer `ways` (step M9).

The search over the raised points, and what it proves where it ends, are in `Cleap/Bridge/M9Cases.lean`.
-/

namespace Cleap.Bridge.LeastPoint

/-- The positions and sizes of a constraint's two negative coefficients, where it has exactly two. -/
def pairs? : List Int → Option ((Nat × Int) × (Nat × Int))
  | [] => none
  | c :: cs =>
    if c < 0 then (one? cs).map fun p => ((0, -c), (p.1 + 1, p.2))
    else (pairs? cs).map fun p => ((p.1.1 + 1, p.1.2), (p.2.1 + 1, p.2.2))
where
  /-- The position and size of the one negative coefficient. -/
  one? : List Int → Option (Nat × Int)
    | [] => none
    | c :: cs => if c < 0 then (if nonneg cs then some (0, -c) else none)
        else (one? cs).map fun p => (p.1 + 1, p.2)

/-- `d` added to the number at a position. -/
def raiseAt : Nat → Nat → List Nat → List Nat
  | 0, d, x :: xs => (x + d) :: xs
  | i + 1, d, x :: xs => x :: raiseAt i d xs
  | _, _, [] => []

/-- One way to share out what a constraint lacks, `s`: the first unknown raised by `t`, the second by what is then
missing. -/
def shareAt (s : Int) (x : List Nat) (p : (Nat × Int) × (Nat × Int)) (t : Nat) : List Nat :=
  raiseAt p.2.1 (up (s - p.1.2 * t) p.2.2) (raiseAt p.1.1 t x)

/-- The points above `x` that a constraint `s` short of holding leaves. -/
def share (s : Int) (x : List Nat) (p : (Nat × Int) × (Nat × Int)) : List (List Nat) :=
  (List.range (up s p.1.2 + 1)).map (shareAt s x p)

theorem le_up {s m : Int} (hm : 0 < m) : s ≤ m * (up s m : Nat) := by
  have h : m * ((-s) / m) ≤ -s := Int.mul_ediv_self_le (by omega)
  have h1 : -((-s) / m) ≤ (up s m : Nat) := by unfold up; omega
  have h2 := Int.mul_le_mul_of_nonneg_left h1 (Int.le_of_lt hm)
  rw [Int.mul_neg] at h2; omega

theorem raiseAt_le : ∀ {i d : Nat} {xs ys : List Nat}, LE xs ys → at0 xs i + d ≤ at0 ys i → LE (raiseAt i d xs) ys
  | i, _, _, _, .nil, _ => by cases i <;> exact .nil
  | 0, _, _, _, .cons _ hl, hd => .cons hd hl
  | i + 1, _, _, _, .cons h hl, hd => .cons h (raiseAt_le (i := i) hl hd)

theorem at0_raiseAt : ∀ {i j d : Nat} {xs : List Nat}, i ≠ j → at0 (raiseAt i d xs) j = at0 xs j
  | i, _, _, [], _ => by cases i <;> rfl
  | 0, 0, _, _ :: _, h => absurd rfl h
  | 0, _ + 1, _, _ :: _, _ => rfl
  | _ + 1, 0, _, _ :: _, _ => rfl
  | i + 1, j + 1, _, _ :: xs, h => at0_raiseAt (i := i) (j := j) (xs := xs) fun e => h (congrArg (· + 1) e)

theorem le_at0 : ∀ {xs ys : List Nat}, LE xs ys → ∀ i, at0 xs i ≤ at0 ys i
  | _, _, .nil, _ => Nat.le_refl 0
  | _, _, .cons h _, 0 => h
  | _, _, .cons _ hl, i + 1 => le_at0 hl i

/-- What the one negative coefficient has to make up. -/
theorem one?_spec : ∀ {cs : List Int} {j : Nat} {b : Int} {xs ys : List Nat}, pairs?.one? cs = some (j, b) →
    LE xs ys → cs.length = xs.length → 0 < b ∧ dot cs xs - b * ((at0 ys j : Int) - at0 xs j) ≤ dot cs ys
  | c :: cs, j, b, _, _, h, .cons (x := x) (y := y) (xs := xs) (ys := ys) hxy hl, hn => by
    unfold pairs?.one? at h
    split at h
    · split at h
      · rename_i hc hp
        cases h
        have h1 := dot_mono hp hl
        refine ⟨by omega, ?_⟩
        show c * (x : Int) + dot cs xs - -c * ((y : Int) - x) ≤ c * y + dot cs ys
        rw [Int.neg_mul, Int.mul_sub]; omega
      · cases h
    · rename_i hc
      obtain ⟨⟨j', b'⟩, hj, he⟩ := Option.map_eq_some_iff.mp h
      cases he
      obtain ⟨h0, h1⟩ := one?_spec hj hl (Nat.succ.inj hn)
      have h2 : c * (x : Int) ≤ c * y := Int.mul_le_mul_of_nonneg_left (by omega) (by omega)
      refine ⟨h0, ?_⟩
      show c * (x : Int) + dot cs xs - b' * ((at0 ys j' : Int) - at0 xs j') ≤ c * y + dot cs ys
      omega

/-- What the two negative coefficients have to make up between them. -/
theorem pairs?_spec : ∀ {cs : List Int} {i j : Nat} {a b : Int} {xs ys : List Nat},
    pairs? cs = some ((i, a), (j, b)) → LE xs ys → cs.length = xs.length → 0 < a ∧ 0 < b ∧ i ≠ j ∧
      dot cs xs - a * ((at0 ys i : Int) - at0 xs i) - b * ((at0 ys j : Int) - at0 xs j) ≤ dot cs ys
  | c :: cs, i, j, a, b, _, _, h, .cons (x := x) (y := y) (xs := xs) (ys := ys) hxy hl, hn => by
    unfold pairs? at h
    split at h
    · rename_i hc
      obtain ⟨⟨j', b'⟩, hj, he⟩ := Option.map_eq_some_iff.mp h
      cases he
      obtain ⟨h0, h1⟩ := one?_spec hj hl (Nat.succ.inj hn)
      refine ⟨by omega, h0, nofun, ?_⟩
      show c * (x : Int) + dot cs xs - -c * ((y : Int) - x) - b' * ((at0 ys j' : Int) - at0 xs j') ≤ c * y + dot cs ys
      rw [Int.neg_mul, Int.mul_sub]; omega
    · rename_i hc
      obtain ⟨⟨⟨i', a'⟩, ⟨j', b'⟩⟩, hj, he⟩ := Option.map_eq_some_iff.mp h
      cases he
      obtain ⟨h0, h1, h2, h3⟩ := pairs?_spec hj hl (Nat.succ.inj hn)
      have h4 : c * (x : Int) ≤ c * y := Int.mul_le_mul_of_nonneg_left (by omega) (by omega)
      refine ⟨h0, h1, fun e => h2 (Nat.succ.inj e), ?_⟩
      show c * (x : Int) + dot cs xs - a' * ((at0 ys i' : Int) - at0 xs i') - b' * ((at0 ys j' : Int) - at0 xs j') ≤
        c * y + dot cs ys
      omega

/-- The cover, for what two unknowns have to make up between them, whichever is raised first. -/
theorem share_cover_of {s a b : Int} {i j : Nat} {xs ys : List Nat} (ha : 0 < a) (hb : 0 < b) (hij : i ≠ j)
    (hl : LE xs ys) (h : s ≤ a * ((at0 ys i : Int) - at0 xs i) + b * ((at0 ys j : Int) - at0 xs j)) :
    ∃ zs ∈ share s xs ((i, a), (j, b)), LE zs ys := by
  have hi := le_at0 hl i
  have hj := le_at0 hl j
  let t := min (at0 ys i - at0 xs i) (up s a)
  refine ⟨_, List.mem_map.mpr ⟨t, List.mem_range.mpr (Nat.lt_succ_of_le (Nat.min_le_right _ _)), rfl⟩, ?_⟩
  refine raiseAt_le (raiseAt_le hl (by
    show at0 xs i + min (at0 ys i - at0 xs i) (up s a) ≤ at0 ys i; omega)) ?_
  rw [at0_raiseAt hij]
  show at0 xs j + up (s - a * (t : Nat)) b ≤ at0 ys j
  have hup : (up (s - a * (t : Nat)) b : Int) ≤ (at0 ys j : Int) - at0 xs j := by
    refine up_le hb (by omega) ?_
    by_cases hc : at0 ys i - at0 xs i ≤ up s a
    · have ht : (t : Int) = (at0 ys i : Int) - at0 xs i := by
        show ((min (at0 ys i - at0 xs i) (up s a) : Nat) : Int) = _
        rw [Nat.min_eq_left hc]; omega
      rw [ht]; omega
    · have ht : t = up s a := Nat.min_eq_right (Nat.le_of_not_le hc)
      have h1 : s ≤ a * (up s a : Nat) := le_up ha
      have h2 : 0 ≤ b * ((at0 ys j : Int) - at0 xs j) := Int.mul_nonneg (by omega) (by omega)
      rw [ht]; omega
  omega

/-- **What a constraint lacks, shared out**: by the first of its two unknowns, or by the second (step M9, D2).
The points come in the same order either way: from nothing for the first unknown to all of it. -/
def shareBy (s : Int) (x : List Nat) (second : Bool) (p : (Nat × Int) × (Nat × Int)) : List (List Nat) :=
  if second then (share s x (p.2, p.1)).reverse else share s x p

/-- **H3, the cover**: where a constraint pushes up two unknowns, every solution above a point is above one of
the points raised by what the constraint lacks there, shared out by either of the two. -/
theorem share_cover {c : Con} {p : (Nat × Int) × (Nat × Int)} {xs ys : List Nat} (second : Bool)
    (hp : pairs? c.cs = some p) (hl : LE xs ys) (hn : c.cs.length = xs.length) (hy : c.holds ys = true) :
    ∃ zs ∈ shareBy (dot c.cs xs + c.k) xs second p, LE zs ys := by
  obtain ⟨⟨i, a⟩, ⟨j, b⟩⟩ := p
  obtain ⟨ha, hb, hij, h⟩ := pairs?_spec hp hl hn
  have hy : dot c.cs ys + c.k ≤ 0 := of_decide_eq_true hy
  unfold shareBy
  split
  · obtain ⟨zs, hz, hle⟩ := share_cover_of hb ha hij.symm hl (s := dot c.cs xs + c.k) (by omega)
    exact ⟨zs, List.mem_reverse.mpr hz, hle⟩
  · exact share_cover_of ha hb hij hl (by omega)

/-- **How many ways** there are to share out `s` by an unknown with coefficient `a` (step M9, D1): one more than
the most that this unknown is raised by. -/
def ways (s a : Int) : Nat := up s a + 1

theorem share_length (s : Int) (x : List Nat) (p : (Nat × Int) × (Nat × Int)) :
    (share s x p).length = ways s p.1.2 := by
  unfold share ways; rw [List.length_map, List.length_range]

/-- The most ways to share out what one guard lacks that are tried. -/
def wide : Nat := 64

/-- The most points tried. -/
def points : Nat := 100

end Cleap.Bridge.LeastPoint
