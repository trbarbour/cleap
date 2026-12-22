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
* `search`: the branches, the first tried first, with a bound on how many ways one guard may be shared out
  (`wide`) and on the number of points (`points`). What it finds is a proposal, checked on every guard where it
  is used. **That nothing is found refutes nothing** (D8).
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

/-- The points above `x` that a constraint `s` short of holding leaves: the first unknown raised by `t`, the
second by what is then missing. -/
def share (s : Int) (x : List Nat) (p : (Nat × Int) × (Nat × Int)) : List (List Nat) :=
  (List.range (up s p.1.2 + 1)).map fun (t : Nat) => raiseAt p.2.1 (up (s - p.1.2 * t) p.2.2) (raiseAt p.1.1 t x)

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

/-- **H3, the cover**: where a constraint pushes up two unknowns, every solution above a point is above one of
the points raised by what the constraint lacks there. -/
theorem share_cover {c : Con} {p : (Nat × Int) × (Nat × Int)} {xs ys : List Nat} (hp : pairs? c.cs = some p)
    (hl : LE xs ys) (hn : c.cs.length = xs.length) (hy : c.holds ys = true) :
    ∃ zs ∈ share (dot c.cs xs + c.k) xs p, LE zs ys := by
  obtain ⟨⟨i, a⟩, ⟨j, b⟩⟩ := p
  obtain ⟨ha, hb, hij, h⟩ := pairs?_spec hp hl hn
  have hy : dot c.cs ys + c.k ≤ 0 := of_decide_eq_true hy
  have hi := le_at0 hl i
  have hj := le_at0 hl j
  let s := dot c.cs xs + c.k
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
      rw [ht]
      show dot c.cs xs + c.k - _ ≤ _
      omega
    · have ht : t = up s a := Nat.min_eq_right (Nat.le_of_not_le hc)
      have h1 : s ≤ a * (up s a : Nat) := le_up ha
      have h2 : 0 ≤ b * ((at0 ys j : Int) - at0 xs j) := Int.mul_nonneg (by omega) (by omega)
      rw [ht]; omega
  omega

/-! ## The search -/

/-- The most ways to share out what one guard lacks (D9). -/
def wide : Nat := 64

/-- The most points tried. -/
def points : Nat := 100

/-- **How a search over shares ends**: numbers that every constraint accepts; a guard that lacks more than
`wide` at a point; the number of points used up; or every branch tried, where `left` says whether one was left
without being settled (a guard that pushes up three or more, or step M7's search still climbing). Only the first
says anything about the constraints. -/
inductive Shared where
  | found (x : List Nat)
  | tooWide (guard lacks : Nat) (reached : List Nat)
  | spent
  | tried (left : Bool)
  deriving DecidableEq, Repr

/-- The points on the stack, the first tried first: step M7's search from it, then the first constraint that
fails there, shared out. -/
def search (gs : List Con) : Nat → Bool → List (List Nat) → Shared
  | _, left, [] => .tried left
  | 0, _, _ :: _ => .spent
  | n + 1, left, x :: xs =>
    match solve (inClass gs) fuel x with
    | .clash _ _ => search gs n left xs
    | .climbing => search gs n true xs
    | .least y =>
      match gs.find? fun c => !c.holds y with
      | none => .found y
      | some c =>
        match pairs? c.cs with
        | none => search gs n true xs
        | some p =>
          let s := dot c.cs y + c.k
          if wide < up s p.1.2 then .tooWide c.guard (up s p.1.2) y
          else search gs n left (share s y p ++ xs)

/-- **What is found satisfies every constraint.** -/
theorem search_found {gs : List Con} : ∀ {n : Nat} {left : Bool} {xs : List (List Nat)} {y : List Nat},
    search gs n left xs = .found y → Sol gs y
  | n, _, [], _, h => by cases n <;> cases h
  | 0, _, _ :: _, _, h => nomatch h
  | n + 1, left, x :: xs, y, h => by
    unfold search at h
    split at h
    · exact search_found h
    · exact search_found h
    · split at h
      · rename_i hf; cases h
        intro c hc; simpa using List.find?_eq_none.mp hf c hc
      · split at h
        · exact search_found h
        · dsimp only at h
          split at h
          · cases h
          · exact search_found h

open Cleap.Source (Ctx Ty Tm Env) in
/-- The search for a body, from zero. -/
def shareOf {Γ : Ctx} {c : Ty} (ρ : Env Γ) (e : Tm Γ c) : Shared :=
  let s := system (Cleap.Bridge.SumFibre.numIx ρ) 0 e
  search s.2 points false [List.replicate s.1 0]

open Cleap.Source (Ctx Ty Tm Env) in
/-- The numbers found, outermost binder first: a proposal. -/
def sharedPoint? {Γ : Ctx} {c : Ty} (ρ : Env Γ) (e : Tm Γ c) : Option (List Nat) :=
  match shareOf ρ e with
  | .found x => some x.reverse
  | _ => none

end Cleap.Bridge.LeastPoint
