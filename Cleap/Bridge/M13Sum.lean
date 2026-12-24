import Cleap.Bridge.AbsPropose
import Cleap.Bridge.M9Cases

/-!
# Cleap.Bridge.M13Sum: a sum of guards inside one case (step M13.2, a prototype)

doc/TASK-M13.md M13.2, M13.3; doc/reports/REPORT-M13.md. The rule `freeN` refutes a system by adding its guards up, each
multiplied by a number. It reads the guards alone. In a case of a tree (`M9Cases`) more is known: every solution that the
case covers is at least the case's point, in each unknown. Here a sum may use that.

**No rule and no table reads this module.** It is an experiment, and the library has no import of it.

* `sumOk`: the check. The guards added up say `A · y + K ≤ 0`. Where no `A i` is negative and every solution is at least
  `p`, that needs `A · p + K ≤ 0`; the check asks for the opposite. **So the multiplier of the bound on an unknown is the
  coefficient left over for it, `A i`, and the bound is the point's.** A certificate has a list of multipliers, one for
  each constraint in order, and nothing else: neither a bound nor a multiplier for one.
* `Bound`, `boundAt`: which of two points is read, the case's own or the one that raising reaches from it. Both are
  computed by the check from the tree above, and `boundAt_le` is why they are lower bounds.
* `Node`: a node of `M9Cases` or a sum; `Node.next_cover` is `Step.next_cover` with that leaf, and `nodesOk_sound`,
  `refutesSum_sound` follow from it as there.
* `searchSum`, `searchAfter`: a finder. It runs only where the search of the library is undecided (`searchAfter_old`).
-/

namespace Cleap.Bridge.M13Sum

open Cleap.Bridge.LeastPoint
open Cleap.Bridge.AbsCases (lin2 Proposer firstOk firstOk_spec admits)
open Cleap.Source (Ctx Ty Tm Val Env Total Derives)
open Cleap.Bridge.SumFibre (numIx)

/-! ## The arithmetic -/

/-- **The guards added up**, each with its multiplier: the coefficients and the constant. `lin2` and `admits` are those of the
rule `freeN`. None where the lists differ in length, a multiplier is negative, or a constraint isn't over `n` unknowns. A
constraint with multiplier `0` is left out. -/
def combine (n : Nat) : List Con → List Int → Option (List Int × Int)
  | [], [] => some (List.replicate n 0, 0)
  | c :: cs, l :: ls => match combine n cs ls with
    | none => none
    | some (A, K) =>
      if l = 0 then some (A, K)
      else if admits .le l && c.cs.length == n then some (lin2 l c.cs 1 A, l * c.k + K)
      else none
  | _, _ => none

/-- **The check of a sum above a point**: no coefficient left over is negative, and the sum is positive at the point. -/
def sumOk (gs : List Con) (p : List Nat) (ls : List Int) : Bool :=
  match combine p.length gs ls with
  | some (A, K) => nonneg A && decide (0 < dot A p + K)
  | none => false

theorem dot_lin2 {a : Int} : ∀ {cs A : List Int} {y : List Nat}, cs.length = A.length →
    dot (lin2 a cs 1 A) y = a * dot cs y + dot A y
  | [], [], _, _ => by show (0 : Int) = a * 0 + 0; omega
  | c :: cs, d :: A, [], _ => by show (0 : Int) = a * 0 + 0; omega
  | c :: cs, d :: A, y :: ys, h => by
    have ih := dot_lin2 (a := a) (y := ys) (Nat.succ.inj h)
    show (a * c + 1 * d) * (y : Int) + dot (lin2 a cs 1 A) ys = a * (c * y + dot cs ys) + (d * y + dot A ys)
    rw [ih, Int.add_mul, Int.mul_add, Int.mul_assoc, Int.one_mul]; omega

theorem dot_at_zeros : ∀ (A : List Int) (n : Nat), dot A (List.replicate n 0) = 0
  | [], _ => rfl
  | _ :: _, 0 => rfl
  | c :: A, n + 1 => by
    show c * ((0 : Nat) : Int) + dot A (List.replicate n 0) = 0
    rw [dot_at_zeros A n, Int.natCast_zero, Int.mul_zero]; rfl

theorem combine_length {n : Nat} : ∀ {gs : List Con} {ls A : List Int} {K : Int},
    combine n gs ls = some (A, K) → A.length = n
  | [], [], _, _, h => by cases h; exact List.length_replicate
  | [], _ :: _, _, _, h | _ :: _, [], _, _, h => nomatch h
  | c :: cs, l :: ls, A, K, h => by
    unfold combine at h
    split at h
    · cases h
    · rename_i A' K' hc
      have ih := combine_length hc
      split at h
      · cases h; exact ih
      · split at h
        · rename_i hg
          cases h
          have := eq_of_beq (Bool.and_eq_true_iff.mp hg).2
          unfold lin2; rw [List.length_zipWith, this, ih, Nat.min_self]
        · cases h

/-- **Where every constraint holds, so does their sum**, at fractions too: `y` over the common denominator `d`. -/
theorem combine_le {n : Nat} {y : List Nat} {d : Int} : ∀ {gs : List Con} {ls A : List Int} {K : Int},
    combine n gs ls = some (A, K) → (∀ c ∈ gs, dot c.cs y + d * c.k ≤ 0) → dot A y + d * K ≤ 0
  | [], [], _, _, h, _ => by cases h; rw [dot_zeros, Int.mul_zero]; omega
  | [], _ :: _, _, _, h, _ | _ :: _, [], _, _, h, _ => nomatch h
  | c :: cs, l :: ls, A, K, h, hy => by
    unfold combine at h
    split at h
    · cases h
    · rename_i A' K' hc
      have ih := combine_le hc fun d hd => hy d (.tail _ hd)
      split at h
      · cases h; exact ih
      · split at h
        · rename_i hg
          cases h
          have hg := Bool.and_eq_true_iff.mp hg
          rw [dot_lin2 ((eq_of_beq hg.2).trans (combine_length hc).symm)]
          have h1 : l * (dot c.cs y + d * c.k) ≤ 0 :=
            Int.mul_nonpos_of_nonneg_of_nonpos (of_decide_eq_true hg.1) (hy c (.head _))
          rw [Int.mul_add, Int.mul_left_comm] at h1
          rw [Int.mul_add]; omega
        · cases h

/-- **Soundness**: where the check accepts, no solution is above the point. -/
theorem sumOk_sound {gs : List Con} {p y : List Nat} {ls : List Int} (h : sumOk gs p ls = true) (hy : Sol gs y) :
    ¬ LE p y := fun hl => by
  unfold sumOk at h
  split at h
  · rename_i A K hc
    have h := Bool.and_eq_true_iff.mp h
    have h1 := combine_le (d := 1) hc fun c hc => by rw [Int.one_mul]; exact of_decide_eq_true (hy c hc)
    rw [Int.one_mul] at h1
    have h2 := dot_mono h.1 hl
    have h3 : 0 < dot A p + K := of_decide_eq_true h.2
    omega
  · cases h

/-- **What no sum of the guards alone can refute** (M13.2): a system with a solution in fractions, `y` over the common
denominator `d`. -/
theorem no_sum_of_fraction {gs : List Con} {n : Nat} {y : List Nat} {d : Int} (hd : 0 < d)
    (hy : ∀ c ∈ gs, dot c.cs y + d * c.k ≤ 0) (hl : y.length = n) (ls : List Int) :
    sumOk gs (List.replicate n 0) ls = false := by
  cases h : sumOk gs (List.replicate n 0) ls with
  | false => rfl
  | true =>
    exfalso
    unfold sumOk at h
    split at h
    · rename_i A K hc
      have h := Bool.and_eq_true_iff.mp h
      have h1 := combine_le hc hy
      have h4 := dot_mono h.1 (hl ▸ LE.zeros y : LE (List.replicate n 0) y)
      have h3 : 0 < dot A (List.replicate n 0) + K := of_decide_eq_true h.2
      have h5 : dot A (List.replicate n 0) = 0 := dot_at_zeros A n
      have h6 : 0 < d * K := Int.mul_pos hd (by omega)
      omega
    · cases h

/-- **More is known further up**: a sum that refutes above a point refutes above every point over it. -/
theorem sumOk_mono {gs : List Con} {p q : List Nat} {ls : List Int} (hl : LE p q) (h : sumOk gs p ls = true) :
    sumOk gs q ls = true := by
  unfold sumOk at h ⊢
  rw [← hl.length]
  split at h
  · have h := Bool.and_eq_true_iff.mp h
    have h2 := dot_mono h.1 hl
    have h3 := of_decide_eq_true h.2
    exact Bool.and_eq_true_iff.mpr ⟨h.1, decide_eq_true (by omega)⟩
  · cases h

/-! ## The nodes -/

/-- Which lower bounds a sum reads: the point where the case began, or the one that raising reaches from there. -/
inductive Bound where
  | start
  | raised
  deriving DecidableEq, Repr

/-- **The bounds, computed from the point**: raising what must rise to its end, or where it has no end, a few rounds of it. -/
def boundAt (gs : List Con) (x : List Nat) : Bound → List Nat
  | .start => x
  | .raised => match solve (inClass gs) fuel x with
    | .least y => y
    | _ => Cleap.Bridge.Diff.rounds gs Cleap.Bridge.Diff.roundsDone x

theorem boundAt_raised (gs : List Con) (x : List Nat) : boundAt gs x .raised =
    match solve (inClass gs) fuel x with
    | .least y => y
    | _ => Cleap.Bridge.Diff.rounds gs Cleap.Bridge.Diff.roundsDone x := rfl

/-- **They are lower bounds** of every solution that the case covers. -/
theorem boundAt_le {gs : List Con} {x y : List Nat} (hy : Sol gs y) (hl : LE x y) : ∀ b, LE (boundAt gs x b) y
  | .start => hl
  | .raised => by
    rw [boundAt_raised]
    split
    · rename_i hs
      exact (solve_spec (inClass_ok _) (inClass_sol hy) hl).2 _ hs
    · exact Cleap.Bridge.Diff.rounds_le hy hl

/-- **A node of a tree with sums**: one of `M9Cases`, or a leaf refuted by a sum of the guards above the case's bounds. -/
inductive Node where
  | step (s : Step)
  | sum (bound : Bound) (multipliers : List Int)
  deriving DecidableEq, Repr

/-- What a node leaves to refute. -/
def Node.next (gs : List Con) (x : List Nat) : Node → Option (List (List Nat))
  | .step s => s.next gs x
  | .sum b ls => if sumOk gs (boundAt gs x b) ls then some [] else none

theorem next_sum (gs : List Con) (x : List Nat) (b : Bound) (ls : List Int) : (Node.sum b ls).next gs x =
    if sumOk gs (boundAt gs x b) ls then some [] else none := rfl

/-- **One node**: a solution above the point is above one of the points left (`Step.next_cover` with the new leaf). -/
theorem Node.next_cover {gs : List Con} {x y : List Nat} (hn : ∀ c ∈ gs, c.cs.length = y.length) (hy : Sol gs y)
    (hl : LE x y) : ∀ {s : Node} {ys : List (List Nat)}, s.next gs x = some ys → ∃ z ∈ ys, LE z y
  | .step _, _, h => Step.next_cover hn hy hl h
  | .sum b ls, ys, h => by
    rw [next_sum] at h
    split at h
    · rename_i hs
      exact absurd (boundAt_le hy hl b) (sumOk_sound hs hy)
    · cases h

/-- The check of a tree: one node for each point, in order. -/
def nodesOk (gs : List Con) : List Node → List (List Nat) → Bool
  | [], [] => true
  | s :: ss, x :: xs => match s.next gs x with
    | some ys => nodesOk gs ss (ys ++ xs)
    | none => false
  | _, _ => false

theorem nodesOk_sound {gs : List Con} {y : List Nat} (hn : ∀ c ∈ gs, c.cs.length = y.length) (hy : Sol gs y) :
    ∀ {ss : List Node} {xs : List (List Nat)}, nodesOk gs ss xs = true → ∀ x ∈ xs, ¬ LE x y
  | [], [], _, _, hx => nomatch hx
  | [], _ :: _, h, _, _ | _ :: _, [], h, _, _ => nomatch h
  | s :: ss, x :: xs, h, z, hz => by
    unfold nodesOk at h
    split at h
    · rename_i ys hs
      have ih := nodesOk_sound hn hy h
      cases hz with
      | head =>
        intro hl
        obtain ⟨w, hw, hle⟩ := s.next_cover hn hy hl hs
        exact ih w (List.mem_append_left _ hw) hle
      | tail _ hz => exact ih z (List.mem_append_right _ hz)
    · cases h

/-- **The trees of the library are trees here**, checked the same. -/
theorem nodesOk_steps {gs : List Con} : ∀ {ss : List Step} {xs : List (List Nat)},
    nodesOk gs (ss.map .step) xs = casesOk gs ss xs
  | [], [] | [], _ :: _ | _ :: _, [] => rfl
  | s :: ss, x :: xs => by
    show (match s.next gs x with | some ys => nodesOk gs (ss.map .step) (ys ++ xs) | none => false) = casesOk gs (s :: ss) (x :: xs)
    unfold casesOk
    cases s.next gs x with
    | none => rfl
    | some ys => exact nodesOk_steps

/-- **A refutation of a system of `n` unknowns**: a tree accepted from zero. -/
def refutesSum (n : Nat) (gs : List Con) (ss : List Node) : Bool := nodesOk gs ss [List.replicate n 0]

theorem refutesSum_sound {n : Nat} {gs : List Con} {ss : List Node} (h : refutesSum n gs ss = true) {y : List Nat}
    (hl : y.length = n) (hn : ∀ c ∈ gs, c.cs.length = n) : ¬ Sol gs y := fun hy =>
  nodesOk_sound (fun c hc => (hn c hc).trans hl.symm) hy h _ (.head _) (hl ▸ LE.zeros y)

/-! ## The guards of a term -/

/-- **An accepted tree excludes every value**, for any proposer of trees. -/
theorem sumTree_excl {Γ : Ctx} {c : Ty} {ρ : Env Γ} {e : Tm Γ c} {ss : List Node}
    (h : refutesSum (system (numIx ρ) 0 e).1 (system (numIx ρ) 0 e).2 ss = true) : Cleap.Bridge.AbsRules.Excl ρ e := by
  intro v hv hd
  obtain ⟨y, hl, hy⟩ := system_sol (Under.zero ρ) hv hd
  exact refutesSum_sound h hl system_length hy

/-- **With the equation of a requested value beside the guards it excludes that value.** -/
theorem valueSumTree_excl {Γ : Ctx} {c : Ty} {ρ : Env Γ} {e : Tm Γ c} {v : Val c} {ss : List Node}
    (h : refutesSum (valueSystem ρ e v).1 (valueSystem ρ e v).2 ss = true) (hv : Total v) : ¬ Derives ρ e v := fun hd => by
  obtain ⟨y, hl, hy⟩ := valueSystem_sol hv hd
  exact refutesSum_sound h hl valueSystem_length hy

/-! ## A finder -/

/-- The constraints as the proposers of `freeN` read them, **with the bounds already put in**: written with what each unknown
is above its bound, the constants are the values at the bounds, and what is left is a natural number again. -/
def rowsAt (gs : List Con) (p : List Nat) : List Cleap.Bridge.AbsCases.Row := gs.map fun c => ⟨c.cs, some (dot c.cs p + c.k), .le⟩

/-- The first proposal that the check accepts, above the given bounds. -/
def sumAt? (P : Proposer) (gs : List Con) (x : List Nat) (b : Bound) : Option Node :=
  let p := boundAt gs x b
  (firstOk (sumOk gs p) (P p.length (rowsAt gs p))).map (.sum b)

/-- With the case's own point, else with the one reached. -/
def sum? (P : Proposer) (gs : List Con) (x : List Nat) : Option Node := (sumAt? P gs x .start).or (sumAt? P gs x .raised)

theorem sumAt?_next {P : Proposer} {gs : List Con} {x : List Nat} {b : Bound} {s : Node} (h : sumAt? P gs x b = some s) :
    s.next gs x = some [] := by
  obtain ⟨ls, hl, rfl⟩ := Option.map_eq_some_iff.mp h
  exact ite_eq_left (firstOk_spec hl)

theorem sum?_next {P : Proposer} {gs : List Con} {x : List Nat} {s : Node} (h : sum? P gs x = some s) :
    s.next gs x = some [] := by
  unfold sum? at h
  cases h1 : sumAt? P gs x .start with
  | some s' => rw [h1] at h; cases h; exact sumAt?_next h1
  | none => rw [h1] at h; exact sumAt?_next h

/-- How a search with sums ends. -/
inductive Summed where
  | found (x : List Nat)
  | refuted (nodes : List Node)
  | undecided (why : Open) (left : Nat)
  deriving DecidableEq, Repr

/-- A node before the rest. -/
def Summed.node (s : Node) : Summed → Summed
  | .refuted ss => .refuted (s :: ss)
  | r => r

/-- A case left open before the rest. -/
def Summed.stuck (w : Open) : Summed → Summed
  | .found x => .found x
  | .refuted _ => .undecided w 1
  | .undecided _ k => .undecided w (k + 1)

/-- What one point gives: `look`, and where that leaves the case open, a sum; with `early`, a sum before the case is shared
out too, so that its cases take none of the budget. -/
def lookSum (P : Proposer) (early : Bool) (gs : List Con) (x : List Nat) : Look ⊕ Node :=
  match look gs x with
  | .stuck w st => match sum? P gs x with
    | some s => .inr s
    | none => .inl (.stuck w st)
  | .step s (y :: ys) => match (if early then sum? P gs x else none) with
    | some s' => .inr s'
    | none => .inl (.step s (y :: ys))
  | l => .inl l

/-- **The search with sums**, the first point first, with a budget of points. -/
def searchSum (P : Proposer) (early : Bool) (gs : List Con) : Nat → List (List Nat) → Summed
  | _, [] => .refuted []
  | 0, _ :: xs => .undecided .spent (xs.length + 1)
  | k + 1, x :: xs => match lookSum P early gs x with
    | .inl (.found y) => .found y
    | .inl (.step s ys) => (searchSum P early gs k (ys ++ xs)).node (.step s)
    | .inl (.stuck w _) => (searchSum P early gs k xs).stuck w
    | .inr s => (searchSum P early gs k xs).node s

theorem lookSum_inl {P : Proposer} {early : Bool} {gs : List Con} {x : List Nat} {l : Look}
    (h : lookSum P early gs x = .inl l) : look gs x = l := by
  unfold lookSum at h
  split at h
  · split at h <;> cases h
    assumption
  · split at h <;> cases h
    assumption
  · cases h; rfl

theorem lookSum_inr {P : Proposer} {early : Bool} {gs : List Con} {x : List Nat} {s : Node}
    (h : lookSum P early gs x = .inr s) : s.next gs x = some [] := by
  unfold lookSum at h
  split at h
  · split at h <;> cases h
    rename_i hs; exact sum?_next hs
  · split at h <;> cases h
    rename_i hs
    split at hs
    · exact sum?_next hs
    · cases hs
  · cases h

/-- **What is found satisfies every constraint.** -/
theorem searchSum_found {P : Proposer} {early : Bool} {gs : List Con} : ∀ {k : Nat} {xs : List (List Nat)} {y : List Nat},
    searchSum P early gs k xs = .found y → Sol gs y
  | 0, [], _, h | _ + 1, [], _, h | 0, _ :: _, _, h => nomatch h
  | k + 1, x :: xs, y, h => by
    unfold searchSum at h
    split at h
    · rename_i hf; cases h; exact look_found (lookSum_inl hf)
    · rename_i s ys _
      cases hr : searchSum P early gs k (ys ++ xs) <;> rw [hr] at h <;> cases h
      exact searchSum_found hr
    · cases hr : searchSum P early gs k xs <;> rw [hr] at h <;> cases h
      exact searchSum_found hr
    · cases hr : searchSum P early gs k xs <;> rw [hr] at h <;> cases h
      exact searchSum_found hr

/-- **A refutation that is found checks**, whatever the proposer. -/
theorem searchSum_refuted {P : Proposer} {early : Bool} {gs : List Con} : ∀ {k : Nat} {xs : List (List Nat)} {ss : List Node},
    searchSum P early gs k xs = .refuted ss → nodesOk gs ss xs = true
  | 0, [], _, h | _ + 1, [], _, h => by cases h; rfl
  | 0, _ :: _, _, h => nomatch h
  | k + 1, x :: xs, ss, h => by
    unfold searchSum at h
    split at h
    · cases h
    · rename_i s ys hs
      cases hr : searchSum P early gs k (ys ++ xs) <;> rw [hr] at h <;> cases h
      unfold nodesOk
      rw [show Node.next gs x (.step s) = some ys from look_step (lookSum_inl hs)]
      exact searchSum_refuted hr
    · cases hr : searchSum P early gs k xs <;> rw [hr] at h <;> cases h
    · rename_i s hs
      cases hr : searchSum P early gs k xs <;> rw [hr] at h <;> cases h
      unfold nodesOk
      rw [lookSum_inr hs]
      exact searchSum_refuted hr

/-- **After the library's own search, and only where that is undecided** (M13.3). -/
def searchAfter (P : Proposer) (early : Bool) (k n : Nat) (gs : List Con) : Summed :=
  match searchFrom n gs with
  | .found x => .found x
  | .refuted ss => .refuted (ss.map .step)
  | .undecided w l => match searchSum P early gs k [List.replicate n 0] with
    | .undecided _ _ => .undecided w l
    | r => r

/-- An outcome of the library's search as one here. -/
def Summed.ofShared : Shared → Summed
  | .found x => .found x
  | .refuted ss => .refuted (ss.map .step)
  | .undecided w l => .undecided w l

/-- **No earlier answer changes**: the same numbers and the same tree. -/
theorem searchAfter_old {P : Proposer} {early : Bool} {k n : Nat} {gs : List Con}
    (h : ∀ w l, searchFrom n gs ≠ .undecided w l) : searchAfter P early k n gs = .ofShared (searchFrom n gs) := by
  unfold searchAfter
  cases hs : searchFrom n gs with
  | undecided w l => exact absurd hs (h w l)
  | _ => rfl

theorem searchAfter_found {P : Proposer} {early : Bool} {k n : Nat} {gs : List Con} {y : List Nat}
    (h : searchAfter P early k n gs = .found y) : Sol gs y := by
  unfold searchAfter at h
  split at h
  · rename_i hs; cases h; exact searchLast_found hs
  · cases h
  · split at h
    · cases h
    · exact searchSum_found h

/-- **Every "no" is a tree that checks.** -/
theorem searchAfter_refuted {P : Proposer} {early : Bool} {k n : Nat} {gs : List Con} {ss : List Node}
    (h : searchAfter P early k n gs = .refuted ss) : refutesSum n gs ss = true := by
  unfold searchAfter at h
  split at h
  · cases h
  · rename_i hs; cases h
    exact nodesOk_steps.trans (search_refuted (searchLast_refuted.mp hs))
  · split at h
    · cases h
    · exact searchSum_refuted h

end Cleap.Bridge.M13Sum
