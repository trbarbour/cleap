import Cleap.Bridge.M7Fixed
import Cleap.Category
library_module bridge

/-!
# Cleap.Bridge.M8Diff: systems of differences (steps M8.2, M8.4)

doc/TASK-M8.md D3 to D7, H2, H4. Constraints `x + k ≤ y`, `k ≤ y`, `x + k ≤ 0` and `k ≤ 0` are the edges of
a graph over the private numbers and one vertex for zero: `y ≥ x + k`. Such a system has a solution, or a
closed walk of positive weight. Either is small, and checked without repeating the search.

* `edge?`, `edge?_iff`: the edge of a constraint, with the same meaning both ways. A constraint that is no
  difference (`a + b ≤ c`, `2a ≤ b`) gives none.
* `edges`, `edges_hold`: the graph of a system, with an edge of weight zero from zero to each private number.
* `walk?`, `cycleOk`, `cycle_refutes`: the certificate, a vertex and the numbers of the edges, each going back
  from where the last one ended. The edges are built from the guards by the check, not by the certificate.
* `raise`, `states`: synchronous rounds from zero. `state_le`: every state is below every solution;
  `point_least`: the point returned is the least solution.
* `cycleOf?`, `cycleOf?_isSome` (H4): where the state after as many rounds as vertices still breaks an edge,
  the edges that last raised each vertex contain a closed walk of positive weight, and it is found. So the
  number of rounds is no budget: the search ends with a solution or a cycle (`diff_decides`).
-/

namespace Cleap.Bridge.Diff

open Cleap.Bridge.LeastPoint (Con Sol dot at0)

/-! ## Edges -/

/-- **Where an edge comes from** (step M9, D7, D8), so that a message can tell: a guard, by its number from 1;
the equation of a requested value; a private number being at least zero; or a lower bound reached before, in one
case of a refutation by cases. -/
inductive Origin where
  | guard (number : Nat)
  | value
  | natural
  | bound
  deriving DecidableEq, Repr

/-- The origin of a constraint: guards are numbered from 1, and 0 stands for the value's equation. -/
def Origin.ofCon : Nat → Origin
  | 0 => .value
  | g + 1 => .guard (g + 1)

/-- **An edge** `dst ≥ src + w`, with its origin. Vertex 0 is the number zero, vertex `i + 1` the private number
at position `i`, from the innermost binder. -/
structure Edge where
  origin : Origin
  dst : Nat
  src : Nat
  w : Int
  deriving DecidableEq, Repr

def Edge.holds (v : Nat → Int) (e : Edge) : Prop := v e.src + e.w ≤ v e.dst

/-- The vertices with coefficient 1 and -1 in a list whose first position is vertex `i`; vertex 0 where there
is none. Nothing where another coefficient occurs, or one of these twice. -/
def ends : Nat → List Int → Option (Nat × Nat)
  | _, [] => some (0, 0)
  | i, c :: cs =>
    match ends (i + 1) cs with
    | none => none
    | some (p, q) =>
      if c = 0 then some (p, q)
      else if c = 1 ∧ p = 0 then some (i, q)
      else if c = -1 ∧ q = 0 then some (p, i)
      else none

/-- **The edge of a constraint** `Σ c · x + k ≤ 0`, where it is a difference (D3). -/
def edge? (c : Con) : Option Edge := (ends 1 c.cs).map fun p => ⟨.ofCon c.guard, p.2, p.1, c.k⟩

/-- The number at a vertex: zero, or a private number. -/
def num (x : List Nat) : Nat → Int
  | 0 => 0
  | i + 1 => at0 x i

/-- The number at a vertex, where the list starts at vertex `i`. -/
def numFrom (i : Nat) (x : List Nat) (j : Nat) : Int := if j = 0 then 0 else at0 x (j - i)

theorem ends_spec : ∀ {cs : List Int} {i p q : Nat} {x : List Nat}, 0 < i → cs.length = x.length →
    ends i cs = some (p, q) → (p = 0 ∨ i ≤ p ∧ p < i + cs.length) ∧ (q = 0 ∨ i ≤ q ∧ q < i + cs.length) ∧
      dot cs x = numFrom i x p - numFrom i x q
  | [], i, p, q, x, _, _, h => by cases h; exact ⟨.inl rfl, .inl rfl, by simp [dot, numFrom]⟩
  | c :: cs, i, p, q, x :: xs, hi, hl, h => by
    unfold ends at h
    split at h
    · cases h
    · rename_i p' q' he
      obtain ⟨hp, hq, hd⟩ := ends_spec (x := xs) (Nat.succ_pos i) (Nat.succ.inj hl) he
      have shift : ∀ j, (j = 0 ∨ i + 1 ≤ j ∧ j < i + 1 + cs.length) → numFrom (i + 1) xs j = numFrom i (x :: xs) j := by
        intro j hj
        unfold numFrom
        by_cases h0 : j = 0
        · rw [ite_eq_left h0, ite_eq_left h0]
        · rw [ite_eq_right h0, ite_eq_right h0]
          obtain ⟨m, rfl⟩ : ∃ m, j = i + 1 + m := by
            rcases hj with hj | hj
            · exact absurd hj h0
            · exact ⟨j - (i + 1), (Nat.add_sub_of_le hj.1).symm⟩
          rw [Nat.add_sub_cancel_left, show i + 1 + m - i = m + 1 by omega]; rfl
      have here : numFrom i (x :: xs) i = x := by
        unfold numFrom; rw [ite_eq_right (by omega), Nat.sub_self]; rfl
      have zero : numFrom i (x :: xs) 0 = 0 := ite_eq_left rfl
      rw [shift p' hp, shift q' hq] at hd
      have wide : ∀ j, (j = 0 ∨ i + 1 ≤ j ∧ j < i + 1 + cs.length) → (j = 0 ∨ i ≤ j ∧ j < i + (c :: cs).length) := by
        intro j hj
        rcases hj with hj | hj
        · exact .inl hj
        · refine .inr ⟨by omega, ?_⟩
          rw [List.length_cons]; omega
      have self : i = 0 ∨ i ≤ i ∧ i < i + (c :: cs).length :=
        .inr ⟨Nat.le_refl i, by rw [List.length_cons]; omega⟩
      simp only [dot, hd]
      split at h
      · rename_i hc; cases h
        refine ⟨wide _ hp, wide _ hq, ?_⟩
        rw [hc]; omega
      · split at h
        · rename_i hc; cases h
          obtain ⟨rfl, rfl⟩ := hc
          refine ⟨self, wide _ hq, ?_⟩
          rw [here, zero]; omega
        · split at h
          · rename_i hc; cases h
            obtain ⟨rfl, rfl⟩ := hc
            refine ⟨wide _ hp, self, ?_⟩
            rw [here, zero]; omega
          · cases h

theorem numFrom_one (x : List Nat) (j : Nat) : numFrom 1 x j = num x j := by
  cases j <;> rfl

/-- **H2, one constraint**: the edge says what the constraint says, both ways. -/
theorem edge?_iff {c : Con} {e : Edge} {x : List Nat} (h : edge? c = some e) (hl : c.cs.length = x.length) :
    c.holds x = true ↔ e.holds (num x) := by
  obtain ⟨⟨p, q⟩, hp, rfl⟩ := Option.map_eq_some_iff.mp h
  have hd := (ends_spec (x := x) Nat.one_pos hl hp).2.2
  rw [numFrom_one, numFrom_one] at hd
  simp only [Con.holds, Edge.holds, decide_eq_true_eq, hd]
  constructor <;> intro _ <;> omega

/-- **The edges of a system** over `n` private numbers: those of the constraints that are differences, then
"at least zero" for each number. -/
def edges (n : Nat) (gs : List Con) : List Edge :=
  gs.filterMap edge? ++ (List.range n).map fun i => ⟨.natural, i + 1, 0, 0⟩

/-- Every end of an edge is a vertex. -/
def WF (n : Nat) (g : List Edge) : Prop := ∀ e ∈ g, e.dst < n + 1 ∧ e.src < n + 1

theorem edges_wf {n : Nat} {gs : List Con} (hl : ∀ c ∈ gs, c.cs.length = n) : WF n (edges n gs) := by
  intro e he
  rcases List.mem_append.mp he with he | he
  · obtain ⟨c, hc, he⟩ := List.mem_filterMap.mp he
    obtain ⟨⟨p, q⟩, hp, rfl⟩ := Option.map_eq_some_iff.mp he
    have hs := ends_spec (x := List.replicate c.cs.length 0) Nat.one_pos List.length_replicate.symm hp
    have hn := hl c hc
    obtain ⟨h1, h2, -⟩ := hs
    show q < n + 1 ∧ p < n + 1
    constructor
    · rcases h2 with h2 | h2 <;> omega
    · rcases h1 with h1 | h1 <;> omega
  · obtain ⟨i, hi, rfl⟩ := List.mem_map.mp he
    have hi := List.mem_range.mp hi
    exact ⟨Nat.succ_lt_succ hi, Nat.succ_pos n⟩

/-- **H2, a system**: a solution satisfies every edge. -/
theorem edges_hold {n : Nat} {gs : List Con} {x : List Nat} (hl : ∀ c ∈ gs, c.cs.length = x.length)
    (h : Sol gs x) : ∀ e ∈ edges n gs, e.holds (num x) := by
  intro e he
  rcases List.mem_append.mp he with he | he
  · obtain ⟨c, hc, he⟩ := List.mem_filterMap.mp he
    exact (edge?_iff he (hl c hc)).mp (h c hc)
  · obtain ⟨i, _, rfl⟩ := List.mem_map.mp he
    show (0 : Int) + 0 ≤ (at0 x i : Int)
    omega

/-- **H2, the other way**: where every constraint is a difference, the edges give a solution. -/
theorem sol_of_edges {n : Nat} {gs : List Con} {x : List Nat} (hl : ∀ c ∈ gs, c.cs.length = x.length)
    (hd : ∀ c ∈ gs, (edge? c).isSome = true) (h : ∀ e ∈ edges n gs, e.holds (num x)) : Sol gs x := by
  intro c hc
  obtain ⟨e, he⟩ := Option.isSome_iff_exists.mp (hd c hc)
  exact (edge?_iff he (hl c hc)).mpr (h e (List.mem_append_left _ (List.mem_filterMap.mpr ⟨c, hc, he⟩)))

/-! ## The certificate -/

/-- **A walk back** from vertex `b` along the edges numbered in the list, each ending where the last began: the
vertex reached and the sum of the weights. It reads as a chain, `b ≥ … ≥ a + w`. -/
def walk? (g : List Edge) : Nat → List Nat → Option (Nat × Int)
  | b, [] => some (b, 0)
  | b, i :: is =>
    match g[i]? with
    | none => none
    | some e => if e.dst = b then (walk? g e.src is).map fun p => (p.1, e.w + p.2) else none

theorem walk_le {g : List Edge} {v : Nat → Int} (h : ∀ e ∈ g, e.holds v) :
    ∀ {is : List Nat} {a b : Nat} {w : Int}, walk? g b is = some (a, w) → v a + w ≤ v b
  | [], a, b, w, e => by cases e; omega
  | i :: is, a, b, w, e => by
    simp only [walk?] at e
    split at e
    · cases e
    · rename_i d hd
      split at e
      · rename_i hs
        obtain ⟨⟨a', w'⟩, hw, he⟩ := Option.map_eq_some_iff.mp e
        cases he
        have h1 : v a' + w' ≤ v d.src := walk_le h hw
        have h2 := h d (List.mem_of_getElem? hd)
        unfold Edge.holds at h2
        rw [hs] at h2
        show v a' + (d.w + w') ≤ v b
        omega
      · cases e

/-- **The check of a certificate** (D4): the walk closes, with positive weight. -/
def cycleOk (g : List Edge) (b : Nat) (is : List Nat) : Bool :=
  match walk? g b is with
  | some (a, w) => decide (a = b ∧ 0 < w)
  | none => false

theorem cycleOk_iff {g : List Edge} {b : Nat} {is : List Nat} :
    cycleOk g b is = true ↔ ∃ w, walk? g b is = some (b, w) ∧ 0 < w := by
  unfold cycleOk
  constructor
  · intro h
    split at h
    · rename_i a w hw
      obtain ⟨rfl, h0⟩ := of_decide_eq_true h
      exact ⟨w, hw, h0⟩
    · cases h
  · rintro ⟨w, hw, h0⟩
    rw [hw]; exact decide_eq_true ⟨rfl, h0⟩

/-- **A closed walk of positive weight leaves no valuation.** -/
theorem cycle_refutes {g : List Edge} {b : Nat} {is : List Nat} (h : cycleOk g b is = true) (v : Nat → Int) :
    ¬ ∀ e ∈ g, e.holds v := fun hv => by
  obtain ⟨w, hw, h0⟩ := cycleOk_iff.mp h
  have := walk_le hv hw
  omega

theorem walk_append {g : List Edge} : ∀ (is js : List Nat) (b : Nat),
    walk? g b (is ++ js) = (walk? g b is).bind fun p => (walk? g p.1 js).map fun q => (q.1, p.2 + q.2)
  | [], js, b => by
    simp only [List.nil_append, walk?, Option.bind_some]
    cases walk? g b js with
    | none => rfl
    | some q => simp only [Option.map_some, Int.zero_add]
  | i :: is, js, b => by
    simp only [List.cons_append, walk?]
    cases g[i]? with
    | none => rfl
    | some e =>
      simp only
      split
      · rw [walk_append is js e.src]
        cases walk? g e.src is with
        | none => rfl
        | some p =>
          simp only [Option.bind_some, Option.map_some]
          cases walk? g p.1 js with
          | none => rfl
          | some q => simp only [Option.map_some, Int.add_assoc]
      · rfl

/-! ## The rounds -/

def look (d : List Int) (x : Nat) : Int := d[x]?.getD 0

/-- The number that the edges into `x` ask for, at least the one it has. -/
def best (d : List Int) (x : Nat) : List Edge → Int
  | [] => look d x
  | e :: g => if e.dst = x then max (look d e.src + e.w) (best d x g) else best d x g

theorem le_best (d : List Int) (x : Nat) : ∀ g : List Edge, look d x ≤ best d x g
  | [] => Int.le_refl _
  | e :: g => by
    have := le_best d x g
    unfold best; split <;> omega

theorem edge_le_best {d : List Int} {x : Nat} : ∀ {g : List Edge} {e : Edge}, e ∈ g → e.dst = x →
    look d e.src + e.w ≤ best d x g
  | f :: g, e, h, hx => by
    unfold best
    cases h with
    | head => rw [ite_eq_left hx]; omega
    | tail _ h =>
      have := edge_le_best (d := d) h hx
      split <;> omega

theorem best_cases (d : List Int) (x : Nat) : ∀ g : List Edge, best d x g = look d x ∨
    ∃ e ∈ g, e.dst = x ∧ look d e.src + e.w = best d x g
  | [] => .inl rfl
  | f :: g => by
    unfold best
    split
    · rename_i hf
      by_cases h : best d x g ≤ look d f.src + f.w
      · exact .inr ⟨f, .head _, hf, (Int.max_eq_left h).symm⟩
      · rw [Int.max_eq_right (by omega)]
        rcases best_cases d x g with h1 | ⟨e, he, h1, h2⟩
        · exact .inl h1
        · exact .inr ⟨e, .tail _ he, h1, h2⟩
    · rcases best_cases d x g with h1 | ⟨e, he, h1, h2⟩
      · exact .inl h1
      · exact .inr ⟨e, .tail _ he, h1, h2⟩

/-- **One synchronous round.** -/
def raise (g : List Edge) (d : List Int) : List Int := (List.range d.length).map fun x => best d x g

/-- **The state after `k` rounds** from zero, over `n` private numbers. -/
def state (g : List Edge) (n : Nat) : Nat → List Int
  | 0 => List.replicate (n + 1) 0
  | k + 1 => raise g (state g n k)

/-- The states after `k` rounds, the last first. -/
def states (g : List Edge) (n : Nat) : Nat → List (List Int)
  | 0 => [List.replicate (n + 1) 0]
  | k + 1 =>
    match states g n k with
    | d :: ds => raise g d :: d :: ds
    | [] => []

theorem states_eq (g : List Edge) (n : Nat) : ∀ k, ∃ ds, states g n k = state g n k :: ds ∧
    (∀ j, k = j + 1 → ds = states g n j)
  | 0 => ⟨[], rfl, nofun⟩
  | k + 1 => by
    obtain ⟨ds, h, -⟩ := states_eq g n k
    refine ⟨state g n k :: ds, by simp only [states, h, state], fun j hj => ?_⟩
    cases hj; exact h.symm

theorem states_succ (g : List Edge) (n k : Nat) :
    states g n (k + 1) = state g n (k + 1) :: states g n k := by
  obtain ⟨ds, h, h1⟩ := states_eq g n (k + 1)
  rw [h, h1 k rfl]

theorem state_length (g : List Edge) (n : Nat) : ∀ k, (state g n k).length = n + 1
  | 0 => List.length_replicate
  | k + 1 => by rw [state, raise, List.length_map, List.length_range]; exact state_length g n k

theorem look_state_succ (g : List Edge) {n k x : Nat} (hx : x < n + 1) :
    look (state g n (k + 1)) x = best (state g n k) x g := by
  have : (state g n (k + 1))[x]? = some (best (state g n k) x g) := by
    show ((List.range (state g n k).length).map _)[x]? = _
    rw [List.getElem?_map, state_length, List.getElem?_range hx]; rfl
  unfold look; rw [this]; rfl

theorem look_state_zero (g : List Edge) (n x : Nat) : look (state g n 0) x = 0 := by
  unfold look state
  rw [List.getElem?_replicate]
  split <;> rfl

theorem state_mono (g : List Edge) {n x : Nat} (hx : x < n + 1) :
    ∀ {j k : Nat}, j ≤ k → look (state g n j) x ≤ look (state g n k) x
  | j, 0, h => by cases h; exact Int.le_refl _
  | j, k + 1, h => by
    rcases Nat.lt_or_ge j (k + 1) with h1 | h1
    · have h2 := state_mono g hx (Nat.le_of_lt_succ h1)
      have h3 := le_best (state g n k) x g
      rw [look_state_succ g hx]; omega
    · rw [Nat.le_antisymm h h1]; exact Int.le_refl _

/-- **Every state is below every solution** that is at least zero. -/
theorem state_le {g : List Edge} {n : Nat} (hg : WF n g) {v : Nat → Int} (hv : ∀ e ∈ g, e.holds v)
    (h0 : ∀ x, 0 ≤ v x) : ∀ (k : Nat) {x : Nat}, x < n + 1 → look (state g n k) x ≤ v x
  | 0, x, _ => by rw [look_state_zero]; exact h0 x
  | k + 1, x, hx => by
    rw [look_state_succ g hx]
    rcases best_cases (state g n k) x g with h | ⟨e, he, hd, h⟩
    · rw [h]; exact state_le hg hv h0 k hx
    · rw [← h]
      have h1 := state_le hg hv h0 k (hg e he).2
      have h2 := hv e he
      unfold Edge.holds at h2
      rw [hd] at h2; omega

/-! ## The finder, and why it can't run out (H4) -/

/-- The walk back along the edges that last raised each vertex: from the state after `k` rounds, one edge for
each round. -/
def trace (g : List Edge) : List (List Int) → Nat → List Nat
  | d' :: d :: ds, x =>
    match g.findIdx? fun e => decide (e.dst = x ∧ look d e.src + e.w = look d' x) with
    | some i => i :: trace g (d :: ds) ((g[i]?.map Edge.src).getD 0)
    | none => []
  | _, _ => []

theorem trace_cons (g : List Edge) (d' d : List Int) (ds : List (List Int)) (x : Nat) :
    trace g (d' :: d :: ds) x =
      match g.findIdx? fun e => decide (e.dst = x ∧ look d e.src + e.w = look d' x) with
      | some i => i :: trace g (d :: ds) ((g[i]?.map Edge.src).getD 0)
      | none => [] := by rw [trace]

theorem findIdx?_some {α : Type} {p : α → Bool} : ∀ {l : List α} {i : Nat}, l.findIdx? p = some i →
    ∃ a, l[i]? = some a ∧ p a = true
  | [], _, h => nomatch h
  | a :: l, i, h => by
    rw [List.findIdx?_cons] at h
    split at h
    · rename_i ha; cases h; exact ⟨a, rfl, ha⟩
    · obtain ⟨j, hj, rfl⟩ := Option.map_eq_some_iff.mp h
      exact findIdx?_some (l := l) hj

/-- A prefix in two parts. -/
theorem take_split {α : Type} : ∀ {i j : Nat} (l : List α), i ≤ j → l.take j = l.take i ++ (l.drop i).take (j - i)
  | 0, _, _, _ => rfl
  | i + 1, j + 1, [], _ => by rw [List.drop_nil, List.take_nil, List.take_nil, List.take_nil]; rfl
  | i + 1, j + 1, a :: l, h => by
    rw [List.take_succ_cons, List.take_succ_cons, List.drop_succ_cons, Nat.add_sub_add_right, List.cons_append,
      take_split l (Nat.le_of_succ_le_succ h)]

theorem trace_step {g : List Edge} {n k x : Nat} (hx : x < n + 1)
    (hr : look (state g n k) x < look (state g n (k + 1)) x) :
    ∃ i e, g[i]? = some e ∧ e.dst = x ∧ look (state g n k) e.src + e.w = look (state g n (k + 1)) x ∧
      trace g (states g n (k + 1)) x = i :: trace g (states g n k) e.src := by
  have hs : states g n (k + 1) = state g n (k + 1) :: states g n k := states_succ g n k
  obtain ⟨ds, hds, -⟩ := states_eq g n k
  rw [hs, hds, trace_cons]
  split
  · rename_i i hi
    obtain ⟨e, he, this⟩ := findIdx?_some hi
    obtain ⟨h1, h2⟩ := of_decide_eq_true this
    exact ⟨i, e, he, h1, h2, by rw [he]; rfl⟩
  · rename_i hn
    exfalso
    rcases best_cases (state g n k) x g with h | ⟨e, he, hd, h⟩
    · rw [look_state_succ g hx, h] at hr; exact Int.lt_irrefl _ hr
    · have := List.findIdx?_eq_none_iff.mp hn e he
      rw [← look_state_succ g hx] at h
      rw [decide_eq_true ⟨hd, h⟩] at this
      cases this

/-- **The trace is a walk**, and each vertex on it rose in its round: after `m` steps from the state after `k`
rounds it is at a vertex of the state after `k - m`. -/
theorem trace_walk {g : List Edge} {n : Nat} (hg : WF n g) : ∀ {k x : Nat}, x < n + 1 →
    (∀ j, k = j + 1 → look (state g n j) x < look (state g n k) x) → ∀ m, m ≤ k →
      ∃ y w, walk? g x ((trace g (states g n k) x).take m) = some (y, w) ∧ y < n + 1 ∧
        look (state g n (k - m)) y + w = look (state g n k) x ∧
        (∀ j, k - m = j + 1 → look (state g n j) y < look (state g n (k - m)) y) ∧
        m ≤ (trace g (states g n k) x).length
  | k, x, hx, hr, 0, _ =>
    ⟨x, 0, by simp only [List.take_zero, walk?], hx, by rw [Nat.sub_zero]; omega, hr, Nat.zero_le _⟩
  | k + 1, x, hx, hr, m + 1, hm => by
    have hr := hr k rfl
    obtain ⟨i, e, he, hd, hw, ht⟩ := trace_step hx hr
    have hsrc := (hg e (List.mem_of_getElem? he)).2
    have rise : ∀ j, k = j + 1 → look (state g n j) e.src < look (state g n k) e.src := by
      intro j hj; subst hj
      by_cases h : look (state g n j) e.src < look (state g n (j + 1)) e.src
      · exact h
      · exfalso
        have h1 := state_mono g hsrc (Nat.le_succ j)
        have h2 := edge_le_best (d := state g n j) (List.mem_of_getElem? he) hd
        rw [← look_state_succ g hx] at h2
        omega
    obtain ⟨y, w, h1, h2, h3, h4, h5⟩ := trace_walk hg hsrc rise m (Nat.le_of_succ_le_succ hm)
    refine ⟨y, e.w + w, ?_, h2, ?_, ?_, ?_⟩
    · rw [ht, List.take_succ_cons]
      simp only [walk?, he, hd, ite_true, h1, Option.map_some]
    · rw [Nat.add_sub_add_right]; omega
    · rw [Nat.add_sub_add_right]; exact h4
    · rw [ht, List.length_cons]; exact Nat.succ_le_succ h5

/-- Among `n + 1` numbers below `n`, two are equal. -/
theorem pigeon : ∀ {n : Nat} {f : Nat → Nat}, (∀ m, m ≤ n → f m < n) → ∃ i j, i < j ∧ j ≤ n ∧ f i = f j
  | 0, f, h => absurd (h 0 (Nat.le_refl 0)) (Nat.not_lt_zero _)
  | n + 1, f, h => by
    by_cases hi : ∃ i, i < n + 1 ∧ f i = f (n + 1)
    · obtain ⟨i, h1, h2⟩ := hi; exact ⟨i, n + 1, h1, Nat.le_refl _, h2⟩
    · have hne : ∀ i, i < n + 1 → f i ≠ f (n + 1) := fun i h1 h2 => hi ⟨i, h1, h2⟩
      obtain ⟨i, j, hij, hj, he⟩ := pigeon (n := n) (f := fun m => if f m = n then f (n + 1) else f m) (by
        intro m hm
        have h1 := h m (Nat.le_succ_of_le hm)
        have h2 := h (n + 1) (Nat.le_refl _)
        have h3 := hne m (Nat.lt_succ_of_le hm)
        show (if f m = n then f (n + 1) else f m) < n
        split <;> omega)
      refine ⟨i, j, hij, Nat.le_succ_of_le hj, ?_⟩
      have h1 := hne i (by omega)
      have h2 := hne j (by omega)
      replace he : (if f i = n then f (n + 1) else f i) = (if f j = n then f (n + 1) else f j) := he
      split at he <;> split at he <;> omega

/-- The parts of a walk back from `x`, the short ones first, each with the vertex it starts from. -/
def parts (g : List Edge) (x : Nat) (is : List Nat) : List (Nat × List Nat) :=
  (List.range (is.length + 1)).flatMap fun m => (List.range (is.length + 1)).filterMap fun i =>
    (walk? g x (is.take i)).map fun p => (p.1, (is.drop i).take m)

/-- The first edge that a state breaks. -/
def broken? (g : List Edge) (d : List Int) : Option Edge :=
  g.find? fun e => decide (look d e.dst < look d e.src + e.w)

/-- **The finder** (D5, D6): after as many rounds as vertices, from an edge that is still broken, the shortest
closed walk of positive weight among the edges that last raised each vertex. Nothing where no edge is broken. -/
def cycleOf? (g : List Edge) (n : Nat) : Option (Nat × List Nat) :=
  match states g n (n + 2) with
  | d' :: d :: ds =>
    match broken? g d with
    | some e => (parts g e.dst (trace g (d' :: d :: ds) e.dst)).find? fun p => cycleOk g p.1 p.2
    | none => none
  | _ => none

theorem cycleOf?_ok {g : List Edge} {n : Nat} {p : Nat × List Nat} (h : cycleOf? g n = some p) :
    cycleOk g p.1 p.2 = true := by
  unfold cycleOf? at h
  split at h
  · split at h
    · have := List.find?_some h; exact this
    · cases h
  · cases h

/-- The state that the finder stops at, as numbers for the private unknowns, innermost first. -/
def point (g : List Edge) (n : Nat) : List Nat := (state g n (n + 1)).tail.map Int.toNat

/-- **H4**: where the state after as many rounds as vertices breaks an edge, a cycle is found. -/
theorem cycleOf?_of_broken {g : List Edge} {n : Nat} (hg : WF n g) {e : Edge}
    (hb : broken? g (state g n (n + 1)) = some e) : ∃ p, cycleOf? g n = some p := by
  have he := List.mem_of_find?_eq_some hb
  have hv := List.find?_some hb
  have hv : look (state g n (n + 1)) e.dst < look (state g n (n + 1)) e.src + e.w := of_decide_eq_true hv
  have hx := (hg e he).1
  have hr : look (state g n (n + 1)) e.dst < look (state g n (n + 2)) e.dst := by
    have := edge_le_best (d := state g n (n + 1)) he rfl
    rw [← look_state_succ g hx] at this
    have this : _ ≤ look (state g n (n + 2)) e.dst := this
    omega
  have key := trace_walk hg (k := n + 2) hx (by intro j hj; cases hj; exact hr)
  have hs : states g n (n + 2) = state g n (n + 2) :: state g n (n + 1) :: states g n n := by
    rw [states_succ, states_succ]
  let is := trace g (states g n (n + 2)) e.dst
  let f : Nat → Nat := fun m => ((walk? g e.dst (is.take m)).map (·.1)).getD 0
  obtain ⟨i, j, hij, hj, hf⟩ := pigeon (n := n + 1) (f := f) (by
    intro m hm
    obtain ⟨y, w, h1, h2, -⟩ := key m (by omega)
    show ((walk? g e.dst (is.take m)).map (·.1)).getD 0 < n + 1
    rw [h1]; exact h2)
  obtain ⟨y, w, h1, h2, h3, h4, h5⟩ := key i (by omega)
  obtain ⟨y', w', h1', -, h3', -, h5'⟩ := key j (by omega)
  have hy : y = y' := by
    have hf : ((walk? g e.dst (is.take i)).map (·.1)).getD 0 = ((walk? g e.dst (is.take j)).map (·.1)).getD 0 := hf
    rw [h1, h1'] at hf; exact hf
  subst hy
  have split : is.take j = is.take i ++ (is.drop i).take (j - i) := take_split is (Nat.le_of_lt hij)
  have hc : cycleOk g y ((is.drop i).take (j - i)) = true := by
    have h1'' : walk? g e.dst (is.take j) = some (y, w') := h1'
    rw [split, walk_append, show walk? g e.dst (is.take i) = some (y, w) from h1, Option.bind_some] at h1''
    obtain ⟨⟨a, u⟩, hu, he'⟩ := Option.map_eq_some_iff.mp h1''
    have ha : a = y := congrArg Prod.fst he'
    have hw : w + u = w' := congrArg Prod.snd he'
    subst ha
    refine cycleOk_iff.mpr ⟨u, hu, ?_⟩
    have hrise := h4 (n + 2 - i - 1) (by omega)
    have hm := state_mono g h2 (show n + 2 - j ≤ n + 2 - i - 1 by omega)
    omega
  have hmem : (y, (is.drop i).take (j - i)) ∈ parts g e.dst is := by
    have hlen : j ≤ is.length := h5'
    refine List.mem_flatMap.mpr ⟨j - i, List.mem_range.mpr (by omega), ?_⟩
    refine List.mem_filterMap.mpr ⟨i, List.mem_range.mpr (by omega), ?_⟩
    rw [show walk? g e.dst (is.take i) = some (y, w) from h1]; rfl
  have hfind : ((parts g e.dst is).find? fun p => cycleOk g p.1 p.2).isSome = true :=
    List.find?_isSome.mpr ⟨_, hmem, hc⟩
  obtain ⟨p, hp⟩ := Option.isSome_iff_exists.mp hfind
  refine ⟨p, ?_⟩
  unfold cycleOf?
  rw [hs]
  simp only [hb]
  rw [← hs]; exact hp

/-- **The search ends with one or the other** (D6, M8.4): a cycle, or a state that every edge accepts. -/
theorem diff_decides {g : List Edge} {n : Nat} (hg : WF n g) :
    (∃ p, cycleOf? g n = some p) ∨ ∀ e ∈ g, e.holds (look (state g n (n + 1))) := by
  cases hb : broken? g (state g n (n + 1)) with
  | some e => exact .inl (cycleOf?_of_broken hg hb)
  | none =>
    refine .inr fun e he => ?_
    have := List.find?_eq_none.mp hb e he
    simp only [decide_eq_true_eq] at this
    unfold Edge.holds; omega

/-- **The finder is exact**: where any certificate checks, one is found. -/
theorem cycleOf?_isSome {g : List Edge} {n : Nat} (hg : WF n g) {b : Nat} {is : List Nat}
    (h : cycleOk g b is = true) : (cycleOf? g n).isSome = true := by
  rcases diff_decides hg with ⟨p, hp⟩ | hs
  · rw [hp]; rfl
  · exact absurd hs (cycle_refutes h _)

/-! ## The solution -/

theorem broken?_none {g : List Edge} {d : List Int} (h : broken? g d = none) : ∀ e ∈ g, e.holds (look d) := by
  intro e he
  have := List.find?_eq_none.mp h e he
  simp only [decide_eq_true_eq] at this
  unfold Edge.holds; omega

theorem state_nonneg (g : List Edge) {n k x : Nat} (hx : x < n + 1) : 0 ≤ look (state g n k) x := by
  have := state_mono g hx (Nat.zero_le k)
  rwa [look_state_zero] at this

/-- Where no edge is broken, zero has not moved: else zero is on a cycle. -/
theorem state_zero {n : Nat} {gs : List Con} {k : Nat} (hl : ∀ c ∈ gs, c.cs.length = n)
    (h : ∀ e ∈ edges n gs, e.holds (look (state (edges n gs) n k))) : look (state (edges n gs) n k) 0 = 0 := by
  have hg := edges_wf hl
  let d := look (state (edges n gs) n k)
  let v : Nat → Int := fun x => if x < n + 1 then d x - d 0 else 0
  have hv : ∀ e ∈ edges n gs, e.holds v := by
    intro e he
    have h1 := h e he
    obtain ⟨h2, h3⟩ := hg e he
    unfold Edge.holds at h1 ⊢
    show (if e.src < n + 1 then d e.src - d 0 else 0) + e.w ≤ if e.dst < n + 1 then d e.dst - d 0 else 0
    rw [ite_eq_left h2, ite_eq_left h3]
    have h1 : d e.src + e.w ≤ d e.dst := h1
    omega
  have h0 : ∀ x, 0 ≤ v x := by
    intro x
    show 0 ≤ if x < n + 1 then d x - d 0 else 0
    split
    · rename_i hx
      cases x with
      | zero => omega
      | succ i =>
        have h1 : d 0 + 0 ≤ d (i + 1) := h ⟨.natural, i + 1, 0, 0⟩
          (List.mem_append_right _ (List.mem_map.mpr ⟨i, List.mem_range.mpr (by omega), rfl⟩))
        omega
    · exact Int.le_refl _
  have h1 := state_le hg hv h0 k (Nat.succ_pos n)
  have h2 : v 0 = 0 := by
    show (if 0 < n + 1 then d 0 - d 0 else 0) = 0
    rw [ite_eq_left (Nat.succ_pos n), Int.sub_self]
  have h3 := state_nonneg (edges n gs) (k := k) (Nat.succ_pos n)
  omega

theorem point_length (g : List Edge) (n : Nat) : (point g n).length = n := by
  unfold point; rw [List.length_map, List.length_tail, state_length]; rfl

theorem num_point {g : List Edge} {n x : Nat} (h0 : look (state g n (n + 1)) 0 = 0) (hx : x < n + 1) :
    num (point g n) x = look (state g n (n + 1)) x := by
  cases x with
  | zero => exact h0.symm
  | succ i =>
    have hn := state_nonneg g (k := n + 1) hx
    have at0_eq : ∀ (l : List Nat) (j : Nat), at0 l j = l[j]?.getD 0 := by
      intro l
      induction l with
      | nil => intro j; rfl
      | cons a l ih => intro j; cases j with
        | zero => rfl
        | succ j => exact ih j
    show ((at0 (point g n) i : Nat) : Int) = _
    rw [at0_eq]
    unfold point look at *
    rw [List.getElem?_map, List.getElem?_tail]
    cases hq : (state g n (n + 1))[i + 1]? with
    | none => rfl
    | some a =>
      rw [hq] at hn
      exact Int.toNat_of_nonneg hn

/-- **H2 and H4 for a system of differences**: a certificate, or its solution. -/
theorem system_decides {n : Nat} {gs : List Con} (hl : ∀ c ∈ gs, c.cs.length = n)
    (hd : ∀ c ∈ gs, (edge? c).isSome = true) :
    (∃ p, cycleOf? (edges n gs) n = some p) ∨ Sol gs (point (edges n gs) n) := by
  have hg := edges_wf hl
  cases hb : broken? (edges n gs) (state (edges n gs) n (n + 1)) with
  | some e => exact .inl (cycleOf?_of_broken hg hb)
  | none =>
    have hh := broken?_none hb
    have h0 := state_zero hl hh
    refine .inr (sol_of_edges (n := n) (fun c hc => (hl c hc).trans (point_length _ n).symm) hd fun e he => ?_)
    obtain ⟨h1, h2⟩ := hg e he
    have := hh e he
    unfold Edge.holds at this ⊢
    rw [num_point h0 h1, num_point h0 h2]; exact this

/-- The numbers at the vertices are at least a list below them, position by position. -/
theorem le_of_num : ∀ {xs ys : List Nat}, xs.length = ys.length → (∀ i, i < xs.length → at0 xs i ≤ at0 ys i) →
    LeastPoint.LE xs ys
  | [], [], _, _ => .nil
  | _ :: _, _ :: _, hl, h =>
    .cons (h 0 (Nat.zero_lt_succ _)) (le_of_num (Nat.succ.inj hl) fun i hi => h (i + 1) (Nat.succ_lt_succ hi))

/-- **The point returned is the least solution's** (step M9, D10): where no edge is broken, it is below every
solution of the system, position by position. With `system_decides`, for a system of differences: a cycle, or the
least solution. -/
theorem point_least {n : Nat} {gs : List Con} (hl : ∀ c ∈ gs, c.cs.length = n)
    (hb : broken? (edges n gs) (state (edges n gs) n (n + 1)) = none) {y : List Nat} (hn : y.length = n)
    (hy : Sol gs y) : LeastPoint.LE (point (edges n gs) n) y := by
  refine le_of_num ((point_length _ n).trans hn.symm) fun i hi => ?_
  have hi : i < n := by rwa [point_length] at hi
  have h1 := num_point (state_zero hl (broken?_none hb)) (Nat.succ_lt_succ hi)
  have h2 := state_le (edges_wf hl) (edges_hold (n := n) (fun c hc => (hl c hc).trans hn.symm) hy)
    (fun x => by cases x <;> simp only [num] <;> omega) (n + 1) (Nat.succ_lt_succ hi)
  rw [← h1] at h2
  exact Int.ofNat_le.mp h2

/-! ## The guards of a term -/

open Cleap.Source (Ctx Ty Tm Env Total Derives)
open Cleap.Bridge.SumFibre (numIx)
open Cleap.Bridge.LeastPoint (system system_sol system_length Under)

/-- **The edges of a term's guards**, built from the term by the finder and by the check. -/
def guardEdges {Γ : Ctx} {c : Ty} (ρ : Env Γ) (e : Tm Γ c) : List Edge :=
  let s := system (numIx ρ) 0 e
  edges s.1 s.2

/-- The check of a cycle among a term's guards. -/
def cycleCheck {Γ : Ctx} {c : Ty} (ρ : Env Γ) (e : Tm Γ c) (b : Nat) (is : List Nat) : Bool :=
  cycleOk (guardEdges ρ e) b is

/-- A cycle among a term's guards. -/
def cycle? {Γ : Ctx} {c : Ty} (ρ : Env Γ) (e : Tm Γ c) : Option (Nat × List Nat) :=
  cycleOf? (guardEdges ρ e) (system (numIx ρ) 0 e).1

/-- **H2**: a cycle of positive weight among the guards excludes every value. The guards that are no
differences play no part. -/
theorem cycleCheck_excl {Γ : Ctx} {c : Ty} {ρ : Env Γ} {e : Tm Γ c} {b : Nat} {is : List Nat}
    (h : cycleCheck ρ e b is = true) : Cleap.Bridge.AbsRules.Excl ρ e := by
  intro v hv hd
  obtain ⟨y, hl, hy⟩ := system_sol (Under.zero ρ) hv hd
  exact cycle_refutes h _ (edges_hold (fun g hg => (system_length g hg).trans hl.symm) hy)

theorem cycle?_ok {Γ : Ctx} {c : Ty} {ρ : Env Γ} {e : Tm Γ c} {p : Nat × List Nat} (h : cycle? ρ e = some p) :
    cycleCheck ρ e p.1 p.2 = true := cycleOf?_ok h

theorem cycle?_isSome {Γ : Ctx} {c : Ty} {ρ : Env Γ} {e : Tm Γ c} {b : Nat} {is : List Nat}
    (h : cycleCheck ρ e b is = true) : (cycle? ρ e).isSome = true :=
  cycleOf?_isSome (edges_wf system_length) h

/-- The least numbers that the guards that are differences allow, outermost binder first: a proposal, checked
elsewhere. -/
def diffPoint {Γ : Ctx} {c : Ty} (ρ : Env Γ) (e : Tm Γ c) : List Nat :=
  (point (guardEdges ρ e) (system (numIx ρ) 0 e).1).reverse

/-- The edges of a walk back, for a message. -/
def walkEdges (g : List Edge) (is : List Nat) : List Edge := is.filterMap (g[·]?)

/-- A vertex by name; the names are those of the private numbers, innermost binder first. -/
def vertexText (names : List String) : Nat → String
  | 0 => "0"
  | i + 1 => names[i]?.getD s!"unknown {i + 1}"

/-- An edge in the words of its guard, at the public inputs. -/
def Edge.text (names : List String) (e : Edge) : String :=
  let n := vertexText names
  match e.dst, e.src with
  | 0, 0 => s!"0 ≥ {e.w}"
  | 0, x => if 0 < e.w then s!"0 ≥ {n x} + {e.w}" else s!"{n x} ≤ {-e.w}"
  | y, 0 => s!"{n y} ≥ {e.w}"
  | y, x => if e.w = 0 then s!"{n y} ≥ {n x}" else if 0 < e.w then s!"{n y} ≥ {n x} + {e.w}"
      else s!"{n y} + {-e.w} ≥ {n x}"

/-- An edge's origin, for a message. -/
def Origin.text : Origin → String
  | .guard g => s!"guard {g}"
  | .value => "the value"
  | .natural => "a natural number"
  | .bound => "reached before"

/-- **A cycle in the words of the guards**: each edge with its guard, and what follows. -/
def cycleText (names : List String) (es : List Edge) : String :=
  let one (e : Edge) := s!"{e.text names} ({e.origin.text})"
  let w := es.foldl (fun s e => s + e.w) 0
  let a := (es.head?.map Edge.dst).getD 0
  let sum : Edge := ⟨.natural, a, a, w⟩
  s!"{", ".intercalate (es.map one)}{if es.length < 2 then "" else s!"; together {sum.text names}"}"

end Cleap.Bridge.Diff
