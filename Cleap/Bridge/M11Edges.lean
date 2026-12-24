import Cleap.Bridge.M10Edges
import Cleap.Category
library_module bridge

/-!
# Cleap.Bridge.M11Edges: more edges from a guard (steps M11.1 and M11.3)

doc/TASK-M11.md D1 to D3, D7. Two ways to get an edge where step M10 has none, or a lighter one.

* `ceilDiv`, `divided?`, `divided?_holds` (D1): `2a + 5 ≤ 2b` says the same as `a + 3 ≤ b`. The guard is divided by the
  common factor of its coefficients, and its constant rounded up. The divided guard gives edges only; every witness is
  checked with the guard as it was written (D2).
* `round`, `rounds`, `rounds_le` (D7): the lower bounds after a fixed number of rounds of raising, each of which reads
  only the vector before it. Every such bound holds for every solution above the first vector, by one invariant.
  **The check computes the vector.** A certificate can't bring a bound, nor ask for more rounds: there is no such edge.
* `extra`, `extra_hold`: these edges. They come after those of step M10, whose places don't move (D3).
* `guardEdges`, `cycleCheck`, `cycle?`: the cycle among a term's guards, with all these edges.
* `cycleIn?`: the finder looks among the first edges alone before it takes the others, so what step M10 refuted keeps
  its certificate.
-/

namespace Cleap.Bridge.Diff

open Cleap.Bridge.LeastPoint (Con Sol dot at0 LE lift lift_le oneNeg)

/-! ## A guard divided (M11.1) -/

/-- The least `m` with `g * m ≥ c`. -/
def ceilDiv (c g : Int) : Int := -((-c) / g)

theorem le_mul_iff {g : Int} (hg : 0 < g) (c L : Int) : c ≤ g * L ↔ ceilDiv c g ≤ L := by
  have h : -L ≤ (-c) / g ↔ -L * g ≤ -c := Int.le_ediv_iff_mul_le hg
  have e : -L * g = -(g * L) := by rw [Int.neg_mul, Int.mul_comm]
  rw [e] at h
  constructor
  · intro hc; have := h.mpr (by omega); unfold ceilDiv; omega
  · intro hc; have := h.mp (by unfold ceilDiv at hc; omega); omega

/-- **The common factor of the coefficients**; 0 where there is no unknown. -/
def factor : List Int → Nat
  | [] => 0
  | c :: cs => Nat.gcd c.natAbs (factor cs)

theorem factor_dvd : ∀ {cs : List Int}, ∀ c ∈ cs, (factor cs : Int) ∣ c
  | d :: cs, c, h => by
    cases h with
    | head => exact Int.ofNat_dvd_left.mpr (Nat.gcd_dvd_left _ _)
    | tail _ h => exact Int.dvd_trans (Int.ofNat_dvd.mpr (Nat.gcd_dvd_right _ _)) (factor_dvd c h)

/-- **A constraint divided by its common factor** (D1), where that is more than one. `Σ c · x + k ≤ 0` is
`k ≤ g · (-Σ (c / g) · x)`, so the constant is rounded up. One without unknowns isn't divided. -/
def divided? (c : Con) : Option Con :=
  if 1 < factor c.cs then some ⟨c.guard, c.cs.map (· / (factor c.cs : Int)), ceilDiv c.k (factor c.cs)⟩ else none

theorem dot_div {g : Int} : ∀ {cs : List Int} (x : List Nat), (∀ c ∈ cs, g ∣ c) →
    dot cs x = g * dot (cs.map (· / g)) x
  | [], _, _ | _ :: _, [], _ => (Int.mul_zero g).symm
  | c :: cs, x :: xs, h => by
    show c * (x : Int) + dot cs xs = g * (c / g * x + dot (cs.map (· / g)) xs)
    rw [dot_div xs fun d hd => h d (.tail _ hd), Int.mul_add, ← Int.mul_assoc, Int.mul_ediv_cancel' (h c (.head _))]

/-- **The divided constraint says what the constraint says**, both ways (D2). -/
theorem divided?_holds {c d : Con} (h : divided? c = some d) (x : List Nat) : d.holds x = true ↔ c.holds x = true := by
  unfold divided? at h
  split at h
  · rename_i hg
    cases h
    have h1 := dot_div x (factor_dvd (cs := c.cs))
    have h2 := le_mul_iff (Int.ofNat_lt.mpr (Nat.lt_of_succ_lt hg)) c.k (-dot (c.cs.map (· / (factor c.cs : Int))) x)
    rw [Int.mul_neg, ← h1] at h2
    exact ⟨fun h => decide_eq_true (Int.add_le_zero_iff_le_neg'.mpr (h2.mpr (Int.add_le_zero_iff_le_neg'.mp (of_decide_eq_true h)))),
      fun h => decide_eq_true (Int.add_le_zero_iff_le_neg'.mpr (h2.mp (Int.add_le_zero_iff_le_neg'.mp (of_decide_eq_true h))))⟩
  · cases h

theorem divided?_length {c d : Con} (h : divided? c = some d) : d.cs.length = c.cs.length := by
  unfold divided? at h
  split at h
  · cases h; exact List.length_map _
  · cases h

/-! ## Bounds after a few rounds (M11.3) -/

/-- The larger number at each position. -/
def maxEach : List Nat → List Nat → List Nat
  | x :: xs, y :: ys => max x y :: maxEach xs ys
  | _, _ => []

theorem maxEach_le : ∀ {xs ys zs : List Nat}, LE xs zs → LE ys zs → LE (maxEach xs ys) zs
  | _, _, _, .nil, .nil => .nil
  | _, _, _, .cons h hl, .cons h' hl' => .cons (Nat.max_le.mpr ⟨h, h'⟩) (maxEach_le hl hl')

/-- What one constraint that pushes up at most one unknown makes of the bounds. -/
def raisedBy (x : List Nat) (c : Con) : List Nat :=
  if oneNeg c.cs = true ∧ 0 < dot c.cs x + c.k then (lift (dot c.cs x + c.k) c.cs x).getD x else x

/-- **One round**: every constraint reads the same vector, the one before. -/
def round (gs : List Con) (x : List Nat) : List Nat := gs.foldl (fun y c => maxEach y (raisedBy x c)) x

/-- **The bounds after a number of rounds.** -/
def rounds (gs : List Con) : Nat → List Nat → List Nat
  | 0, x => x
  | k + 1, x => rounds gs k (round gs x)

/-- The rounds that the check does (D7). With 8 in place of 4, two systems more of the 50,000 of
`doc/reports/REPORT-M11.md` would be refuted. -/
def roundsDone : Nat := 4

theorem raisedBy_le {x y : List Nat} {c : Con} (hy : c.holds y = true) (hl : LE x y) : LE (raisedBy x c) y := by
  unfold raisedBy
  split
  · rename_i h
    obtain ⟨x', e, hle⟩ := lift_le h.1 hl rfl h.2 (of_decide_eq_true hy)
    rw [e]; exact hle
  · exact hl

/-- **The invariant** (D7): a solution above the bounds is above them after a round. -/
theorem round_le {gs : List Con} {x y : List Nat} (hy : Sol gs y) (hl : LE x y) : LE (round gs x) y := by
  suffices h : ∀ (cs : List Con), (∀ c ∈ cs, c.holds y = true) → ∀ {z : List Nat}, LE z y →
      LE (cs.foldl (fun y c => maxEach y (raisedBy x c)) z) y from h gs hy hl
  intro cs
  induction cs with
  | nil => exact fun _ _ hz => hz
  | cons c cs ih =>
    exact fun hc _ hz => ih (fun d hd => hc d (.tail _ hd)) (maxEach_le hz (raisedBy_le (hc c (.head _)) hl))

theorem rounds_le {gs : List Con} {y : List Nat} (hy : Sol gs y) : ∀ {k : Nat} {x : List Nat}, LE x y →
    LE (rounds gs k x) y
  | 0, _, hl => hl
  | k + 1, x, hl => rounds_le (k := k) (x := round gs x) hy (round_le hy hl)

/-! ## The edges -/

/-- The edges with another origin. They say the same. -/
def mark (o : Origin) (es : List Edge) : List Edge := es.map fun e => { e with origin := o }

/-- The edges of a constraint divided by its factor: its own where it is a difference, else those with the lower bounds
`x`, which are the ones after `k` rounds. -/
def dividedEdges (k : Nat) (x : List Nat) (c : Con) : List Edge :=
  match divided? c with
  | none => []
  | some d => match edge? d with
    | some e => if k = 0 then mark (.divided c.guard (factor c.cs)) [e] else []
    | none => mark (.reached c.guard (factor c.cs) k) (loweredOf x d)

/-- **The further edges of a system at a point**: the guards divided (M11.1); then all guards, and all divided ones, with
the bounds after the rounds that the check does from this point (M11.3). -/
def extra (gs : List Con) (x : List Nat) : List Edge :=
  gs.flatMap (dividedEdges 0 x) ++
    let r := rounds gs roundsDone x
    gs.flatMap (fun c => mark (.reached c.guard 1 roundsDone) (loweredOf r c)) ++ gs.flatMap (dividedEdges roundsDone r)

theorem mark_hold {o : Origin} {es : List Edge} {v : Nat → Int} (h : ∀ e ∈ es, e.holds v) : ∀ e ∈ mark o es, e.holds v := by
  intro e he
  obtain ⟨e', he', rfl⟩ := List.mem_map.mp he
  exact h e' he'

theorem mark_wf {o : Origin} {n : Nat} {es : List Edge} (h : WF n es) : WF n (mark o es) := by
  intro e he
  obtain ⟨e', he', rfl⟩ := List.mem_map.mp he
  exact h e' he'

theorem loweredOf_hold {c : Con} {x y : List Nat} (hn : c.cs.length = y.length) (hy : c.holds y = true) (hl : LE x y)
    (hx : x.length = y.length) : ∀ e ∈ loweredOf x c, e.holds (num y) := fun e he =>
  lowered_hold (gs := [c]) (fun _ h => List.mem_singleton.mp h ▸ hn) (fun _ h => List.mem_singleton.mp h ▸ hy) hl hx e
    (List.mem_flatMap.mpr ⟨c, .head _, he⟩)

theorem loweredOf_wf {c : Con} {n : Nat} (x : List Nat) (hn : c.cs.length = n) : WF n (loweredOf x c) := fun e he =>
  lowered_wf (gs := [c]) (fun _ h => List.mem_singleton.mp h ▸ hn) e (List.mem_flatMap.mpr ⟨c, .head _, he⟩)

theorem dividedEdges_hold {c : Con} {k : Nat} {x y : List Nat} (hn : c.cs.length = y.length) (hy : c.holds y = true)
    (hl : LE x y) (hx : x.length = y.length) : ∀ e ∈ dividedEdges k x c, e.holds (num y) := by
  unfold dividedEdges
  split
  · exact nofun
  · rename_i d hd
    have hn := (divided?_length hd).trans hn
    have hy := (divided?_holds hd y).mpr hy
    split
    · rename_i e he
      split
      · exact mark_hold fun e' h => List.mem_singleton.mp h ▸ (edge?_iff he hn).mp hy
      · exact nofun
    · exact mark_hold (loweredOf_hold hn hy hl hx)

theorem dividedEdges_wf {c : Con} {k n : Nat} (x : List Nat) (hn : c.cs.length = n) : WF n (dividedEdges k x c) := by
  unfold dividedEdges
  split
  · exact nofun
  · rename_i d hd
    have hn := (divided?_length hd).trans hn
    split
    · rename_i e he
      split
      · exact mark_wf fun e' h => List.mem_singleton.mp h ▸ edges_wf (gs := [d])
          (fun _ h => List.mem_singleton.mp h ▸ hn) e (List.mem_append_left _ (List.mem_filterMap.mpr ⟨d, .head _, he⟩))
      · exact nofun
    · exact mark_wf (loweredOf_wf x hn)

/-- **A solution above the point satisfies the further edges.** -/
theorem extra_hold {gs : List Con} {x y : List Nat} (hn : ∀ c ∈ gs, c.cs.length = y.length) (hy : Sol gs y)
    (hl : LE x y) : ∀ e ∈ extra gs x, e.holds (num y) := by
  have hr := rounds_le hy (k := roundsDone) hl
  intro e he
  rcases List.mem_append.mp he with he | he
  · obtain ⟨c, hc, he⟩ := List.mem_flatMap.mp he
    exact dividedEdges_hold (hn c hc) (hy c hc) hl hl.length e he
  · rcases List.mem_append.mp he with he | he
    · obtain ⟨c, hc, he⟩ := List.mem_flatMap.mp he
      exact mark_hold (loweredOf_hold (hn c hc) (hy c hc) hr hr.length) e he
    · obtain ⟨c, hc, he⟩ := List.mem_flatMap.mp he
      exact dividedEdges_hold (hn c hc) (hy c hc) hr hr.length e he

theorem extra_wf {n : Nat} {gs : List Con} (x : List Nat) (hn : ∀ c ∈ gs, c.cs.length = n) : WF n (extra gs x) := by
  intro e he
  rcases List.mem_append.mp he with he | he
  · obtain ⟨c, hc, he⟩ := List.mem_flatMap.mp he
    exact dividedEdges_wf _ (hn c hc) e he
  · rcases List.mem_append.mp he with he | he
    · obtain ⟨c, hc, he⟩ := List.mem_flatMap.mp he
      exact mark_wf (loweredOf_wf _ (hn c hc)) e he
    · obtain ⟨c, hc, he⟩ := List.mem_flatMap.mp he
      exact dividedEdges_wf _ (hn c hc) e he

/-! ## The finder, over a graph in two parts -/

/-- **A cycle among the first edges, else among all of them.** -/
def cycleIn? (g h : List Edge) (n : Nat) : Option (Nat × List Nat) :=
  match cycleOf? g n with
  | some p => some p
  | none => cycleOf? (g ++ h) n

theorem walk_first {g h : List Edge} : ∀ {is : List Nat} {b : Nat} {p : Nat × Int}, walk? g b is = some p →
    walk? (g ++ h) b is = some p
  | [], _, _, e => e
  | i :: is, b, p, e => by
    unfold walk? at e ⊢
    split at e
    · cases e
    · rename_i d hd
      obtain ⟨hi, -⟩ := List.getElem?_eq_some_iff.mp hd
      rw [List.getElem?_append_left hi, hd]
      dsimp only
      split at e
      · rename_i hs
        obtain ⟨q, hq, hp⟩ := Option.map_eq_some_iff.mp e
        rw [ite_eq_left hs, walk_first hq]; exact congrArg some hp
      · cases e

/-- **A certificate that checked still checks** with edges added after (D3). -/
theorem cycleOk_first {g h : List Edge} {b : Nat} {is : List Nat} (hc : cycleOk g b is = true) :
    cycleOk (g ++ h) b is = true := by
  obtain ⟨w, hw, h0⟩ := cycleOk_iff.mp hc
  exact cycleOk_iff.mpr ⟨w, walk_first hw, h0⟩

theorem cycleIn?_ok {g h : List Edge} {n : Nat} {p : Nat × List Nat} (e : cycleIn? g h n = some p) :
    cycleOk (g ++ h) p.1 p.2 = true := by
  unfold cycleIn? at e
  split at e
  · rename_i hq; cases e; exact cycleOk_first (cycleOf?_ok hq)
  · exact cycleOf?_ok e

theorem cycleIn?_isSome {g h : List Edge} {n : Nat} (hg : WF n (g ++ h)) {b : Nat} {is : List Nat}
    (hc : cycleOk (g ++ h) b is = true) : (cycleIn? g h n).isSome = true := by
  unfold cycleIn?
  split
  · rfl
  · exact cycleOf?_isSome hg hc

/-! ## The guards of a term -/

open Cleap.Source (Ctx Ty Tm Env)
open Cleap.Bridge.SumFibre (numIx)
open Cleap.Bridge.LeastPoint (system system_sol system_length Under)

/-- The first edges of a term's guards: the differences, then the other guards with zero put for the unknowns that
aren't at an end (step M10.1). -/
def guardEdgesFirst {Γ : Ctx} {c : Ty} (ρ : Env Γ) (e : Tm Γ c) : List Edge :=
  let s := system (numIx ρ) 0 e
  edges s.1 s.2 ++ lowered s.2 (List.replicate s.1 0)

/-- **The edges of a term's guards**, built from the term by the finder and by the check: the first ones, then those of
this step, from the bounds zero. -/
def guardEdges {Γ : Ctx} {c : Ty} (ρ : Env Γ) (e : Tm Γ c) : List Edge :=
  let s := system (numIx ρ) 0 e
  guardEdgesFirst ρ e ++ extra s.2 (List.replicate s.1 0)

/-- The check of a cycle among a term's guards. -/
def cycleCheck {Γ : Ctx} {c : Ty} (ρ : Env Γ) (e : Tm Γ c) (b : Nat) (is : List Nat) : Bool :=
  cycleOk (guardEdges ρ e) b is

/-- A cycle among a term's guards. -/
def cycle? {Γ : Ctx} {c : Ty} (ρ : Env Γ) (e : Tm Γ c) : Option (Nat × List Nat) :=
  let s := system (numIx ρ) 0 e
  cycleIn? (guardEdgesFirst ρ e) (extra s.2 (List.replicate s.1 0)) s.1

/-- **H2**: a cycle of positive weight among the guards excludes every value. -/
theorem cycleCheck_excl {Γ : Ctx} {c : Ty} {ρ : Env Γ} {e : Tm Γ c} {b : Nat} {is : List Nat}
    (h : cycleCheck ρ e b is = true) : Cleap.Bridge.AbsRules.Excl ρ e := by
  intro v hv hd
  obtain ⟨y, hl, hy⟩ := system_sol (Under.zero ρ) hv hd
  have hn : ∀ g ∈ (system (numIx ρ) 0 e).2, g.cs.length = y.length := fun g hg => (system_length g hg).trans hl.symm
  have hz : LE (List.replicate (system (numIx ρ) 0 e).1 0) y := hl ▸ LE.zeros y
  refine cycle_refutes h (num y) fun d hd => ?_
  rcases List.mem_append.mp hd with hd | hd
  · rcases List.mem_append.mp hd with hd | hd
    · exact edges_hold hn hy d hd
    · exact lowered_hold hn hy hz hz.length d hd
  · exact extra_hold hn hy hz d hd

theorem cycle?_ok {Γ : Ctx} {c : Ty} {ρ : Env Γ} {e : Tm Γ c} {p : Nat × List Nat} (h : cycle? ρ e = some p) :
    cycleCheck ρ e p.1 p.2 = true := cycleIn?_ok h

theorem cycle?_isSome {Γ : Ctx} {c : Ty} {ρ : Env Γ} {e : Tm Γ c} {b : Nat} {is : List Nat}
    (h : cycleCheck ρ e b is = true) : (cycle? ρ e).isSome = true :=
  cycleIn?_isSome (fun d hd => (List.mem_append.mp hd).elim
    (fun hd => (List.mem_append.mp hd).elim (edges_wf system_length d) (lowered_wf system_length d))
    (extra_wf _ system_length d)) h

/-- The least numbers that the guards that are differences allow, outermost binder first: a proposal, checked
elsewhere. -/
def diffPoint {Γ : Ctx} {c : Ty} (ρ : Env Γ) (e : Tm Γ c) : List Nat :=
  let s := system (numIx ρ) 0 e
  (point (edges s.1 s.2) s.1).reverse

end Cleap.Bridge.Diff
