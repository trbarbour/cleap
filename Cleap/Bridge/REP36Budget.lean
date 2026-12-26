import Cleap.Bridge.REP31Source

/-!
# Cleap.Bridge.REP36Budget: a node budget that is enough, computed from the source (step REP36, an experiment)

doc/TASK-LEAN-AFTER-654.md, "REP36"; doc/DESIGN.md D12, D24; doc/reports/REPORT-REP36.md. Step REP31 counts the ways of a
source by one round of the search, under the premise that the node budget sufficed. Here is a budget that always suffices, for
every fuel.

**The idea.** Each step of the search gives an entry to a choice that had none: a draw asks one, and a guard adds one or more.
No choice gets a second entry. So a path has at most as many steps as the world has choices, and the choices that are still
open bound the work below a node.

* `full l` is the size of a tree that asks choices with the numbers of alternatives `l`, in that order. `most l` takes the
  largest first, and no other order gives more (`most_ge`).
* `Takes t q N`: the search of `t` from the waiting maps `q` visits at most `N` nodes. Failed nodes, cuts and steps of a guard
  are all counted. `takes_done` ties it to the runtime's round.
* **`within_takes`**: a term within a world takes at most `most` of the choices that are open. It may post equalities, and it
  may come from any fuel.
* `nodes` is the bound for a source program. An alternative `a <|> b` at the head of the program adds its two sides, where
  the bound of the world would multiply them.
* **`nodes_enough`** and **`count_nodes`**: the budget suffices, and REP31's count follows without a premise about the
  run. Fresh labels and a result that is read remain premises.

**No command, rule or table reads this module.**
-/

namespace Cleap.REP36

open KicsLean Cleap.REP24 Cleap.REP28 Cleap.REP31

/-! ## The largest tree over a list of choices -/

/-- The nodes of a tree that asks choices with these numbers of alternatives, in this order, on every path. -/
def full : List Nat → Nat
  | [] => 1
  | n :: l => 1 + n * full l

/-- Put `n` before the first number that isn't larger. -/
def ins (n : Nat) : List Nat → List Nat
  | [] => [n]
  | a :: l => if a ≤ n then n :: a :: l else a :: ins n l

/-- The numbers in descending order. -/
def desc : List Nat → List Nat
  | [] => []
  | n :: l => ins n (desc l)

/-- **The largest tree**: the choices with the most alternatives first. -/
def most (l : List Nat) : Nat := full (desc l)

theorem ins_comm (m n : Nat) : ∀ l, ins m (ins n l) = ins n (ins m l)
  | [] => by
    simp only [ins]
    split <;> split
    · rw [Nat.le_antisymm ‹n ≤ m› ‹m ≤ n›]
    · rfl
    · rfl
    · exact absurd (Nat.le_of_not_le ‹¬ n ≤ m›) ‹¬ m ≤ n›
  | a :: l => by
    have ih := ins_comm m n l
    by_cases h₁ : a ≤ n <;> by_cases h₂ : a ≤ m <;> simp only [ins, h₁, h₂, ite_true, ite_false]
    · split <;> split
      · rw [Nat.le_antisymm ‹n ≤ m› ‹m ≤ n›]
      · rfl
      · rfl
      · exact absurd (Nat.le_of_not_le ‹¬ n ≤ m›) ‹¬ m ≤ n›
    · rw [ite_eq_right fun h => h₂ (Nat.le_trans h₁ h)]
    · rw [ite_eq_right fun h => h₁ (Nat.le_trans h₂ h)]
    · rw [ih]

/-- The order of the list doesn't matter. -/
theorem most_perm {l l' : List Nat} (h : l.Perm l') : most l = most l' := by
  have : desc l = desc l' := by
    induction h with
    | nil => rfl
    | cons n _ ih => exact congrArg (ins n) ih
    | swap m n l => exact ins_comm n m (desc l)
    | trans _ _ ih ih' => exact ih.trans ih'
  exact congrArg full this

theorem full_ins (n : Nat) : ∀ l, 1 + n * full l ≤ full (ins n l)
  | [] => Nat.le_refl _
  | a :: l => by
    simp only [ins]
    split
    · exact Nat.le_refl _
    · rename_i h
      have hn : n ≤ a := Nat.le_of_not_le h
      show 1 + n * (1 + a * full l) ≤ 1 + a * full (ins n l)
      refine Nat.add_le_add_left (Nat.le_trans ?_ (Nat.mul_le_mul_left a (full_ins n l))) 1
      rw [Nat.mul_add, Nat.mul_add, Nat.mul_one, Nat.mul_one, Nat.mul_left_comm]
      exact Nat.add_le_add_right hn _

/-- **Asking any choice first gives no larger tree.** -/
theorem most_cons (n : Nat) (l : List Nat) : 1 + n * most l ≤ most (n :: l) := full_ins n (desc l)

/-- So `most` bounds the tree of every order. -/
theorem most_ge : ∀ l, full l ≤ most l
  | [] => Nat.le_refl _
  | n :: l => Nat.le_trans (Nat.add_le_add_left (Nat.mul_le_mul_left n (most_ge l)) 1) (most_cons n l)

theorem most_pos (l : List Nat) : 0 < most l := by
  unfold most
  cases desc l with
  | nil => exact Nat.succ_pos 0
  | cons => exact Nat.lt_of_lt_of_le (Nat.succ_pos 0) (Nat.le_add_right 1 _)

/-- A step that only fixes a choice is below one that asks it. -/
theorem most_fix {n : Nat} (hn : 0 < n) (l : List Nat) : 1 + most l ≤ most (n :: l) :=
  Nat.le_trans (Nat.add_le_add_left (Nat.le_mul_of_pos_left _ hn) 1) (most_cons n l)

/-! ## The nodes that a search visits -/

section Takes

variable {α : Type} [Normalize α]

/-- **The search of `t` from the waiting maps `q` visits at most `N` nodes.** Every map that is taken counts, whatever its
probe says. -/
inductive Takes (t : α) : List DecisionMap → Nat → Prop
  | nil (N : Nat) : Takes t [] N
  | cons {D : DecisionMap} {q : List DecisionMap} {m n N : Nat} : Takes t (kids t D) m → Takes t q n → m + n + 1 ≤ N →
      Takes t (D :: q) N

theorem Takes.mono {t : α} {q : List DecisionMap} {m n : Nat} (h : Takes t q m) (hn : m ≤ n) : Takes t q n := by
  cases h with
  | nil => exact .nil n
  | cons h h' e => exact .cons h h' (Nat.le_trans e hn)

theorem Takes.append {t : α} {q q' : List DecisionMap} {m n : Nat} (h : Takes t q m) (h' : Takes t q' n) :
    Takes t (q ++ q') (m + n) := by
  induction h with
  | nil => exact h'.mono (Nat.le_add_left _ _)
  | @cons D q a b N hk _ e _ ih =>
    refine .cons hk ih ?_
    rw [← Nat.add_assoc, Nat.add_right_comm]
    exact Nat.add_le_add_right e n

theorem Takes.each {t : α} {c : Nat} : ∀ {q : List DecisionMap}, (∀ D ∈ q, Takes t [D] c) → Takes t q (q.length * c)
  | [], _ => .nil _
  | D :: q, h => by
    rw [List.length_cons, Nat.succ_mul, Nat.add_comm]
    exact (h D List.mem_cons_self).append (Takes.each fun E hE => h E (List.mem_cons_of_mem _ hE))

/-- **With that budget nothing waits at the end.** -/
theorem takes_done (t : α) : ∀ (b : Nat) (front back : List DecisionMap) (l : Account α), Takes t (front ++ back.reverse) b →
    (tour t b front back l).2 = []
  | 0, front, back, _, h => by
    show front ++ back.reverse = []
    cases hq : front ++ back.reverse with
    | nil => rfl
    | cons => rw [hq] at h; cases h with | cons _ _ e => exact absurd e (Nat.not_succ_le_zero _)
  | b + 1, D :: front, back, l, h => by
    simp only [tour]
    apply takes_done t b
    rw [List.reverse_append, List.reverse_reverse, ← List.append_assoc]
    cases h with
    | cons hk hq e => exact (hq.append hk).mono (Nat.add_comm _ _ ▸ Nat.le_of_succ_le_succ e)
  | b + 1, [], back, l, h => by
    simp only [tour]
    split
    · rfl
    · rename_i D front hb
      apply takes_done t b
      rw [List.nil_append, hb] at h
      rw [List.reverse_reverse]
      cases h with
      | cons hk hq e => exact (hq.append hk).mono (Nat.add_comm _ _ ▸ Nat.le_of_succ_le_succ e)

/-- **The runtime's round isn't cut by its budget**, at the root supply. -/
theorem takes_enough {P : Program α} {n N budget : Nat} (h : Takes (P n Supply.root) [[]] N) (hb : N ≤ budget) :
    (searchAt P n budget).flags.budgetCut = false := by
  rw [(searchAt_round P n budget).2.2]
  unfold round
  rw [takes_done (P n Supply.root) budget [[]] [] .empty (h.mono hb)]; rfl

/-- The runtime's own number of nodes stays below the bound. -/
theorem takes_nodes (t : α) : ∀ (b : Nat) (front back : List DecisionMap) (r : Result α) {N : Nat},
    Takes t (front ++ back.reverse) N → (bfs t b front back r).nodes ≤ r.nodes + N
  | 0, [], [], _, _, _ => Nat.le_add_right _ _
  | 0, _ :: _, _, _, _, _ => Nat.le_add_right _ _
  | 0, [], _ :: _, _, _, _ => Nat.le_add_right _ _
  | b + 1, D :: front, back, r, N, h => by
    have one : (record D r (Normalize.probe D t)).nodes = r.nodes + 1 := by cases Normalize.probe D t <;> rfl
    cases h with
    | @cons _ _ m n _ hk hq e =>
      refine Nat.le_trans (takes_nodes t b front ((kids t D).reverse ++ back) _ (N := n + m) ?_) ?_
      · rw [List.reverse_append, List.reverse_reverse, ← List.append_assoc]; exact hq.append hk
      · show (record D r (Normalize.probe D t)).nodes + _ ≤ _
        rw [one, Nat.add_assoc, Nat.add_comm 1, Nat.add_comm n]; exact Nat.add_le_add_left e _
  | b + 1, [], back, r, N, h => by
    simp only [bfs]
    split
    · exact Nat.le_add_right _ _
    · rename_i D front hb
      have one : (record D r (Normalize.probe D t)).nodes = r.nodes + 1 := by cases Normalize.probe D t <;> rfl
      rw [List.nil_append, hb] at h
      cases h with
      | @cons _ _ m n _ hk hq e =>
        refine Nat.le_trans (takes_nodes t b front (kids t D).reverse _ (N := n + m) ?_) ?_
        · rw [List.reverse_reverse]; exact hq.append hk
        · show (record D r (Normalize.probe D t)).nodes + _ ≤ _
          rw [one, Nat.add_assoc, Nat.add_comm 1, Nat.add_comm n]; exact Nat.add_le_add_left e _

/-- Two terms that every later map reads alike are searched alike. -/
theorem Takes.congr [OpenSteps α] {t t' : α} {q : List DecisionMap} {N : Nat} (h : Takes t' q N) :
    (∀ D ∈ q, ∀ E, Grows D E → Normalize.probe E t = Normalize.probe E t') → Takes t q N := by
  induction h with
  | nil => exact fun _ => .nil _
  | @cons D q m n N _ _ e ih ih' =>
    intro H
    have hk : kids t D = kids t' D := congrArg (children D) (H D List.mem_cons_self D .refl)
    refine .cons (m := m) ?_ (ih' fun D' hD' => H D' (List.mem_cons_of_mem _ hD')) e
    rw [hk]
    exact ih fun D' hD' E hE => H D List.mem_cons_self E ((kids_grows hD').trans hE)

end Takes

/-- **A lifted type of the generator** visits the nodes of its reference term. -/
theorem takes_ref {α : Type} (I : RefMaps α Bool.L) {t : α} {q : List DecisionMap} {N : Nat} (h : Takes (I.toRef t) q N) :
    @Takes α (Transport.normalize I) t q N := by
  letI := Transport.normalize I
  induction h with
  | nil => exact .nil _
  | @cons D q m n N _ _ e ih ih' =>
    have hk : kids t D = kids (I.toRef t) D := Transport.children_map D I.ofRef _
    exact .cons (m := m) (by rw [hk]; exact ih) ih' e

/-- A guard that sends the search on has added an entry. -/
theorem probe_moves {D : DecisionMap} {t : Bool.L} {i : ID} (h : Normalize.probe D t = .assume i D) : False := by
  have h : Bool.L.probe D t = .assume i D := h
  induction t with
  | false | true | fail | cut => cases h
  | choice j ars alts ih =>
    simp only [Bool.L.probe] at h
    split at h
    · cases h
    · split at h
      · exact ih _ ‹_› h
      · cases h
  | hole j => simp only [Bool.L.probe, Bool.L.resolve] at h; split at h <;> cases h
  | guard g c x ih =>
    simp only [Bool.L.probe] at h
    split at h
    · exact ih ‹_› h
    · cases h
    · cases h
    · rename_i hc
      cases h
      cases c with
      | atom => cases hc
      | bind bs =>
        simp only [checkConstraint] at hc
        split at hc
        · cases hc
        · split at hc
          · cases hc
          · rename_i hl
            split at hc
            · cases hc; exact hl rfl
            · cases hc

/-! ## The choices that are open -/

/-- The numbers of alternatives of the choices of `W` without an entry in `D`. -/
def sizes (D : DecisionMap) : World → List Nat
  | [] => []
  | (i, n) :: W => match D.lookup i with
    | none => n :: sizes D W
    | some _ => sizes D W

theorem sizes_open {D : DecisionMap} {i : ID} (h : D.lookup i = none) (n : Nat) (W : World) :
    sizes D ((i, n) :: W) = n :: sizes D W := by simp only [sizes, h]

theorem sizes_done {D : DecisionMap} {i : ID} {d : Decision} (h : D.lookup i = some d) (n : Nat) (W : World) :
    sizes D ((i, n) :: W) = sizes D W := by simp only [sizes, h]

theorem sizes_skip {D : DecisionMap} {i : ID} (d : Decision) : ∀ {W : World}, i ∉ W.map Prod.fst →
    sizes ((i, d) :: D) W = sizes D W
  | [], _ => rfl
  | (j, n) :: W, h => by
    have hj : j ≠ i := fun e => h (e ▸ List.mem_cons_self)
    simp only [sizes, Grows.lookup_cons_ne hj, sizes_skip d fun h' => h (List.mem_cons_of_mem _ h')]

/-- An entry for an open choice takes exactly its number away. -/
theorem sizes_take {D : DecisionMap} {i : ID} {n : Nat} (d : Decision) (hi : D.lookup i = none) : ∀ {W : World},
    (W.map Prod.fst).Nodup → (i, n) ∈ W → (sizes D W).Perm (n :: sizes ((i, d) :: D) W)
  | [], _, h => nomatch h
  | (j, m) :: W, hW, h => by
    rw [List.map_cons, List.nodup_cons] at hW
    rcases List.mem_cons.mp h with e | h
    · cases e
      rw [sizes_open hi, sizes_done (Grows.lookup_cons_self i d D), sizes_skip d hW.1]
    · have hj : j ≠ i := fun e => hW.1 (e ▸ List.mem_map_of_mem (f := Prod.fst) (a := (i, n)) h)
      have ih := sizes_take d hi hW.2 h
      cases hl : D.lookup j with
      | none =>
        rw [sizes_open hl, sizes_open ((Grows.lookup_cons_ne hj d D).trans hl)]
        exact (ih.cons m).trans (.swap _ _ _)
      | some =>
        rw [sizes_done hl, sizes_done ((Grows.lookup_cons_ne hj d D).trans hl)]
        exact ih

/-- What the choices that `D` leaves open can still cost. -/
def rest (W : World) (D : DecisionMap) : Nat := most (sizes D W)

section World

variable {W : World} (hW : (W.map Prod.fst).Nodup) (hpos : ∀ e ∈ W, 0 < e.2)
include hW

theorem rest_ask {D : DecisionMap} {i : ID} {n : Nat} (d : Decision) (hi : D.lookup i = none) (hm : (i, n) ∈ W) :
    1 + n * rest W ((i, d) :: D) ≤ rest W D := by
  unfold rest; rw [most_perm (sizes_take d hi hW hm)]; exact most_cons _ _

include hpos

theorem rest_fix {D : DecisionMap} {i : ID} {n : Nat} (d : Decision) (hi : D.lookup i = none) (hm : (i, n) ∈ W) :
    1 + rest W ((i, d) :: D) ≤ rest W D := by
  unfold rest; rw [most_perm (sizes_take d hi hW hm)]; exact most_fix (hpos _ hm) _

/-- **A map that grows leaves less to do**, by one for each new entry. -/
theorem rest_grows {D E : DecisionMap} (h : Grows D E) : Linked W E → E = D ∨ 1 + rest W E ≤ rest W D := by
  induction h with
  | refl => exact fun _ => .inl rfl
  | @step E i d _ hi ih =>
    intro hE
    have hm : ∃ n, (i, n) ∈ W := by
      rcases hE _ List.mem_cons_self with ⟨_, n, _, h, _⟩ | ⟨_, n, _, h, _⟩ <;> exact ⟨n, h⟩
    obtain ⟨n, hm⟩ := hm
    have hs := rest_fix hW hpos d hi hm
    rcases ih fun e he => hE e (List.mem_cons_of_mem _ he) with rfl | h
    · exact .inr hs
    · exact .inr (Nat.le_trans hs (Nat.le_trans (Nat.le_add_left _ 1) h))

variable (hR : Roots W)
include hR

/-- **A term within a world takes at most as many nodes as the largest tree over its open choices.** No bound on the depth of
the term or on its fuel; failed nodes and steps of guards are counted. -/
theorem within_takes {t : Bool.L} (ht : Within W t) {D : DecisionMap} (hD : Linked W D) : Takes t [D] (rest W D) := by
  have go : ∀ (N : Nat) (D : DecisionMap), Linked W D → rest W D ≤ N → Takes t [D] (rest W D) := by
    intro N
    induction N with
    | zero => exact fun D _ h => absurd (Nat.lt_of_lt_of_le (most_pos _) h) (Nat.lt_irrefl 0)
    | succ N ih =>
      intro D hD h
      have hp : Hands W (Normalize.probe D t) := probe_hands hW hR hD ht
      have ho := OpenSteps.probe_open D t
      have stop : kids t D = [] → Takes t [D] (rest W D) := fun hk =>
        .cons (m := 0) (n := 0) (hk ▸ .nil 0) (.nil 0) (most_pos _)
      cases hq : Normalize.probe D t with
      | need i ars =>
        rw [hq] at hp ho
        obtain ⟨n, hi, rfl⟩ := hp
        have len : ∀ m k : Nat, (branchMaps i D k (List.replicate m 0)).length = m := by
          intro m
          induction m with
          | zero => exact fun _ => rfl
          | succ m ih => exact fun k => congrArg (· + 1) (ih (k + 1))
        -- The bound of a child doesn't depend on its alternative.
        have same : ∀ d, rest W ((i, d) :: D) = rest W ((i, .ctor 0 0) :: D) := fun d =>
          most_perm ((sizes_take d ho hW hi).symm.trans (sizes_take _ ho hW hi)).cons_inv
        have hr := rest_ask hW (.ctor 0 0) ho hi
        have hc : rest W ((i, .ctor 0 0) :: D) ≤ N := Nat.le_trans (Nat.le_mul_of_pos_left _ (hpos _ hi))
          (Nat.le_of_succ_le_succ (Nat.le_trans (Nat.le_of_eq (Nat.add_comm _ 1)) (Nat.le_trans hr h)))
        refine .cons (m := n * rest W ((i, .ctor 0 0) :: D)) (n := 0) ?_ (.nil 0) (by rw [Nat.add_zero, Nat.add_comm]; exact hr)
        rw [show kids t D = branchMaps i D 0 (List.replicate n 0) from congrArg (children D) hq]
        have := Takes.each (t := t) (c := rest W ((i, .ctor 0 0) :: D)) (q := branchMaps i D 0 (List.replicate n 0))
          fun E hE => by
            have hl := branchMaps_linked hi hD n 0 (Nat.zero_add n) _ hE
            obtain ⟨j, _, _, rfl⟩ := mem_branches hE
            rw [← same (.ctor j 0)] at hc ⊢
            exact ih _ hl hc
        rwa [len] at this
      | assume i D' =>
        have hk : kids t D = [D'] := congrArg (children D) hq
        rw [hq] at hp ho
        have hg : D' ≠ D := by
          rintro rfl
          exact probe_moves hq
        have hr := (rest_grows hW hpos ho hp).resolve_left hg
        refine .cons (m := rest W D') (n := 0) ?_ (.nil 0) (by rw [Nat.add_zero, Nat.add_comm]; exact hr)
        rw [hk]
        exact ih D' hp (Nat.le_of_succ_le_succ (Nat.le_trans (Nat.le_of_eq (Nat.add_comm _ 1)) (Nat.le_trans hr h)))
      | value | fail | cut => exact stop (congrArg (children D) hq)
  exact go _ D hD (Nat.le_refl _)

end World

theorem linked_mono {W W' : World} (hs : ∀ e ∈ W, e ∈ W') {D : DecisionMap} (h : Linked W D) : Linked W' D := fun e he =>
  (h e he).elim (fun ⟨k, n, h₁, h₂, h₃⟩ => .inl ⟨k, n, h₁, hs _ h₂, h₃⟩) fun ⟨j, n, h₁, h₂, h₃⟩ =>
    .inr ⟨j, n, h₁, hs _ h₂, hs _ h₃⟩

theorem within_mono {W W' : World} (hs : ∀ e ∈ W, e ∈ W') {t : Bool.L} (h : Within W t) : Within W' t := by
  induction h with
  | false => exact .false
  | true => exact .true
  | choice hi _ ih => exact .choice (hs _ hi) ih
  | fail => exact .fail
  | hole hi => exact .hole (hs _ hi)
  | guard hc _ ih => exact .guard (fun bs e => linked_mono hs (hc bs e)) ih
  | cut => exact .cut

/-! ## An alternative at the head -/

theorem canon_self {D : DecisionMap} {p : Path} (h : ∀ j, D.lookup (.prog p) ≠ some (.alias j)) :
    D.canon (.prog p) = .prog p := by
  unfold DecisionMap.canon
  split
  · show DecisionMap.canonLook D _ (.prog p) = _
    unfold DecisionMap.canonLook
    split
    · exact absurd ‹_› (h _)
    · rfl
  · rfl

/-- After its choice was decided, an alternative is searched like the side that was taken. -/
theorem probe_decided {D E : DecisionMap} {p : Path} {k n : Nat} (hk : k < n) (alts : Nat → Bool.L)
    (h : D.lookup (.prog p) = some (.ctor k 0)) (hE : Grows D E) :
    Bool.L.probe E (.choice (.prog p) (List.replicate n 0) alts) = Bool.L.probe E (alts k) := by
  have hl := hE.lookup h
  have : nth (List.replicate n 0) k = some 0 := by
    clear h hl
    induction n generalizing k with
    | zero => exact absurd hk (Nat.not_lt_zero _)
    | succ n ih => cases k with
      | zero => rfl
      | succ k => exact ih (Nat.lt_of_succ_lt_succ hk)
  simp only [Bool.L.probe, canon_self (fun j e => by rw [hl] at e; cases e), hl, Decision.pick, this, ite_true]

/-- **An alternative adds the work of its two sides**, and one node. -/
theorem takes_or {D : DecisionMap} {p : Path} {alts : Nat → Bool.L} {m n : Nat} (h : D.lookup (.prog p) = none)
    (h₀ : Takes (alts 0) [(.prog p, .ctor 0 0) :: D] m) (h₁ : Takes (alts 1) [(.prog p, .ctor 1 0) :: D] n) :
    Takes (.choice (.prog p) [0, 0] alts : Bool.L) [D] (1 + (m + n)) := by
  have hq : Normalize.probe D (.choice (.prog p) [0, 0] alts : Bool.L) = .need (.prog p) [0, 0] := by
    show Bool.L.probe D _ = _
    simp only [Bool.L.probe, canon_self (fun j e => by rw [h] at e; cases e), h]
  have side : ∀ {k N : Nat}, k < 2 → Takes (alts k) [(.prog p, .ctor k 0) :: D] N →
      Takes (.choice (.prog p) [0, 0] alts : Bool.L) [(.prog p, .ctor k 0) :: D] N := fun hk h => h.congr fun D' hD' E hE => by
    cases List.mem_singleton.mp hD'
    exact probe_decided (n := 2) hk alts (Grows.lookup_cons_self _ _ D) hE
  refine .cons (m := m + n) (n := 0) ?_ (.nil 0) (Nat.le_of_eq (Nat.add_comm _ 1))
  rw [show kids _ D = [(.prog p, .ctor 0 0) :: D, (.prog p, .ctor 1 0) :: D] from congrArg (children D) hq]
  exact (side Nat.zero_lt_two h₀).append (side Nat.one_lt_two h₁)

/-! ## The bound of a source program -/

/-- **The nodes that `p` can need** if its variables may ask the draws `O`. An alternative at the head adds its sides, and a
`let` hands its draws on. Below any other head all draws may be asked on one path. -/
def need : {Γ : Nat} → List (Nat × Nat) → Src Γ → Nat
  | _, O, .or _ a b => 1 + (need O a + need O b)
  | _, O, .bind e body => need (O ++ e.draws) body
  | _, O, p => most ((O ++ p.draws).map Prod.snd)

section Source

variable {ι : Names}

theorem lookup_absent {D : DecisionMap} {i : ID} (h : ∀ d, (i, d) ∉ D) : D.lookup i = none := by
  cases hl : D.lookup i with
  | none => rfl
  | some d => exact absurd (DecisionMap.lookup_mem hl) (h d)

/-- A map over the draws `S` has nothing for a label outside `S`. -/
theorem lookup_outside {S : List (Nat × Nat)} {D : DecisionMap} (hD : Linked (Src.worldOf ι S) D) {k : Nat}
    (hk : k ∉ S.map Prod.fst) : D.lookup (ι.id k) = none := by
  refine lookup_absent fun d hd => hk ?_
  have : ∃ n, (ι.id k, n) ∈ Src.worldOf ι S := by
    rcases hD _ hd with ⟨_, n, _, h, _⟩ | ⟨_, n, _, h, _⟩ <;> exact ⟨n, h⟩
  obtain ⟨n, h⟩ := this
  obtain ⟨e, he, e'⟩ := List.mem_map.mp h
  exact ι.id_inj (congrArg Prod.fst e') ▸ List.mem_map_of_mem he

theorem sizes_append (D : DecisionMap) : ∀ W W' : World, sizes D (W ++ W') = sizes D W ++ sizes D W'
  | [], _ => rfl
  | (i, n) :: W, W' => by
    simp only [List.cons_append, sizes, sizes_append D W W']
    split <;> rfl

theorem sizes_all {D : DecisionMap} : ∀ {l : List (Nat × Nat)}, (∀ k ∈ l.map Prod.fst, D.lookup (ι.id k) = none) →
    sizes D (Src.worldOf ι l) = l.map Prod.snd
  | [], _ => rfl
  | (k, n) :: l, h => by
    show sizes D ((ι.id k, n) :: Src.worldOf ι l) = _
    rw [sizes_open (h k List.mem_cons_self), sizes_all fun j hj => h j (List.mem_cons_of_mem _ hj)]; rfl

theorem sizes_none {D : DecisionMap} : ∀ {l : List (Nat × Nat)}, (∀ k ∈ l.map Prod.fst, D.lookup (ι.id k) ≠ none) →
    sizes D (Src.worldOf ι l) = []
  | [], _ => rfl
  | (k, n) :: l, h => by
    show sizes D ((ι.id k, n) :: Src.worldOf ι l) = _
    cases hl : D.lookup (ι.id k) with
    | none => exact absurd hl (h k List.mem_cons_self)
    | some => rw [sizes_done hl]; exact sizes_none fun j hj => h j (List.mem_cons_of_mem _ hj)

theorem draws_pos {Γ : Nat} (p : Src Γ) : ∀ d ∈ p.draws, 0 < d.2 := fun _ hd =>
  Src.world_pos (ι := .top) p _ (List.mem_map_of_mem hd)

/-- The state of the search below some alternatives at the head: `S` are the draws that are decided, `O` those that the
variables may ask. -/
structure Below (ι : Names) (S O : List (Nat × Nat)) {Γ : Nat} (env : Fin Γ → Bool.L) (D : DecisionMap) : Prop where
  linked : Linked (Src.worldOf ι S) D
  decided : ∀ k ∈ S.map Prod.fst, D.lookup (ι.id k) ≠ none
  env : ∀ x, Within (Src.worldOf ι O) (env x)
  pos : ∀ d ∈ S ++ O, 0 < d.2

theorem worldOf_mem {l l' : List (Nat × Nat)} (h : ∀ d ∈ l, d ∈ l') : ∀ e ∈ Src.worldOf ι l, e ∈ Src.worldOf ι l' :=
  fun _ he => let ⟨_, hd, e⟩ := List.mem_map.mp he; e ▸ List.mem_map_of_mem (h _ hd)

/-- The bound of the world, for any program. -/
theorem all_takes (n : Nat) {Γ : Nat} (p : Src Γ) {S O : List (Nat × Nat)} {env : Fin Γ → Bool.L} {D : DecisionMap}
    (h : Below ι S O env D) (hn : ((S ++ (O ++ p.draws)).map Prod.fst).Nodup) :
    Takes (p.lift ι n env) [D] (most ((O ++ p.draws).map Prod.snd)) := by
  have hp : ∀ e ∈ Src.worldOf ι (S ++ (O ++ p.draws)), 0 < e.2 := by
    intro e he
    obtain ⟨d, hd, rfl⟩ := List.mem_map.mp he
    rcases List.mem_append.mp hd with hd | hd
    · exact h.pos d (List.mem_append_left _ hd)
    · rcases List.mem_append.mp hd with hd | hd
      · exact h.pos d (List.mem_append_right _ hd)
      · exact draws_pos p d hd
  have hR : Roots (Src.worldOf ι (S ++ (O ++ p.draws))) := fun _ he =>
    let ⟨_, _, e⟩ := List.mem_map.mp he
    ⟨_, (congrArg Prod.fst e).symm⟩
  have ht : Within (Src.worldOf ι (S ++ (O ++ p.draws))) (p.lift ι n env) :=
    Src.lift_within n p (worldOf_mem fun d hd => List.mem_append_right _ (List.mem_append_right _ hd)) fun x =>
      within_mono (worldOf_mem fun d hd => List.mem_append_right _ (List.mem_append_left _ hd)) (h.env x)
  have := within_takes (Src.worldOf_nodup hn) hp hR ht (linked_mono (worldOf_mem fun _ hd => List.mem_append_left _ hd) h.linked)
  unfold rest at this
  rw [List.map_append, List.nodup_append] at hn
  rwa [Src.worldOf_append, sizes_append, sizes_none h.decided, List.nil_append,
    sizes_all fun k hk => lookup_outside h.linked fun hk' => hn.2.2 k hk' k hk rfl] at this

/-- **The search of a program takes at most `need`**, at every fuel. -/
theorem need_takes (n : Nat) {Γ : Nat} (p : Src Γ) : ∀ {S O : List (Nat × Nat)} {env : Fin Γ → Bool.L} {D : DecisionMap},
    Below ι S O env D → ((S ++ (O ++ p.draws)).map Prod.fst).Nodup → Takes (p.lift ι n env) [D] (need O p) := by
  have sub : ∀ {l l' : List (Nat × Nat)}, l.Sublist l' → (l'.map Prod.fst).Nodup → (l.map Prod.fst).Nodup :=
    fun h hn => hn.sublist (h.map _)
  induction p with
  | or k a b iha ihb =>
    intro S O env D h hn
    have hn' : (((S ++ [(k, 2)]) ++ (O ++ (a.draws ++ b.draws))).map Prod.fst).Nodup := by
      refine (List.Perm.nodup_iff (List.Perm.map _ ?_)).mpr hn
      show (S ++ [(k, 2)] ++ (O ++ (a.draws ++ b.draws))).Perm (S ++ (O ++ ([(k, 2)] ++ (a.draws ++ b.draws))))
      rw [List.append_assoc]
      refine .append_left S ?_
      rw [← List.append_assoc, ← List.append_assoc O]
      exact .append_right _ List.perm_append_comm
    have hk : D.lookup (ι.id k) = none := by
      refine lookup_outside h.linked fun hk => ?_
      rw [List.map_append, List.map_append, List.append_assoc, List.nodup_append] at hn'
      exact hn'.2.2 k hk k List.mem_cons_self rfl
    have side : ∀ q, q < 2 → Below ι (S ++ [(k, 2)]) O env ((ι.id k, .ctor q 0) :: D) := fun q hq => by
      refine ⟨?_, fun j hj => ?_, h.env, fun d hd => ?_⟩
      · rw [Src.worldOf_append]
        exact linked_cons (linked_test (List.mem_append_right _ (List.mem_singleton_self _)) hq)
          (linked_mono (fun _ he => List.mem_append_left _ he) h.linked)
      · rcases Decidable.em (j = k) with rfl | hjk
        · rw [Grows.lookup_cons_self]; exact fun e => nomatch e
        · rw [Grows.lookup_cons_ne fun e => hjk (ι.id_inj e)]
          rw [List.map_append] at hj
          exact h.decided j ((List.mem_append.mp hj).resolve_right fun hj => hjk (List.mem_singleton.mp hj))
      · rcases List.mem_append.mp hd with hd | hd
        · rcases List.mem_append.mp hd with hd | hd
          · exact h.pos d (List.mem_append_left _ hd)
          · cases List.mem_singleton.mp hd; exact Nat.zero_lt_two
        · exact h.pos d (List.mem_append_right _ hd)
    exact takes_or hk
      (iha (side 0 Nat.zero_lt_two) (sub (.append (.refl _) (.append (.refl _) (List.sublist_append_left _ _))) hn'))
      (ihb (side 1 Nat.one_lt_two) (sub (.append (.refl _) (.append (.refl _) (List.sublist_append_right _ _))) hn'))
  | bind e body _ ihb =>
    intro S O env D h hn
    have hn' : ((S ++ ((O ++ e.draws) ++ body.draws)).map Prod.fst).Nodup := by rw [List.append_assoc O]; exact hn
    refine ihb ⟨h.linked, h.decided, push_all ?_ fun x => ?_, fun d hd => ?_⟩ hn'
    · exact Src.lift_within n e (worldOf_mem fun d hd => List.mem_append_right _ hd) fun x =>
        within_mono (worldOf_mem fun _ hd => List.mem_append_left _ hd) (h.env x)
    · exact within_mono (worldOf_mem fun _ hd => List.mem_append_left _ hd) (h.env x)
    · rw [← List.append_assoc] at hd
      exact (List.mem_append.mp hd).elim (h.pos d) (draws_pos e d)
  | _ => exact fun h hn => all_takes n _ h hn

end Source

/-! ## The budget -/

open Src (Fresh world ways)

/-- **A node budget for a program**, computed from its text. -/
def nodes (p : Src 0) : Nat := need [] p

theorem root_takes {p : Src 0} (hF : Fresh p) (n : Nat) : Takes (p.run n Supply.root) [[]] (nodes p) :=
  need_takes (ι := .top) n p (S := []) (O := []) (env := nobody)
    ⟨linked_nil _, (fun _ h => nomatch h), (fun x => nomatch x), (fun _ h => nomatch h)⟩ hF

/-- **The budget suffices, at every fuel**: the run isn't cut by it. Only fresh labels are assumed. The result may be an
unread unknown, and fuel may still cut a path. -/
theorem nodes_enough {p : Src 0} (hF : Fresh p) (n : Nat) {budget : Nat} (hb : nodes p ≤ budget) :
    (searchAt p.run n budget).flags.budgetCut = false :=
  takes_enough (root_takes hF n) hb

/-- **The runtime never reports more nodes**, whatever its budget. -/
theorem nodes_visited {p : Src 0} (hF : Fresh p) (n budget : Nat) : (searchAt p.run n budget).nodes ≤ nodes p := by
  have := takes_nodes _ budget [[]] [] ⟨[], Flags.none, 0⟩ (root_takes hF n)
  rwa [Nat.zero_add] at this

/-- **REP31's count with a budget from the source.** Fresh labels and a result that is read: the shares of the answers `v`
of one round add up to the number of ways in which the source gives `v`. No premise is about the run. -/
theorem count_nodes {p : Src 0} (hF : Fresh p) (hS : p.settled = true) (n : Nat) {budget : Nat} (hb : nodes p ≤ budget)
    (v : Bool) : ways p v = shares (world .top p) (occurrences bit v (searchAt p.run (n + 1) budget).answers) :=
  Src.count_ways hF hS (nodes_enough hF (n + 1) hb) v

end Cleap.REP36
