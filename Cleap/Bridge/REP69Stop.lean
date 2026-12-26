import Cleap.Bridge.REP59Interval

/-!
# Cleap.Bridge.REP69Stop: a count that stops when nothing is left to count (step REP69, an experiment)

doc/TASK-LEAN-AFTER-811.md, "REP69"; doc/DESIGN.md D12, D23, D24, Q22; doc/reports/REPORT-REP69.md. Step REP59 shows that a count
is exact once each waiting path stands for no assignment, although the runtime's reply says that the budget was exceeded. This is
a client that uses it.

* `count W g P n budget` searches as the runtime does. It weighs each path once, when the path enters the queue, and keeps the
  total of the queue. It stops when that total is 0, or when the budget is spent.
* **`count_reply`**: its reply is the runtime's, for the budget that it used. The flag for the node budget is the raw one, so it
  says whether paths still wait. `exact` is a second and separate answer.
* **`count_first`**: it stops at the first moment at which nothing is left to count.
* **`count_exact`**: when it stops so, its numbers are the assignments with each value, and those of the runtime's search at every
  budget from there on. **`count_more`**: a larger budget gives the same result, with the same number of nodes.
* **`count_sizes`, `count_looks`**: the cost. One weighing for each node and each path that waits at the end, and in each at
  least one look for each unknown of the world.
* **`count_full`**: if every type inside the world has a value, it never stops before the runtime. Then all of this is overhead.
* **`nothing_new`**: a search that goes on finds no answer for an assignment that hasn't got one. It may find more answers.

All of this is about one round, at one fuel. **No command, rule or table reads this module**, and the runtime's search is
unchanged.
-/

namespace Cleap.REP69

open KicsLean Cleap.REP24 Cleap.REP51 Cleap.REP59
open Cleap.REP37 (val val_coherent)

/-! ## What weighing a path costs -/

/-- The looks into the path that `leavesAt` takes: one for each place that it reaches. -/
def looksAt (D : DecisionMap) : {k : REP41.Kind} → REP41.Ty k → Loc k → Nat
  | _, .data cs, i => 1 + match D.lookup i with
    | none => 0
    | some (.alias _) => 0
    | some (.ctor k _) => looksAt D cs (i, k)
  | _, .none, _ => 0
  | _, .alt fs _, (i, 0) => looksAt D fs (i, 0)
  | _, .alt _ cs, (i, k + 1) => looksAt D cs (i, k)
  | _, .nil, _ => 0
  | _, .field t fs, (i, q) => looksAt D t (.arg q i) + looksAt D fs (i, q + 1)

/-- The looks into a path that its weight takes. -/
def looks (D : DecisionMap) : REP51.World → Nat
  | [] => 0
  | (p, t) :: W => looksAt D t (.prog p) + looks D W

/-- At least one for each unknown of the world, whether the program uses it or not. -/
theorem looks_world (D : DecisionMap) : ∀ W : REP51.World, W.length ≤ looks D W
  | [] => Nat.le_refl _
  | (p, .data cs) :: W => by
    have := looks_world D W
    show W.length + 1 ≤ (1 + _) + looks D W
    omega

/-! ## The client -/

/-- A path with its weight, the number of assignments that it stands for. -/
abbrev Weighed := Nat × DecisionMap

def weigh (W : REP51.World) (D : DecisionMap) : Weighed := (REP51.size W D, D)

/-- The client's state: the runtime's queue with weights, their total, the cost so far, and the runtime's reply so far. -/
structure State where
  front : List Weighed
  back : List Weighed
  /-- The total weight of the queue. -/
  wait : Nat
  /-- The paths that were weighed. -/
  sizes : Nat
  /-- The looks that this took. -/
  looks : Nat
  raw : Result Bool.L

namespace State

/-- The waiting paths, the next one first. -/
def queue (s : State) : List DecisionMap := (s.front ++ s.back.reverse).map Prod.snd

/-- The runtime's reply, if its budget were spent now. -/
def reply (s : State) : Result Bool.L :=
  if s.queue.isEmpty then s.raw else { s.raw with flags := { s.raw.flags with budgetCut := true } }

/-- One node of the search. The children are weighed, and the weight of the node leaves the total. -/
def move (W : REP51.World) (t : Bool.L) (s : State) (x : Weighed) (front back : List Weighed) : State :=
  let v := visit t x.2 s.raw
  let ws := v.1.map (weigh W)
  { front, back := ws.reverse ++ back, wait := s.wait - x.1 + (ws.map Prod.fst).sum, sizes := s.sizes + v.1.length,
    looks := s.looks + (v.1.map (REP69.looks · W)).sum, raw := v.2 }

end State

/-- **The search that stops when nothing is left to count.** -/
def go (W : REP51.World) (t : Bool.L) : Nat → State → State
  | 0, s => s
  | b + 1, s => if s.wait = 0 then s else match s.front with
    | x :: front => go W t b (s.move W t x front s.back)
    | [] => match s.back.reverse with
      | [] => s
      | x :: front => go W t b (s.move W t x front [])

/-- The root is the first path. -/
def start (W : REP51.World) : State := ⟨[weigh W []], [], REP51.size W [], 1, looks [] W, ⟨[], Flags.none, 0⟩⟩

/-- What the client returns. -/
structure Count where
  /-- The runtime's reply for the nodes that were visited, with its raw flags. -/
  reply : Result Bool.L
  /-- The assignments of the answers with each value. -/
  low : Bool → Nat
  /-- The assignments that still wait. -/
  wait : Nat
  sizes : Nat
  looks : Nat

/-- Whether the numbers are the final ones for this fuel. It isn't the runtime's flag. -/
def Count.exact (c : Count) : Bool := c.wait == 0

/-- **The client.** `g` reads the bit of an answer. -/
def count (W : REP51.World) (g : Answer Bool.L → Bool) (P : Program Bool.L) (n budget : Nat) : Count :=
  let s := go W (P n Supply.root) budget (start W)
  let reply := { s.reply with answers := s.reply.answers.reverse }
  ⟨reply, fun v => REP51.shares W (occurrences g v reply.answers), s.wait, s.sizes, s.looks⟩

/-! ## The state is that of the runtime -/

section Run

variable (W : REP51.World) (t : Bool.L)

/-- The books are right: each weight, their total, and the cost. -/
structure Ok (s : State) : Prop where
  weights : ∀ x ∈ s.front ++ s.back.reverse, x.1 = REP51.size W x.2
  wait : s.wait = mass W s.queue
  sizes : s.sizes = s.raw.nodes + s.queue.length
  looks : s.sizes * W.length ≤ s.looks
  raw : s.raw.flags.budgetCut = false

variable {W t}

theorem start_ok : Ok W (start W) where
  weights x hx := by cases List.mem_singleton.mp hx; rfl
  wait := (Nat.add_zero _).symm
  sizes := rfl
  looks := (Nat.one_mul _).symm ▸ looks_world [] W
  raw := rfl

theorem visit_nodes (D : DecisionMap) (r : Result Bool.L) : (visit t D r).2.nodes = r.nodes + 1 ∧
    (visit t D r).2.flags.budgetCut = r.flags.budgetCut := by
  show (record D r (Normalize.probe D t)).nodes = _ ∧ (record D r (Normalize.probe D t)).flags.budgetCut = _
  cases Normalize.probe D t <;> exact ⟨rfl, rfl⟩

theorem looks_sum : ∀ cs : List DecisionMap, cs.length * W.length ≤ (cs.map (looks · W)).sum
  | [] => by rw [List.length_nil, Nat.zero_mul]; exact Nat.zero_le _
  | D :: cs => by
    have := looks_sum cs
    have := looks_world D W
    show (cs.length + 1) * W.length ≤ looks D W + (cs.map (looks · W)).sum
    rw [Nat.succ_mul]; omega

theorem move_queue (s : State) (x : Weighed) (front back : List Weighed) :
    (s.move W t x front back).queue = (front ++ back.reverse).map Prod.snd ++ (visit t x.2 s.raw).1 := by
  have e : ∀ cs : List DecisionMap, (cs.map (weigh W)).map Prod.snd = cs := fun cs => by
    rw [List.map_map]; exact List.map_id _
  show (front ++ (((visit t x.2 s.raw).1.map (weigh W)).reverse ++ back).reverse).map Prod.snd = _
  rw [List.reverse_append, List.reverse_reverse, ← List.append_assoc, List.map_append, e]

theorem move_ok {s : State} (h : Ok W s) {x : Weighed} {front back : List Weighed}
    (e : s.front ++ s.back.reverse = x :: (front ++ back.reverse)) : Ok W (s.move W t x front back) := by
  have hq : s.queue = x.2 :: (front ++ back.reverse).map Prod.snd := congrArg (List.map Prod.snd) e
  have hx : x.1 = REP51.size W x.2 := h.weights x (e ▸ List.mem_cons_self)
  have hw : ((((visit t x.2 s.raw).1.map (weigh W)).map Prod.fst).sum) = mass W (visit t x.2 s.raw).1 := by
    rw [List.map_map]; rfl
  have hv := visit_nodes (t := t) x.2 s.raw
  refine ⟨fun y hy => ?_, ?_, ?_, ?_, hv.2.trans h.raw⟩
  · have hy : y ∈ front ++ (((visit t x.2 s.raw).1.map (weigh W)).reverse ++ back).reverse := hy
    rw [List.reverse_append, List.reverse_reverse, ← List.append_assoc] at hy
    rcases List.mem_append.mp hy with hy | hy
    · exact h.weights y (e ▸ List.mem_cons_of_mem _ hy)
    · obtain ⟨D, _, rfl⟩ := List.mem_map.mp hy; rfl
  · rw [move_queue, mass_append]
    show s.wait - x.1 + (((visit t x.2 s.raw).1.map (weigh W)).map Prod.fst).sum = _
    rw [hw, h.wait, hq, hx]
    show REP51.size W x.2 + mass W _ - _ + _ = _
    rw [Nat.add_sub_cancel_left]
  · rw [move_queue, List.length_append]
    show s.sizes + (visit t x.2 s.raw).1.length = (visit t x.2 s.raw).2.nodes + _
    rw [h.sizes, hv.1, hq, List.length_cons]; omega
  · show (s.sizes + (visit t x.2 s.raw).1.length) * W.length ≤
      s.looks + ((visit t x.2 s.raw).1.map (REP69.looks · W)).sum
    have := looks_sum (W := W) (visit t x.2 s.raw).1
    have := h.looks
    rw [Nat.add_mul]; omega

variable (W t) in
/-- The client's search from `s` is that of the runtime for some number `k` of nodes, and `k` is the first moment at which nothing
is left to count, or else the whole budget. -/
def Follows (b : Nat) (s : State) : Prop := ∃ k, k ≤ b ∧ (go W t b s).raw.nodes = s.raw.nodes + k ∧
  ((go W t b s).reply, (go W t b s).queue) = bfsRest t k (s.front.map Prod.snd) (s.back.map Prod.snd) s.raw ∧
  Ok W (go W t b s) ∧ ((go W t b s).wait = 0 ∨ k = b) ∧
  ∀ j, j < k → mass W (bfsRest t j (s.front.map Prod.snd) (s.back.map Prod.snd) s.raw).2 ≠ 0

/-- **What the client's search is**: the runtime's, stopped at the first moment at which nothing is left to count. -/
theorem go_follows : ∀ (b : Nat) (s : State), Ok W s → Follows W t b s := by
  have stop : ∀ s : State, (s.reply, s.queue) = bfsRest t 0 (s.front.map Prod.snd) (s.back.map Prod.snd) s.raw := by
    rintro ⟨front, back, w, z, l, r⟩
    cases front with
    | cons x front =>
      refine Prod.ext rfl ?_
      show ((x :: front) ++ back.reverse).map _ = (x :: front).map _ ++ (back.map _).reverse
      rw [List.map_append, List.map_reverse]
    | nil => cases back with
      | nil => rfl
      | cons x back =>
        have hq : (State.mk [] (x :: back) w z l r).queue = ((x :: back).map Prod.snd).reverse := List.map_reverse
        refine Prod.ext ?_ hq
        unfold State.reply
        rw [hq, List.map_cons, List.reverse_cons]
        cases (back.map Prod.snd).reverse <;> rfl
  intro b
  induction b with
  | zero => exact fun s h => ⟨0, Nat.le_refl _, rfl, stop s, h, .inr rfl, fun j hj => absurd hj (Nat.not_lt_zero j)⟩
  | succ b ih =>
    intro s h
    by_cases hw : s.wait = 0
    · have e : go W t (b + 1) s = s := by rw [go, ite_eq_left hw]
      unfold Follows
      rw [e]
      exact ⟨0, Nat.zero_le _, rfl, stop s, h, .inl hw, fun j hj => absurd hj (Nat.not_lt_zero j)⟩
    · -- One node, and then the rest. `front` and `back` are what is left of the queue.
      have next : ∀ (x : Weighed) (front back : List Weighed), s.front ++ s.back.reverse = x :: (front ++ back.reverse) →
          go W t (b + 1) s = go W t b (s.move W t x front back) →
          (∀ k, bfsRest t (k + 1) (s.front.map Prod.snd) (s.back.map Prod.snd) s.raw =
            bfsRest t k (front.map Prod.snd) (((s.move W t x front back).back).map Prod.snd) (visit t x.2 s.raw).2) →
          Follows W t (b + 1) s := by
        intro x front back e hg hr
        obtain ⟨k, hk, hn, hs, hok, hd, hf⟩ := ih (s.move W t x front back) (move_ok h e)
        refine ⟨k + 1, Nat.succ_le_succ hk, ?_, ?_, hg ▸ hok, ?_, fun j hj => ?_⟩
        · rw [hg, hn]
          show (visit t x.2 s.raw).2.nodes + k = _
          rw [(visit_nodes x.2 s.raw).1]; omega
        · rw [hg, hr]; exact hs
        · rw [hg]; exact hd.imp id (congrArg (· + 1))
        · cases j with
          | zero => rw [← stop s]; exact h.wait ▸ hw
          | succ j => rw [hr]; exact hf j (Nat.lt_of_succ_lt_succ hj)
      have back_snd : ∀ (cs : List DecisionMap) (back : List Weighed),
          ((cs.map (weigh W)).reverse ++ back).map Prod.snd = cs.reverse ++ back.map Prod.snd := fun cs back => by
        rw [List.map_append, List.map_reverse, List.map_map]; exact congrArg (List.reverse · ++ _) (List.map_id _)
      cases hf : s.front with
      | cons x front =>
        refine next x front s.back (by rw [hf]; rfl) (by rw [go, ite_eq_right hw, hf]) fun k => ?_
        rw [show (s.move W t x front s.back).back.map Prod.snd = _ from back_snd _ _, hf]; rfl
      | nil =>
        cases hb : s.back.reverse with
        | nil =>
          have : s.queue = [] := by unfold State.queue; rw [hf, hb]; rfl
          exact absurd (h.wait.trans (by rw [this]; rfl)) hw
        | cons x front =>
          refine next x front [] (by rw [hf, hb, List.reverse_nil, List.append_nil]; rfl)
            (by rw [go, ite_eq_right hw, hf]; dsimp only; rw [hb]) fun k => ?_
          rw [show (s.move W t x front []).back.map Prod.snd = _ from back_snd _ _, hf]
          show bfsRest t (k + 1) [] (s.back.map Prod.snd) s.raw = _
          rw [bfsRest, ← List.map_reverse, hb]
          exact congrArg (fun l => bfsRest t k _ l _) (List.append_nil _).symm

/-- A search that stopped so goes no further with more budget. -/
theorem go_more (c : Nat) : ∀ (b : Nat) (s : State), (go W t b s).wait = 0 → go W t (b + c) s = go W t b s
  | 0, s, h => by
    cases c with
    | zero => rfl
    | succ c =>
      have h : s.wait = 0 := h
      rw [Nat.zero_add]; exact ite_eq_left h
  | b + 1, s, h => by
    rw [Nat.succ_add, go, go]
    rw [go] at h
    split
    · rfl
    · next hw =>
      rw [ite_eq_right hw] at h
      split
      · next hf => rw [hf] at h; exact go_more c b _ h
      · next hf =>
        rw [hf] at h
        dsimp only at h
        split
        · rfl
        · next hb => rw [hb] at h; exact go_more c b _ h

end Run

/-! ## What the client returns -/

section Client

variable (W : REP51.World) (g : Answer Bool.L → Bool) (P : Program Bool.L) (n budget : Nat)

/-- All of it at once, for the number `k` of visited nodes. -/
theorem count_spec : ∃ k, k ≤ budget ∧ (count W g P n budget).reply = searchAt P n k ∧
    (count W g P n budget).reply.nodes = k ∧
    (count W g P n budget).wait = waiting W (P n Supply.root) k ∧ ((count W g P n budget).wait = 0 ∨ k = budget) ∧
    (∀ j, j < k → waiting W (P n Supply.root) j ≠ 0) ∧
    (count W g P n budget).sizes = k + (round (P n Supply.root) k).2.length ∧
    (count W g P n budget).sizes * W.length ≤ (count W g P n budget).looks := by
  obtain ⟨k, hk, hn, hs, hok, hd, hf⟩ := go_follows (t := P n Supply.root) budget (start W) start_ok
  have hr : ∀ j, bfsRest (P n Supply.root) j [[]] [] ⟨[], Flags.none, 0⟩ =
      (bfs (P n Supply.root) j [[]] [] ⟨[], Flags.none, 0⟩, (round (P n Supply.root) j).2) := fun j =>
    bfsRest_eq _ j _ _ _ .empty
  have hs' := hs.trans (hr k)
  have hq := (Prod.mk.inj hs').2
  have hn : (go W (P n Supply.root) budget (start W)).raw.nodes = k := hn.trans (Nat.zero_add k)
  refine ⟨k, hk, ?_, ?_, ?_, hd, fun j hj => ?_, ?_, hok.looks⟩
  · show ({ State.reply _ with answers := _ } : Result Bool.L) = searchAt P n k
    unfold searchAt
    rw [(Prod.mk.inj hs').1]
  · refine Eq.trans ?_ hn
    show (State.reply _).nodes = _
    unfold State.reply
    split <;> rfl
  · exact hok.wait.trans (congrArg (mass W) hq)
  · have := hf j hj
    rw [show (start W).front.map Prod.snd = [[]] from rfl, show (start W).back.map Prod.snd = [] from rfl] at this
    exact fun h => this ((congrArg (fun r : Result Bool.L × List DecisionMap => mass W r.2) (hr j)).trans h)
  · show State.sizes _ = _
    rw [hok.sizes, hn, hq]

/-- **The reply is the runtime's**, for the budget that the client used: answers, raw flags and number of nodes. -/
theorem count_reply : (count W g P n budget).reply = searchAt P n (count W g P n budget).reply.nodes ∧
    (count W g P n budget).reply.nodes ≤ budget := by
  obtain ⟨k, hk, hs, hn, _⟩ := count_spec W g P n budget
  rw [hn]; exact ⟨hs, hk⟩

/-- **It stops at the first moment** at which nothing is left to count, and otherwise when the budget is spent. -/
theorem count_first : (∀ j, j < (count W g P n budget).reply.nodes → waiting W (P n Supply.root) j ≠ 0) ∧
    ((count W g P n budget).exact = false → (count W g P n budget).reply.nodes = budget) := by
  obtain ⟨k, _, _, hn, _, hd, hf, _⟩ := count_spec W g P n budget
  rw [hn]
  exact ⟨hf, fun h => hd.elim (fun h' => by unfold Count.exact at h; rw [h'] at h; cases h) id⟩

/-- **The cost of the weights**: one weighing for each node and for each path that waits at the end. -/
theorem count_sizes : (count W g P n budget).sizes =
    (count W g P n budget).reply.nodes + (round (P n Supply.root) (count W g P n budget).reply.nodes).2.length := by
  obtain ⟨k, _, _, hn, _, _, _, hz, _⟩ := count_spec W g P n budget
  rw [hn]; exact hz

/-- Each weighing looks at least once for each unknown of the world. -/
theorem count_looks : (count W g P n budget).sizes * W.length ≤ (count W g P n budget).looks :=
  let ⟨_, _, _, _, _, _, _, _, h⟩ := count_spec W g P n budget
  h

/-- **More budget changes nothing** once the client says `exact`: the same numbers, reply and cost. -/
theorem count_more (h : (count W g P n budget).exact = true) {budget' : Nat} (hb : budget ≤ budget') :
    count W g P n budget' = count W g P n budget := by
  obtain ⟨c, rfl⟩ := Nat.exists_eq_add_of_le hb
  unfold count
  rw [go_more c budget (start W) (eq_of_beq h)]

variable {W g P n budget}

/-- The interval of step REP59 for the nodes that were visited: from `low v` to `low v + wait`. -/
theorem count_between (v : Bool) :
    between W g (P n Supply.root) (count W g P n budget).reply.nodes v =
      ⟨(count W g P n budget).low v, (count W g P n budget).low v + (count W g P n budget).wait⟩ := by
  obtain ⟨k, _, hs, hn, hw, _⟩ := count_spec W g P n budget
  have hl : (count W g P n budget).low v = REP51.shares W (occurrences g v (count W g P n budget).reply.answers) := rfl
  rw [hl, hn, hw, hs, ← measured_between]
  unfold measured
  rw [bfsRest_eq _ _ _ _ _ .empty]
  rfl

/-- **The count is exact**, at this fuel. If the client says so, `low v` is the number of assignments under which the program
means `v`, and the runtime's search gives the same number at every budget from here on. -/
theorem count_exact (hT : Typed W (P n Supply.root)) (h : (count W g P n budget).exact = true)
    (hg : Reads g (searchAt P n (count W g P n budget).reply.nodes).answers) (v : Bool) :
    (count W g P n budget).low v = REP51.valued W (P n Supply.root) v ∧
      ∀ c, (count W g P n budget).reply.nodes ≤ c →
        REP51.shares W (occurrences g v (searchAt P n c).answers) = (count W g P n budget).low v := by
  have hw : waiting W (P n Supply.root) (count W g P n budget).reply.nodes = 0 := by
    obtain ⟨k, _, _, hn, hw, _⟩ := count_spec W g P n budget
    rw [hn, ← hw]; exact eq_of_beq h
  have hg' : Reads g (round (P n Supply.root) (count W g P n budget).reply.nodes).1.answers := fun a ha =>
    hg a (by rw [(searchAt_round P n _).1]; exact List.mem_reverse.mpr ha)
  have hm := fun c hc => meet_exact hT (c := c) hw hc hg' v
  have hl : (count W g P n budget).low v = REP51.valued W (P n Supply.root) v :=
    (congrArg REP50.Between.low (count_between v)).symm.trans (congrArg REP50.Between.low (hm _ (Nat.le_refl _)))
  refine ⟨hl, fun c hc => ?_⟩
  rw [hl, (searchAt_round P n c).1]
  refine Eq.trans ?_ (congrArg REP50.Between.low (hm c hc))
  show _ = REP51.shares W _
  unfold REP51.shares occurrences
  rw [List.filter_reverse, List.map_reverse, List.sum_reverse]

/-- **What a longer search can't find**: an assignment that satisfies a later answer has an answer already, with the same value.
So the later answers are new only as terms. -/
theorem nothing_new (hT : Typed W (P n Supply.root)) (h : (count W g P n budget).exact = true) {c : Nat}
    (hg : Reads g (searchAt P n (count W g P n budget).reply.nodes).answers) (hc : Reads g (searchAt P n c).answers)
    {a : Answer Bool.L} (ha : a ∈ (searchAt P n c).answers) {x : REP41.Val (record W)} (hx : x ∈ REP41.all (record W))
    (hs : satB (val (assign x)) a.map = true) :
    ∃ a' ∈ (count W g P n budget).reply.answers, satB (val (assign x)) a'.map = true ∧ g a' = g a := by
  obtain ⟨k, _, hr, hn, hw, _⟩ := count_spec W g P n budget
  rw [hn] at hg
  rw [hr]
  have ha' := ha
  rw [(searchAt_round P n c).1] at ha'
  have hv : Semantics.sem (val (assign x)) (P n Supply.root) = .value (g a) := by
    rw [answer_sem hT.good c (List.mem_reverse.mp ha') (val_coherent _) ((satB_iff _ _).mp hs), hc a ha]
  rcases placed hT.good k (val_coherent _) hv with ⟨a', h₁, h₂, h₃⟩ | ⟨D, hD, hD'⟩
  · have h₁ : a' ∈ (searchAt P n k).answers := by rw [(searchAt_round P n k).1]; exact List.mem_reverse.mpr h₁
    exact ⟨a', h₁, (satB_iff _ _).mpr h₂, Sem.value.inj ((hg a' h₁ _).symm.trans h₃)⟩
  · obtain ⟨d, hd⟩ := round_nodes (P n Supply.root) k D (List.mem_append_right _ hD)
    have h₀ := (waiting_zero W _ k).mp (hw ▸ eq_of_beq h) D hD
    have := (size_zero_iff hT hd).mp h₀ x hx
    rw [(satB_iff _ _).mpr hD'] at this; cases this

end Client

/-! ## When it gains nothing -/

theorem bfsRest_more (t : Bool.L) (c : Nat) : ∀ (b : Nat) (front back : List DecisionMap) (r : Result Bool.L),
    (bfsRest t b front back r).2 = [] → bfsRest t (b + c) front back r = bfsRest t b front back r
  | 0, [], [], r, _ => by cases c <;> rfl
  | 0, _ :: _, _, _, h => nomatch h
  | 0, [], _ :: _, _, h => by
    have h : ([] : List DecisionMap) ++ (_ :: _).reverse = [] := h
    rw [List.nil_append, List.reverse_eq_nil_iff] at h; cases h
  | b + 1, D :: front, back, r, h => by rw [Nat.succ_add]; exact bfsRest_more t c b _ _ _ h
  | b + 1, [], back, r, h => by
    rw [Nat.succ_add, bfsRest, bfsRest]
    rw [bfsRest] at h
    split
    · rfl
    · next hb => rw [hb] at h; exact bfsRest_more t c b _ _ _ h

/-- **If every type inside the world has a value, the client is the runtime**: the same nodes, answers and flags at every budget.
The weights are then pure overhead. -/
theorem count_full {W : REP51.World} (hF : ∀ e ∈ W, full e.2 = true) (g : Answer Bool.L → Bool) (P : Program Bool.L)
    (n budget : Nat) : (count W g P n budget).reply = searchAt P n budget := by
  obtain ⟨k, hk, hs, _, hw, hd, _⟩ := count_spec W g P n budget
  rw [hs]
  rcases hd with hd | rfl
  · have hq : (round (P n Supply.root) k).2 = [] := by
      cases hq : (round (P n Supply.root) k).2 with
      | nil => rfl
      | cons D rest =>
        exact absurd ((waiting_zero W _ k).mp (hw ▸ hd) D (hq ▸ List.mem_cons_self)) (Nat.ne_of_gt (size_pos hF))
    obtain ⟨c, rfl⟩ := Nat.exists_eq_add_of_le hk
    have hr := fun j => bfsRest_eq (P n Supply.root) j [[]] [] ⟨[], Flags.none, 0⟩ .empty
    have := bfsRest_more (P n Supply.root) c k [[]] [] ⟨[], Flags.none, 0⟩ (by rw [hr]; exact hq)
    rw [hr, hr] at this
    unfold searchAt
    rw [(Prod.mk.inj this).1]
  · rfl

end Cleap.REP69
