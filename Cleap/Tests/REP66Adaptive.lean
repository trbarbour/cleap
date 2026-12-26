import Cleap.Bridge.REP66Shared
import Cleap.Bridge.REP66Tester
import Cleap.Tests.REP58Join

/-!
# Cleap.Tests.REP66Adaptive: a client that chooses its next test from what it has seen (step REP66)

doc/TASK-LEAN-AFTER-811.md; results in doc/reports/REPORT-REP66.md. Step REP58 shows that a fixed family of tests needs 57
orders for
four shared fields. Here the tester chooses each order after the reports on the earlier ones. The cost is the number of orders
that it
asks in the worst case.

* **Reports of agreement only** (`Correct`). `adaptive_least`: a correct tester asks at least 57 orders, already when the two
  pieces are
  equal. `adaptive_minimum`: 57 is exact.
* **Reports of what the two pieces do** (`Judges`). `Respects` says what is used of such a report: pieces that agree in an
  order give
  the same one. **`shared`**: one environment and one left piece, and for each set of fields a right piece that differs only
  when exactly
  these fields come before the result. **`seeing_least`**: so 16 orders are needed. `seeing_enough`: 57 are enough. The exact
  number is open.
  `trees_bounds`: the same with the trees of step REP38 themselves as reports.
  `sharing_bound` says what a better lower bound needs.
* **A case that separates the two**: the twelve witnesses of step REP47. `known_least`: with reports of agreement a tester
  needs 10 orders.
  **`known_two`**: a tester that sees what the pieces do needs 2.
-/

namespace Cleap.Tests.REP66Adaptive

open Cleap.REP66
open Cleap.Trace Cleap.Trace.Obs Cleap.Trace.Obs.FieldsEnv Cleap.Trace.Obs.Coins
open Cleap.Tests.REP38Four Cleap.Tests.REP47Groups Cleap.Tests.REP58Join

attribute [-instance] Fin.instLinearOrderPackage

variable {c : Ty}

/-- **No client tells the two pieces apart.** -/
def Same (d : Tm [] c) (e e' : Tm [.shared c] .bit) : Prop :=
  ∀ {b : Ty} (t : Tm [.shared .bit, .shared c] b), Agree (.letS d (.letS e t)) (.letS d (.letS e' t))

theorem same_iff_full (h : Four c) {d : Tm [] c} {e e' : Tm [.shared c] .bit} :
    Same d e e' ↔ ∀ o ∈ full c, SameOn d e e' (order o.1 o.2) :=
  ⟨fun hs o _ => order_of_clients hs o.1 o.2, fun hs => full_decides h d e e' hs⟩

/-- The tester asks for orders of the 168 only. -/
def Asks {α : Type} (T : Tester (Order c) α) : Prop := ∀ v, ∀ o ∈ T.path v, o ∈ full c

/-! ## Reports of agreement only -/

/-- `v` says in which orders the pieces agree. -/
def Tells (v : Order c → Bool) (d : Tm [] c) (e e' : Tm [.shared c] .bit) : Prop :=
  ∀ o ∈ full c, v o = true ↔ SameOn d e e' (order o.1 o.2)

/-- **The verdict is right** for all environments and pieces. -/
structure Correct (T : Tester (Order c) Bool) : Prop where
  asks : Asks T
  right : ∀ d e e' v, Tells v d e e' → (T.run v = true ↔ Same d e e')

/-- The path without any difference has an order of each group. -/
theorem path_hits (h : Four c) {T : Tester (Order c) Bool} (hT : Correct T) : Hits (T.path fun _ => true) := by
  intro r hr
  obtain ⟨d, e, e', he⟩ := witness h hr
  obtain ⟨o, ho, hs⟩ := forced h (fun _ h => h) (full_decides h) hr
  have equal : T.run (fun _ => true) = true := by
    refine (hT.right (env fun _ => .out true) (Coins.Piece.out true).tm (Coins.Piece.out true).tm _ fun o _ => ?_).mpr ?_
    · exact ⟨fun _ => (same_iff ..).mpr rfl, fun _ => rfl⟩
    · exact (same_iff_full h).mpr fun o _ => (same_iff ..).mpr rfl
  have told : Tells (fun o => !r.sees o) d e e' := fun o ho => by rw [he o ho, Bool.not_eq_true']
  refine T.meets_block (w := fun o => !r.sees o) (b := fun o => r.sees o = true) ?_ ?_
  · exact fun o _ hb => by rw [Bool.eq_false_iff.mpr hb]; rfl
  · intro e₁
    have := (he o ho).mp ((same_iff_full h).mp ((hT.right d e e' _ told).mp (e₁.trans equal)) o ho)
    rw [hs] at this
    cases this

/-- **Choosing the next order doesn't help** if the tester only learns whether the pieces agree. -/
theorem adaptive_least (h : Four c) {T : Tester (Order c) Bool} (hT : Correct T) : 57 ≤ (T.path fun _ => true).length :=
  least h (hT.asks _) ((decides_iff h (hT.asks _)).mpr (path_hits h hT))

/-- **57 is the exact cost.** -/
theorem adaptive_minimum (h : Four c) : (∃ T : Tester (Order c) Bool, Correct T ∧ ∀ v, (T.path v).length ≤ 57) ∧
    ∀ T : Tester (Order c) Bool, Correct T → ∃ v, 57 ≤ (T.path v).length := by
  obtain ⟨F, hl, hF, hd⟩ := (minimum h).1
  refine ⟨⟨.inOrder id F, ⟨fun v o ho => hF o ((Tester.inOrder_path id v F).2 o ho), fun d e e' v hv => ?_⟩, fun v =>
    hl ▸ (Tester.inOrder_path id v F).1⟩, fun T hT => ⟨_, adaptive_least h hT⟩⟩
  refine (Tester.inOrder_run id v F).trans ⟨fun hs => hd d e e' fun o ho => (hv o (hF o ho)).mp (hs o ho), fun hs o ho => ?_⟩
  exact (hv o (hF o ho)).mpr ((same_iff_full h).mp hs o (hF o ho))

/-! ## One environment, one left piece -/

/-- Each field waits for its own coin. -/
def waits : Fin 4 → Field := .wait

theorem owns (i : Fin 4) : Own waits i i := ⟨rfl, fun _ hj => ⟨hj, trivial, trivial⟩⟩

/-- The two pieces for the set `s`, once all others but one are known. That one is asked for, or not. -/
def base (s : List (Fin 4)) : Piece (Fin 4) × Piece (Fin 4) :=
  match [0, 1, 2, 3].filter fun i => !decide (i ∈ s) with
  | [] => (.out false, .out true)
  | a :: _ => (.ask a (.out false), .out false)

/-- The fields outside of `s`, but for the first one. -/
def others (s : List (Fin 4)) : List (Fin 4) := ([0, 1, 2, 3].filter fun i => !decide (i ∈ s)).tail

/-- **The two pieces for `s`.** -/
def pair (s : List (Fin 4)) : Piece (Fin 4) × Piece (Fin 4) := veiled (others s) (hidden s (base s))

/-- Whether they agree in this order. -/
def agrees (s : List (Fin 4)) (o : Label) : Bool :=
  !((others s).all fun i => !decide (i ∈ o.1)) || !(s.all fun i => decide (i ∈ o.1 ++ others s)) ||
    decide (obs waits (base s).1 (o.1 ++ others s) o.2 = obs waits (base s).2 (o.1 ++ others s) o.2)

theorem agrees_iff {s : List (Fin 4)} (hs : (others s).Nodup) (o : Label) :
    agrees s o = true ↔ obs waits (pair s).1 o.1 o.2 = obs waits (pair s).2 o.1 o.2 := by
  unfold pair agrees
  rw [veiled_iff (own := id) _ _ _ (fun j _ => owns j) hs, hidden_iff (κ := id) _ _ _ _ fun i _ => owns i]
  rw [Bool.or_eq_true, Bool.or_eq_true, decide_eq_true_iff, Bool.not_eq_true', Bool.not_eq_true']
  constructor
  · rintro ((h | h) | h) h₁ h₂
    · rw [List.all_eq_true.mpr fun i hi => by rw [decide_eq_false (h₁ i hi)]; rfl] at h; cases h
    · rw [List.all_eq_true.mpr fun i hi => decide_eq_true (h₂ i hi)] at h; cases h
    · exact h
  · intro h
    cases h₁ : (others s).all fun i => !decide (i ∈ o.1) with
    | false => exact .inl (.inl rfl)
    | true =>
      cases h₂ : s.all fun i => decide (i ∈ o.1 ++ others s) with
      | false => exact .inl (.inr rfl)
      | true =>
        refine .inr (h (fun i hi hi' => ?_) fun i hi => of_decide_eq_true (List.all_eq_true.mp h₂ i hi))
        have := List.all_eq_true.mp h₁ i hi
        rw [decide_eq_true hi'] at this
        cases this

/-- The two lists have the same fields. -/
def alike (s g : List (Fin 4)) : Bool := [0, 1, 2, 3].all fun i => decide (i ∈ s) == decide (i ∈ g)

/-- **The two pieces for `s` differ only if exactly the fields `s` come before the result**, and then they do if nothing comes
after it. -/
theorem pairs_only : ∀ s ∈ parts [0, 1, 2, 3], (others s).Nodup ∧ ∀ o ∈ every,
    (agrees s o || alike s o.1) = true ∧ (!(alike s o.1 && decide (o.2 = [])) || !agrees s o) = true := by decide +kernel

theorem alike_iff {s g : List (Fin 4)} : alike s g = true ↔ ∀ i, i ∈ s ↔ i ∈ g := by
  have all : ∀ i : Fin 4, i ∈ [0, 1, 2, 3] := by decide
  unfold alike
  rw [List.all_eq_true]
  exact ⟨fun h i => decide_eq_decide.mp (eq_of_beq (h i (all i))),
      fun h i _ => by exact beq_iff_eq.mpr (decide_eq_decide.mpr (h i))⟩

/-- **One environment and one left piece for all sixteen sets of fields.** The right piece for `g` differs from the left one in
the order
of `g` with nothing after the result. It agrees in all orders with other fields before the result. -/
theorem shared (h : Four c) : ∃ (F : Leaf c → Field) (e : Piece (Leaf c)), ∀ g ∈ parts (Leaf.all c), ∃ e' : Piece (Leaf c),
    obs F e g [] ≠ obs F e' g [] ∧ ∀ o ∈ full c, o.1 ≠ g → obs F e o.1 o.2 = obs F e' o.1 o.2 := by
  obtain ⟨π, _⟩ := names h (s := []) .nil
  let P : List (List (Fin 4)) := parts [0, 1, 2, 3]
  let F : Leaf c → Field := fun l => waits (π.label l)
  let left := mix (P.map fun s => (pair s).1)
  have inj : ∀ {l l' : Leaf c}, π.label l = π.label l' → l = l' := fun {l l'} h => by
    rw [← π.name_label l, h, π.name_label]
  have nodup : ∀ {s : List (Leaf c)}, s.Nodup → (s.map π.label).Nodup := fun hs =>
    List.pairwise_map.mpr (hs.imp fun h e => h (inj e))
  have hF : (fun i => F (π.name i)) = waits := funext fun i => congrArg waits (π.label_name i)
  refine ⟨F, left.map π.name, fun g hg => ?_⟩
  let s : List (Fin 4) := [0, 1, 2, 3].filter fun i => decide (i ∈ g.map π.label)
  have hs : s ∈ P := filter_parts _ _
  let right := mix (P.map fun s' => if s' = s then (pair s').2 else (pair s').1)
  have mem : ∀ {o : Order c}, o ∈ full c → (o.1.map π.label, o.2.map π.label) ∈ every := fun ho =>
    have ⟨h₁, h₂, h₃⟩ := mem_full ho
    mem_every (nodup (before_facts h _ h₁).1) (nodup h₂) fun i hi hi' => by
      obtain ⟨l, hl, rfl⟩ := List.mem_map.mp hi
      obtain ⟨l', hl', e⟩ := List.mem_map.mp hi'
      exact h₃ l hl (inj e ▸ hl')
  have key : ∀ o : Order c, obs F (left.map π.name) o.1 o.2 = obs F (right.map π.name) o.1 o.2 ↔
      agrees s (o.1.map π.label, o.2.map π.label) = true := fun o => by
    have e := names_map π
    rw [agrees_iff (pairs_only s hs).1]
    conv => lhs; rw [← e o.1, ← e o.2]
    rw [obs_map, obs_map, hF, mix_iff]
    constructor
    · intro h
      have := h s hs
      rwa [ite_eq_left rfl] at this
    · intro h s' _
      by_cases hs' : s' = s
      · rw [ite_eq_left hs', hs']; exact h
      · rw [ite_eq_right hs']
  have same : ∀ {g' : List (Leaf c)}, alike s (g'.map π.label) = true ↔ ∀ l, l ∈ g ↔ l ∈ g' := by
    intro g'
    have back : ∀ {l : Leaf c} {g : List (Leaf c)}, π.label l ∈ g.map π.label ↔ l ∈ g := fun {l g} =>
      ⟨fun h => by obtain ⟨l', hl, e⟩ := List.mem_map.mp h; exact inj e ▸ hl, List.mem_map_of_mem⟩
    have all : ∀ i : Fin 4, i ∈ [0, 1, 2, 3] := by decide
    have hm : ∀ i, i ∈ s ↔ i ∈ g.map π.label := fun i =>
      List.mem_filter.trans ⟨fun h => of_decide_eq_true h.2, fun h => ⟨all i, decide_eq_true h⟩⟩
    rw [alike_iff]
    refine ⟨fun h l => back.symm.trans (((hm _).symm.trans (h _)).trans back), fun h i => (hm i).trans ?_⟩
    rw [← π.label_name i]
    exact back.trans ((h _).trans back.symm)
  refine ⟨right.map π.name, fun hn => ?_, fun o ho hne => (key o).mpr ?_⟩
  · have hin : (g, []) ∈ full c := List.mem_flatMap.mpr ⟨g, hg, List.mem_map.mpr ⟨[], mem_seqs_of .nil nofun (Nat.zero_le _),
      rfl⟩⟩
    have := ((pairs_only s hs).2 _ (mem hin)).2
    rw [(key (g, [])).mp hn, same.mpr fun _ => Iff.rfl] at this
    cases this
  · have := ((pairs_only s hs).2 _ (mem ho)).1
    rcases (Bool.or_eq_true _ _).mp this with h' | h'
    · exact h'
    · have hl := same.mp h'
      have h₁ := before_facts h _ hg
      have h₂ := before_facts h _ (mem_full ho).1
      refine (hne (h₁.2.2 _ (mem_full ho).1 (Nat.le_antisymm ?_ ?_) fun l hl' => (hl l).mpr hl')).elim
      · exact length_le_of_nodup h₂.1 fun l hl' => (hl l).mpr hl'
      · exact length_le_of_nodup h₁.1 fun l hl' => (hl l).mp hl'

/-! ## Reports of what the pieces do -/

/-- What a tester sees of one piece in one order. -/
abbrev View (c : Ty) (α : Type) : Type := Tm [] c → Tm [.shared c] .bit → Order c → α

/-- **Pieces that agree in an order look the same there.** The type of the views is free, so a view may be the whole tree of
runs. -/
def Respects {α : Type} (V : View c α) : Prop := ∀ d e e' o, o ∈ full c → SameOn d e e' (order o.1 o.2) → V d e o = V d e' o

/-- **The verdict is right**, for a tester that sees both pieces. -/
structure Judges {α : Type} (V : View c α) (T : Tester (Order c) (α × α)) : Prop where
  asks : Asks T
  right : ∀ d e e', T.run (fun o => (V d e o, V d e' o)) = true ↔ Same d e e'

theorem parts_facts (h : Four c) : (parts (Leaf.all c)).Nodup ∧ (parts (Leaf.all c)).length = 16 :=
  shapes (M := fun c => (parts (Leaf.all c)).Nodup ∧ (parts (Leaf.all c)).length = 16)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) h

/-- **At least 16 orders**, whatever the tester sees of the pieces: one for each set of fields before the result. The
environment and the
pieces that need so many depend neither on the tester nor on the view. -/
theorem seeing_least (h : Four c) : ∃ (d : Tm [] c) (e : Tm [.shared c] .bit), ∀ {α : Type} (V : View c α), Respects V →
    ∀ T, Judges V T → (∀ g ∈ parts (Leaf.all c), ∃ o ∈ T.path fun o => (V d e o, V d e o), o.1 = g) ∧
      16 ≤ (T.path fun o => (V d e o, V d e o)).length := by
  obtain ⟨F, e, he⟩ := shared h
  refine ⟨env F, e.tm, fun V hV T hT => ?_⟩
  let d := env F
  have meets : ∀ g ∈ parts (Leaf.all c), ∃ o ∈ T.path fun o => (V d e.tm o, V d e.tm o), o.1 = g := by
    intro g hg
    obtain ⟨e', hn, ha⟩ := he g hg
    refine T.meets_block (w := fun o => (V d e.tm o, V d e'.tm o)) (b := fun o => o.1 = g) ?_ ?_
    · exact fun o ho hb => by rw [hV d e.tm e'.tm o (hT.asks _ o ho) ((same_iff ..).mpr (ha o (hT.asks _ o ho) hb))]
    · intro eq
      refine hn ((same_iff ..).mp (order_of_clients ((hT.right d e.tm e'.tm).mp (eq.trans ?_)) g []))
      exact (hT.right d e.tm e.tm).mpr ((same_iff_full h).mpr fun o _ => (same_iff ..).mpr rfl)
  refine ⟨meets, ?_⟩
  obtain ⟨hp, hl⟩ := parts_facts h
  rw [← hl, ← List.length_map (f := fun o : Order c => o.1)]
  exact length_le_of_nodup hp fun g hg => let ⟨o, ho, e⟩ := meets g hg; List.mem_map.mpr ⟨o, ho, e⟩

/-- **57 orders are enough**, if the view shows each difference. -/
theorem seeing_enough (h : Four c) {α : Type} [DecidableEq α] {V : View c α}
    (hV : ∀ d e e' o, o ∈ full c → (SameOn d e e' (order o.1 o.2) ↔ V d e o = V d e' o)) :
    ∃ T, Judges V T ∧ ∀ v, (T.path v).length ≤ 57 := by
  obtain ⟨F, hl, hF, hd⟩ := (minimum h).1
  let good : α × α → Bool := fun p => decide (p.1 = p.2)
  refine ⟨.inOrder good F, ⟨fun v o ho => hF o ((Tester.inOrder_path good v F).2 o ho), fun d e e' => ?_⟩, fun v =>
    hl ▸ (Tester.inOrder_path good v F).1⟩
  refine (Tester.inOrder_run good _ F).trans ⟨fun hs => hd d e e' fun o ho => (hV d e e' o (hF o ho)).mpr
    (of_decide_eq_true (hs o ho)), fun hs o ho => decide_eq_true ((hV d e e' o (hF o ho)).mp ?_)⟩
  exact (same_iff_full h).mp hs o (hF o ho)

/-- **The verdict is right for all environments and pieces that look at coins** (step REP38). The report is the pair of trees
itself. -/
structure JudgesTrees (T : Tester (Order c) (Coins.Tree (List Bool) × Coins.Tree (List Bool))) : Prop where
  asks : Asks T
  right : ∀ (F : Leaf c → Field) (e e' : Piece (Leaf c)),
    T.run (fun o => (obs F e o.1 o.2, obs F e' o.1 o.2)) = true ↔ ∀ o ∈ full c, obs F e o.1 o.2 = obs F e' o.1 o.2

/-- **What a better bound needs**: one environment and one left piece, and for each of some disjoint blocks of orders a right piece that
differs from the left one, and only in the block. Then the tester asks as many orders as there are blocks. -/
theorem sharing_bound {T : Tester (Order c) _} (hT : JudgesTrees T) {F : Leaf c → Field} {e : Piece (Leaf c)}
    {bs : List (List (Order c))} (hn : bs.flatten.Nodup) (hb : ∀ b ∈ bs, ∃ e' : Piece (Leaf c),
      (∃ o ∈ full c, obs F e o.1 o.2 ≠ obs F e' o.1 o.2) ∧ ∀ o ∈ full c, o ∉ b → obs F e o.1 o.2 = obs F e' o.1 o.2) :
    bs.length ≤ (T.path fun o => (obs F e o.1 o.2, obs F e o.1 o.2)).length := by
  refine hits hn fun b h => ?_
  obtain ⟨e', ⟨q, hq, hd⟩, ha⟩ := hb b h
  have ne : T.run (fun o => (obs F e o.1 o.2, obs F e' o.1 o.2)) ≠ T.run fun o => (obs F e o.1 o.2, obs F e o.1 o.2) :=
    fun eq => hd ((hT.right F e e').mp (eq.trans ((hT.right F e e).mpr fun _ _ => rfl)) q hq)
  obtain ⟨o, ho, hin⟩ := T.meets_block (b := fun o => o ∈ b) (fun o ho hb => by rw [ha o (hT.asks _ o ho) hb]) ne
  exact ⟨o, hin, ho⟩

/-- **The same bounds with whole trees as reports**, where nothing is assumed of a view: some tester needs at most 57 orders,
and each one
needs at least 16. -/
theorem trees_bounds (h : Four c) : (∃ T : Tester (Order c) _, JudgesTrees T ∧ ∀ v, (T.path v).length ≤ 57) ∧
    ∀ T : Tester (Order c) _, JudgesTrees T → ∃ v, 16 ≤ (T.path v).length := by
  constructor
  · obtain ⟨X, hl, hX, hd⟩ := (minimum h).1
    let good : Coins.Tree (List Bool) × Coins.Tree (List Bool) → Bool := fun p => decide (p.1 = p.2)
    refine ⟨.inOrder good X, ⟨fun v o ho => hX o ((Tester.inOrder_path good v X).2 o ho), fun F e e' => ?_⟩, fun v =>
      hl ▸ (Tester.inOrder_path good v X).1⟩
    refine (Tester.inOrder_run good _ X).trans ⟨fun hs o ho => (same_iff ..).mp ?_,
        fun hs o ho => decide_eq_true (hs o (hX o ho))⟩
    exact (same_iff_full h).mp (hd (env F) e.tm e'.tm fun q hq => (same_iff ..).mpr (of_decide_eq_true (hs q hq))) o ho
  · intro T hT
    obtain ⟨F, e, he⟩ := shared h
    refine ⟨fun o => (obs F e o.1 o.2, obs F e o.1 o.2), ?_⟩
    obtain ⟨hp, hl⟩ := parts_facts h
    rw [← hl, ← List.length_map (f := fun o : Order c => o.1)]
    refine length_le_of_nodup hp fun g hg => ?_
    obtain ⟨e', hn, ha⟩ := he g hg
    have hin : (g, []) ∈ full c := List.mem_flatMap.mpr ⟨g, hg, List.mem_map.mpr
      ⟨[], mem_seqs_of .nil nofun (Nat.zero_le _), rfl⟩⟩
    have ne : T.run (fun o => (obs F e o.1 o.2, obs F e' o.1 o.2)) ≠ T.run fun o => (obs F e o.1 o.2, obs F e o.1 o.2) :=
      fun eq => hn ((hT.right F e e').mp (eq.trans ((hT.right F e e).mpr fun _ _ => rfl)) _ hin)
    obtain ⟨o, ho, eq⟩ := T.meets_block (b := fun o => o.1 = g) (fun o ho hb => by rw [ha o (hT.asks _ o ho) hb]) ne
    exact List.mem_map.mpr ⟨o, ho, eq⟩

/-! ## A case that separates the two -/

/-- What the left piece of a witness does in an order. By `same_iff` two programs agree in an order exactly if these trees are
equal. -/
def leftTree (k : Case) (o : Label) : Coins.Tree (List Bool) := obs k.wit.field (hidden k.wit.behind k.wit.pieces).1 o.1 o.2

def rightTree (k : Case) (o : Label) : Coins.Tree (List Bool) := obs k.wit.field (hidden k.wit.behind k.wit.pieces).2 o.1 o.2

/-- **An input**: one of the twelve witnesses, with its own right piece or with the left piece once more. -/
abbrev Input : Type := Case × Bool

def other (x : Input) (o : Label) : Coins.Tree (List Bool) := if x.2 then leftTree x.1 o else rightTree x.1 o

theorem trees_iff {k : Case} (hk : k ∈ cases) {o : Label} (ho : o ∈ every) : leftTree k o = rightTree k o ↔ k.sees o = false := by
  refine (k.wit.agrees_iff o).symm.trans ?_
  rw [cases_only.2 k hk o ho, Bool.not_eq_true']

/-- What a tester learns if it hears of agreement only. -/
def hears (x : Input) (o : Label) : Bool := x.2 || !x.1.sees o

/-- This is agreement of the trees. -/
theorem hears_iff {x : Input} (hx : x.1 ∈ cases) {o : Label} (ho : o ∈ every) : hears x o = true ↔
    leftTree x.1 o = other x o := by
  obtain ⟨k, b⟩ := x
  cases b with
  | true => exact ⟨fun _ => rfl, fun _ => rfl⟩
  | false =>
    show (!k.sees o) = true ↔ _
    rw [Bool.not_eq_true']
    exact (trees_iff hx ho).symm

/-- Ten of the twelve cases, no two of which differ in a common order. -/
def apart : List Case := cases.eraseIdx 7 |>.eraseIdx 9

theorem apart_facts : apart.length = 10 ∧ (∀ k ∈ apart.map fun k => every.filter k.sees, k ≠ []) ∧
    (apart.map fun k => every.filter k.sees).flatten.Nodup := by decide +kernel

theorem apart_sub {k : Case} (h : k ∈ apart) : k ∈ cases := List.mem_of_mem_eraseIdx (List.mem_of_mem_eraseIdx h)

/-- **With reports of agreement a tester needs 10 orders** for these inputs, also if it knows that there are no others. -/
theorem known_least {T : Tester Label Bool} (ha : ∀ v, ∀ o ∈ T.path v, o ∈ every)
    (hT : ∀ x : Input, x.1 ∈ cases → (T.run (hears x) = true ↔ x.2 = true)) : 10 ≤ (T.path fun _ => true).length := by
  obtain ⟨hl, _, hn⟩ := apart_facts
  refine hl ▸ List.length_map (as := apart) (fun k => every.filter k.sees) ▸ hits hn fun b hb => ?_
  obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hb
  have hk := apart_sub hk
  obtain ⟨o, ho, hs⟩ := T.meets_block (v := fun _ => true) (w := hears (k, false)) (b := fun o => k.sees o = true)
    (fun o _ hb => by rw [Bool.eq_false_iff.mpr hb |> fun h => show hears (k, false) o = !false from congrArg not h]; rfl)
    (fun e => nomatch (hT (k, false) hk).mp (e.trans ((hT (k, true) hk).mpr rfl)))
  exact ⟨o, List.mem_filter.mpr ⟨ha _ o ho, hs⟩, ho⟩

/-- The result, and then the field `1`. The left pieces of the twelve witnesses all look different here. -/
def look : Label := ([], [1])

theorem look_apart : (cases.map fun k => leftTree k look).Nodup := by decide +kernel

/-- An order in which the pieces of this witness differ. -/
def Case.tell (k : Case) : Label := (from_ 0 k.before, from_ k.before k.word)

theorem tell_sees : look ∈ every ∧ ∀ k ∈ cases, Case.tell k ∈ every ∧ k.sees (Case.tell k) = true := by decide +kernel

/-- Look which witness it is, and then ask the order that matters. -/
def twice : Tester Label (Coins.Tree (List Bool) × Coins.Tree (List Bool)) :=
  .ask look fun r => match cases.find? fun k => decide (leftTree k look = r.1) with
    | some k => .ask (Case.tell k) fun r => .done (decide (r.1 = r.2))
    | none => .done false

theorem find_look {k : Case} (hk : k ∈ cases) : cases.find? (fun k' => decide (leftTree k' look = leftTree k look)) = some k := by
  have go : ∀ {ks : List Case}, (ks.map fun k => leftTree k look).Nodup → k ∈ ks →
      ks.find? (fun k' => decide (leftTree k' look = leftTree k look)) = some k := by
    intro ks hn hk
    induction ks with
    | nil => cases hk
    | cons k' ks ih =>
      obtain ⟨h₁, h₂⟩ := List.nodup_cons.mp hn
      rcases List.mem_cons.mp hk with rfl | hk
      · rw [List.find?_cons, decide_eq_true rfl]
      · rw [List.find?_cons, decide_eq_false fun e => h₁ (List.mem_map.mpr ⟨k, hk, e.symm⟩)]
        exact ih h₂ hk
  exact go look_apart hk

/-- **A tester that sees what the pieces do needs 2 orders** for the same inputs. -/
theorem known_two : (∀ v, (twice.path v).length ≤ 2) ∧ (∀ v, ∀ o ∈ twice.path v, o ∈ every) ∧
    ∀ x : Input, x.1 ∈ cases → (twice.run (fun o => (leftTree x.1 o, other x o)) = true ↔ x.2 = true) := by
  have cost : ∀ v, (twice.path v).length ≤ 2 ∧ ∀ o ∈ twice.path v, o ∈ every := by
    intro v
    show ((look :: (match cases.find? fun k => decide (leftTree k look = (v look).1) with
        | some k => Tester.ask (Case.tell k) fun r => .done (decide (r.1 = r.2))
        | none => .done false : Tester _ _).path v).length ≤ 2) ∧ ∀ o ∈ look :: (match
          cases.find? fun k => decide (leftTree k look = (v look).1) with
        | some k => Tester.ask (Case.tell k) fun r => .done (decide (r.1 = r.2))
        | none => .done false : Tester _ _).path v, o ∈ every
    split
    · next k hk =>
      refine ⟨Nat.le_refl 2, fun o ho => ?_⟩
      rcases List.mem_cons.mp ho with rfl | ho
      · exact tell_sees.1
      · exact List.mem_singleton.mp ho ▸ (tell_sees.2 k (List.mem_of_find?_eq_some hk)).1
    · exact ⟨Nat.le_succ 1, fun o ho => List.mem_singleton.mp ho ▸ tell_sees.1⟩
  refine ⟨fun v => (cost v).1, fun v => (cost v).2, fun x hx => ?_⟩
  obtain ⟨ht, hs⟩ := tell_sees.2 x.1 hx
  unfold twice Tester.run
  dsimp only
  rw [find_look hx]
  show decide (leftTree x.1 (Case.tell x.1) = other x (Case.tell x.1)) = true ↔ _
  rw [decide_eq_true_iff, ← hears_iff hx ht]
  unfold hears
  rw [hs]
  show (x.2 || false) = true ↔ _
  rw [Bool.or_false]

/-! ## Controls -/

/-- The first order of `twice` isn't enough: there the two pieces of this witness look the same. -/
example : leftTree ⟨0, 0, false, w00⟩ look = rightTree ⟨0, 0, false, w00⟩ look := by decide +kernel

/-- If all fields come before the result, the two pieces for this set show different results, and with one field less they look
the same. -/
example : obs waits (pair [0, 1, 2, 3]).1 [0, 1, 2, 3] [] ≠ obs waits (pair [0, 1, 2, 3]).2 [0, 1, 2, 3] [] ∧
    obs waits (pair [0, 1, 2, 3]).1 [0, 1, 2] [3] = obs waits (pair [0, 1, 2, 3]).2 [0, 1, 2] [3] := by decide +kernel

/-- With the fields `0`, `1`, `2` before the result, the two pieces differ if nothing comes after it, and not if the field `3`
does.
`LastField.Piece.last_field` has the reason: the field `3` has one value only. -/
example : agrees [0, 1, 2] ([0, 1, 2], []) = false ∧ agrees [0, 1, 2] ([0, 1, 2], [3]) = true := by decide +kernel

/-- A tester that doesn't ask at all isn't right, although it costs nothing. -/
example (h : Four c) : ¬ Correct (.done true : Tester (Order c) Bool) := fun hT =>
  absurd (adaptive_least h hT) (Nat.not_succ_le_zero _)

/-! ## Axioms -/

/-- info: 'Cleap.REP66.Tester.run_congr' does not depend on any axioms -/
#guard_msgs in #print axioms Tester.run_congr
/-- info: 'Cleap.REP66.Tester.meets_block' does not depend on any axioms -/
#guard_msgs in #print axioms Tester.meets_block
/-- info: 'Cleap.REP66.Tester.inOrder_run' depends on axioms: [propext] -/
#guard_msgs in #print axioms Tester.inOrder_run
/-- info: 'Cleap.REP66.Tester.inOrder_path' depends on axioms: [propext] -/
#guard_msgs in #print axioms Tester.inOrder_path
/-- info: 'Cleap.REP66.LastField.Piece.last_field' depends on axioms: [propext] -/
#guard_msgs in #print axioms LastField.Piece.last_field
/-- info: 'Cleap.Trace.Obs.Coins.veil_iff' depends on axioms: [propext] -/
#guard_msgs in #print axioms veil_iff
/-- info: 'Cleap.Trace.Obs.Coins.veiled_iff' depends on axioms: [propext] -/
#guard_msgs in #print axioms veiled_iff
/-- info: 'Cleap.Trace.Obs.Coins.mix_iff' depends on axioms: [propext] -/
#guard_msgs in #print axioms mix_iff
/-- info: 'Cleap.Tests.REP66Adaptive.same_iff_full' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms same_iff_full
/-- info: 'Cleap.Tests.REP66Adaptive.path_hits' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms path_hits
/-- info: 'Cleap.Tests.REP66Adaptive.adaptive_least' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms adaptive_least
/-- info: 'Cleap.Tests.REP66Adaptive.adaptive_minimum' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms adaptive_minimum
/-- info: 'Cleap.Tests.REP66Adaptive.owns' does not depend on any axioms -/
#guard_msgs in #print axioms owns
/-- info: 'Cleap.Tests.REP66Adaptive.agrees_iff' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms agrees_iff
/-- info: 'Cleap.Tests.REP66Adaptive.pairs_only' depends on axioms: [propext] -/
#guard_msgs in #print axioms pairs_only
/-- info: 'Cleap.Tests.REP66Adaptive.alike_iff' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms alike_iff
/-- info: 'Cleap.Tests.REP66Adaptive.shared' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms shared
/-- info: 'Cleap.Tests.REP66Adaptive.parts_facts' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms parts_facts
/-- info: 'Cleap.Tests.REP66Adaptive.seeing_least' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms seeing_least
/-- info: 'Cleap.Tests.REP66Adaptive.seeing_enough' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms seeing_enough
/-- info: 'Cleap.Tests.REP66Adaptive.sharing_bound' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms sharing_bound
/-- info: 'Cleap.Tests.REP66Adaptive.trees_bounds' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms trees_bounds
/-- info: 'Cleap.Tests.REP66Adaptive.trees_iff' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms trees_iff
/-- info: 'Cleap.Tests.REP66Adaptive.hears_iff' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms hears_iff
/-- info: 'Cleap.Tests.REP66Adaptive.apart_facts' depends on axioms: [propext] -/
#guard_msgs in #print axioms apart_facts
/-- info: 'Cleap.Tests.REP66Adaptive.apart_sub' depends on axioms: [propext] -/
#guard_msgs in #print axioms apart_sub
/-- info: 'Cleap.Tests.REP66Adaptive.known_least' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms known_least
/-- info: 'Cleap.Tests.REP66Adaptive.look_apart' depends on axioms: [propext] -/
#guard_msgs in #print axioms look_apart
/-- info: 'Cleap.Tests.REP66Adaptive.tell_sees' depends on axioms: [propext] -/
#guard_msgs in #print axioms tell_sees
/-- info: 'Cleap.Tests.REP66Adaptive.find_look' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms find_look
/-- info: 'Cleap.Tests.REP66Adaptive.known_two' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms known_two

end Cleap.Tests.REP66Adaptive
