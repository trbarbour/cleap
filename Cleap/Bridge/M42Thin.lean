import Cleap.Bridge.M35Chain

/-!
# Cleap.Bridge.M42Thin: rows that say nothing new are left out between two eliminations (step M42, an experiment)

doc/TASK-LEAN-AFTER-625.md M42; doc/reports/REPORT-M42.md. Step M35 takes hidden unknowns out one after another, and most of the rows that it makes
say nothing new. Here such rows are left out before the first elimination and after each. **No rule of the library and no table reads this module**, and
the eliminations are those of steps M29 and M35.

* `Rule`: when a row may go: by itself, or beside another row. **Each case comes with its proof**, so a wrong rule can't be written down.
* `simple`: the three cases of the brief. A row goes where it is there twice, where another row has the same coefficients and a constant that is as
  large, and where it holds for all natural numbers. `duplicates`, `weaker` and `natural` are the cases by themselves, and `pointwise` goes further.
* `Rule.clean`: the rows without those. `clean_iff`: the same solutions. `clean_sublist`: nothing is changed and nothing is moved.
* `mem_simple`: **which rows are left with `simple`**. So a row that no number satisfies stays (`contradiction_stays`).
* `Chain`, `Chain.lift`, `run`: as in step M35, with the rows cleaned at each link. `run_iff`: exact, with the original rows. `run_same`: the same visible
  relation as step M35's, and `run_lift_same`: the same hidden numbers.
* `run_of_run`: **where step M35's driver comes to the end, this one does too**, for every rule and the same limit, with at most as many rows at each link.
-/

namespace Cleap.Bridge.M42Thin

open Cleap.Bridge.LeastPoint hiding Row
open Cleap.Bridge.M25Box
open Cleap.Bridge.M29Range hiding Stop
open Cleap.Bridge.M35Chain (Stop leaves)

/-! ## When a row may go -/

/-- **When a row says nothing new.** -/
structure Rule where
  /-- It holds for all natural numbers. -/
  alone : Row → Bool
  /-- It follows from the first row. -/
  from_ : Row → Row → Bool
  alone_ok : ∀ {r : Row}, alone r = true → ∀ y : List Nat, value r y ≤ 0
  from_ok : ∀ {s r : Row}, from_ s r = true → ∀ y : List Nat, value s y ≤ 0 → value r y ≤ 0

/-- **The rows without those that say nothing new.** A row is compared with those that are left after it, and then those with it. -/
def Rule.clean (R : Rule) : List Row → List Row
  | [] => []
  | r :: rows =>
    let rest := R.clean rows
    if R.alone r || rest.any (R.from_ · r) then rest else r :: rest.filter fun s => !R.from_ r s

variable {R : Rule}

/-- **What is left is some of the rows, as they were and in their order.** -/
theorem clean_sublist : ∀ rows : List Row, (R.clean rows).Sublist rows
  | [] => .slnil
  | r :: rows => by
    unfold Rule.clean
    dsimp only
    split
    · exact .cons r (clean_sublist rows)
    · exact .cons_cons r (List.filter_sublist.trans (clean_sublist rows))

theorem holds_cons {r : Row} {rows : List Row} {y : List Nat} : Holds (r :: rows) y ↔ value r y ≤ 0 ∧ Holds rows y := List.forall_mem_cons

theorem holds_of_sublist {rows rows' : List Row} {y : List Nat} (h : rows'.Sublist rows) (hy : Holds rows y) : Holds rows' y := fun r hr => hy r (h.subset hr)

/-- **The same solutions**, in natural numbers. -/
theorem clean_iff (y : List Nat) : ∀ rows : List Row, Holds (R.clean rows) y ↔ Holds rows y
  | [] => Iff.rfl
  | r :: rows => by
    refine ⟨fun h => ?_, holds_of_sublist (clean_sublist _)⟩
    unfold Rule.clean at h
    dsimp only at h
    split at h
    · rename_i hc
      refine holds_cons.mpr ⟨?_, (clean_iff y rows).mp h⟩
      cases ha : R.alone r with
      | true => exact R.alone_ok ha y
      | false =>
        rw [ha, Bool.false_or] at hc
        obtain ⟨s, hs, hf⟩ := List.any_eq_true.mp hc
        exact R.from_ok hf y (h s hs)
    · have hr := (holds_cons.mp h).1
      refine holds_cons.mpr ⟨hr, (clean_iff y rows).mp fun s hs => ?_⟩
      cases hf : R.from_ r s with
      | true => exact R.from_ok hf y hr
      | false => exact (holds_cons.mp h).2 s (List.mem_filter.mpr ⟨hs, by rw [hf]; rfl⟩)

/-! ## The rules -/

/-- No coefficient and no constant above zero. -/
def negative (r : Row) : Bool := r.1.all (fun c => decide (c ≤ 0)) && decide (r.2 ≤ 0)

theorem negative_iff {r : Row} : negative r = true ↔ (∀ c ∈ r.1, c ≤ 0) ∧ r.2 ≤ 0 := by
  unfold negative
  rw [Bool.and_eq_true, List.all_eq_true, decide_eq_true_iff]
  exact and_congr_left' (forall_congr' fun _ => imp_congr_right fun _ => decide_eq_true_iff)
where and_congr_left' {a b c : Prop} (h : a ↔ b) : a ∧ c ↔ b ∧ c := ⟨fun x => ⟨h.mp x.1, x.2⟩, fun x => ⟨h.mpr x.1, x.2⟩⟩

/-- Coefficient by coefficient at most, where a missing one is 0. -/
def atMost : List Int → List Int → Bool
  | [], ds => ds.all fun d => decide (0 ≤ d)
  | cs, [] => cs.all fun c => decide (c ≤ 0)
  | c :: cs, d :: ds => decide (c ≤ d) && atMost cs ds

theorem dot_nonpos : ∀ {cs : List Int}, (∀ c ∈ cs, c ≤ 0) → ∀ y : List Nat, dot cs y ≤ 0
  | [], _, _ => Int.le_refl 0
  | _ :: _, _, [] => Int.le_refl 0
  | c :: cs, h, x :: y => by
    have h1 : c * (x : Int) ≤ 0 := Int.mul_nonpos_of_nonpos_of_nonneg (h c (.head _)) (Int.natCast_nonneg x)
    have h2 := dot_nonpos (fun d hd => h d (.tail _ hd)) y
    show c * (x : Int) + dot cs y ≤ 0
    omega

theorem dot_nonneg : ∀ {cs : List Int}, (∀ c ∈ cs, 0 ≤ c) → ∀ y : List Nat, 0 ≤ dot cs y
  | [], _, _ => Int.le_refl 0
  | _ :: _, _, [] => Int.le_refl 0
  | c :: cs, h, x :: y => by
    have h1 : 0 ≤ c * (x : Int) := Int.mul_nonneg (h c (.head _)) (Int.natCast_nonneg x)
    have h2 := dot_nonneg (fun d hd => h d (.tail _ hd)) y
    show 0 ≤ c * (x : Int) + dot cs y
    omega

theorem dot_atMost : ∀ {cs ds : List Int}, atMost cs ds = true → ∀ y : List Nat, dot cs y ≤ dot ds y
  | [], ds, h, y => dot_nonneg (fun d hd => of_decide_eq_true (List.all_eq_true.mp h d hd)) y
  | c :: cs, [], h, y => dot_nonpos (fun d hd => of_decide_eq_true (List.all_eq_true.mp h d hd)) y
  | _ :: _, _ :: _, _, [] => Int.le_refl 0
  | c :: cs, d :: ds, h, x :: y => by
    have hh := Bool.and_eq_true_iff.mp h
    have h1 : c * (x : Int) ≤ d * (x : Int) := Int.mul_le_mul_of_nonneg_right (of_decide_eq_true hh.1) (Int.natCast_nonneg x)
    have h2 := dot_atMost hh.2 y
    show c * (x : Int) + dot cs y ≤ d * (x : Int) + dot ds y
    omega

theorem negative_ok {r : Row} (h : negative r = true) (y : List Nat) : value r y ≤ 0 := by
  have h := negative_iff.mp h
  have := dot_nonpos h.1 y
  have := h.2
  show dot r.1 y + r.2 ≤ 0
  omega

/-- The same coefficients, and a constant that is at least as large. -/
def stronger (s r : Row) : Bool := decide (s.1 = r.1) && decide (r.2 ≤ s.2)

theorem stronger_iff {s r : Row} : stronger s r = true ↔ s.1 = r.1 ∧ r.2 ≤ s.2 := by
  unfold stronger; rw [Bool.and_eq_true, decide_eq_true_iff, decide_eq_true_iff]

theorem stronger_ok {s r : Row} (h : stronger s r = true) (y : List Nat) (hs : value s y ≤ 0) : value r y ≤ 0 := by
  obtain ⟨h1, h2⟩ := stronger_iff.mp h
  unfold value at hs ⊢
  rw [h1] at hs; omega

/-- Nothing goes: step M35. -/
def nothing : Rule := ⟨fun _ => false, fun _ _ => false, nofun, nofun⟩
/-- A row that is there twice. -/
def duplicates : Rule := ⟨fun _ => false, fun s r => decide (s = r), nofun, fun h _ hs => of_decide_eq_true h ▸ hs⟩
/-- A bound that isn't better than another one on the same left side. This has the duplicates too. -/
def weaker : Rule := ⟨fun _ => false, stronger, nofun, stronger_ok⟩
/-- A row that holds because the numbers are natural. -/
def natural : Rule := ⟨negative, fun _ _ => false, negative_ok, nofun⟩
/-- **All three cases of the brief.** -/
def simple : Rule := ⟨negative, stronger, negative_ok, stronger_ok⟩
/-- **More than the brief asks for**: the left sides may differ, where no coefficient and no constant is larger than in the other row. -/
def pointwise : Rule where
  alone := negative
  from_ s r := atMost r.1 s.1 && decide (r.2 ≤ s.2)
  alone_ok := negative_ok
  from_ok h y hs := by
    have h := Bool.and_eq_true_iff.mp h
    have := dot_atMost h.1 y
    have := of_decide_eq_true h.2
    unfold value at hs ⊢; omega

/-! ## What is left with the simple rule -/

/-- Each row that goes has its reason among those that are left. -/
theorem simple_covers : ∀ {rows : List Row}, ∀ s ∈ rows, negative s = true ∨ ∃ t ∈ simple.clean rows, t.1 = s.1 ∧ s.2 ≤ t.2
  | r :: rows, s, hs => by
    have key : ∀ s ∈ rows, negative s = true ∨ ∃ t ∈ simple.clean (r :: rows), t.1 = s.1 ∧ s.2 ≤ t.2 := fun s hs => by
      rcases simple_covers s hs with h | ⟨t, ht, h1, h2⟩
      · exact .inl h
      · right
        unfold Rule.clean
        dsimp only
        split
        · exact ⟨t, ht, h1, h2⟩
        · cases hf : stronger r t with
          | true => have := stronger_iff.mp hf; exact ⟨r, .head _, this.1.trans h1, Int.le_trans h2 this.2⟩
          | false => exact ⟨t, .tail _ (List.mem_filter.mpr ⟨ht, by show (!stronger r t) = true; rw [hf]; rfl⟩), h1, h2⟩
    cases hs with
    | tail _ hs => exact key s hs
    | head =>
      unfold Rule.clean
      dsimp only
      split
      · rename_i hc
        cases ha : negative r with
        | true => exact .inl rfl
        | false =>
          rw [show simple.alone r = false from ha, Bool.false_or] at hc
          obtain ⟨t, ht, hf⟩ := List.any_eq_true.mp hc
          exact .inr ⟨t, ht, stronger_iff.mp hf⟩
      · exact .inr ⟨r, .head _, rfl, Int.le_refl _⟩

theorem negative_mono {r s : Row} (h : s.1 = r.1) (hs : negative s = true) (hr : negative r = false) : s.2 < r.2 := by
  have hs := negative_iff.mp hs
  refine Int.not_le.mp fun h' => ?_
  rw [negative_iff.mpr ⟨h ▸ hs.1, Int.le_trans h' hs.2⟩] at hr
  cases hr

/-- **Exactly which rows are left**: those that can fail, and have the largest constant of all rows with their coefficients. So neither the order of the rows nor
the way through them matters. -/
theorem mem_simple {r : Row} : ∀ {rows : List Row}, r ∈ simple.clean rows ↔ r ∈ rows ∧ negative r = false ∧ ∀ s ∈ rows, s.1 = r.1 → s.2 ≤ r.2
  | [] => ⟨nofun, fun h => nomatch h.1⟩
  | q :: rows => by
    have ih := mem_simple (r := r) (rows := rows)
    unfold Rule.clean
    dsimp only
    split
    · rename_i hc
      have hc : negative q = true ∨ ∃ t ∈ simple.clean rows, t.1 = q.1 ∧ q.2 ≤ t.2 := by
        cases ha : negative q with
        | true => exact .inl rfl
        | false =>
          rw [show simple.alone q = false from ha, Bool.false_or] at hc
          obtain ⟨t, ht, hf⟩ := List.any_eq_true.mp hc
          exact .inr ⟨t, ht, stronger_iff.mp hf⟩
      constructor
      · intro h
        obtain ⟨h1, h2, h3⟩ := ih.mp h
        refine ⟨.tail _ h1, h2, List.forall_mem_cons.mpr ⟨fun e => ?_, h3⟩⟩
        rcases hc with hn | ⟨t, ht, e1, e2⟩
        · exact Int.le_of_lt (negative_mono e hn h2)
        · exact Int.le_trans e2 (h3 t ((clean_sublist rows).subset ht) (e1.trans e))
      · rintro ⟨h1, h2, h3⟩
        have h3 := List.forall_mem_cons.mp h3
        cases h1 with
        | tail _ h1 => exact ih.mpr ⟨h1, h2, h3.2⟩
        | head =>
          rcases hc with hn | ⟨t, ht, e1, e2⟩
          · rw [hn] at h2; cases h2
          · have := h3.2 t ((clean_sublist rows).subset ht) e1
            rwa [show r = t from Prod.ext e1.symm (Int.le_antisymm e2 this)]
    · rename_i hc
      have hc := Bool.eq_false_iff.mpr hc
      have hn : negative q = false := (Bool.or_eq_false_iff.mp hc).1
      have hl : ∀ t ∈ simple.clean rows, t.1 = q.1 → t.2 < q.2 := fun t ht e => Int.not_le.mp fun h' => by
        rw [List.any_eq_true.mpr ⟨t, ht, (stronger_iff (s := t) (r := q)).mpr ⟨e, h'⟩⟩, Bool.or_true] at hc; cases hc
      have hf : ∀ {t}, t ∈ (simple.clean rows).filter (fun s => !simple.from_ q s) ↔ t ∈ simple.clean rows ∧ t.1 ≠ q.1 := fun {t} => by
        rw [List.mem_filter]
        refine and_congr_right fun ht => ?_
        constructor
        · intro h e
          have h : (!stronger q t) = true := h
          rw [stronger_iff.mpr ⟨e.symm, Int.le_of_lt (hl t ht e)⟩] at h; cases h
        · intro h
          show (!stronger q t) = true
          cases hs : stronger q t with
          | true => exact absurd (stronger_iff.mp hs).1.symm h
          | false => rfl
      rw [List.mem_cons, hf]
      constructor
      · rintro (rfl | ⟨h, hne⟩)
        · refine ⟨.head _, hn, List.forall_mem_cons.mpr ⟨fun _ => Int.le_refl _, fun s hs e => ?_⟩⟩
          rcases simple_covers s hs with h | ⟨t, ht, e1, e2⟩
          · exact Int.le_of_lt (negative_mono e h hn)
          · exact Int.le_of_lt (Int.lt_of_le_of_lt e2 (hl t ht (e1.trans e)))
        · obtain ⟨h1, h2, h3⟩ := ih.mp h
          exact ⟨.tail _ h1, h2, List.forall_mem_cons.mpr ⟨fun e => absurd e.symm hne, h3⟩⟩
      · rintro ⟨h1, h2, h3⟩
        have h3 := List.forall_mem_cons.mp h3
        cases h1 with
        | head => exact .inl rfl
        | tail _ h1 =>
          have hm := ih.mpr ⟨h1, h2, h3.2⟩
          exact .inr ⟨hm, fun e => absurd (h3.1 e.symm) (Int.not_le.mpr (hl r hm e))⟩

/-- **Rows in another order leave the same rows**, up to their order. -/
theorem simple_perm {rows rows' : List Row} (h : ∀ r, r ∈ rows ↔ r ∈ rows') (r : Row) : r ∈ simple.clean rows ↔ r ∈ simple.clean rows' := by
  rw [mem_simple, mem_simple, h r]
  exact and_congr_right fun _ => and_congr_right fun _ => ⟨fun a s hs => a s ((h s).mpr hs), fun a s hs => a s ((h s).mp hs)⟩

/-- **A row without unknowns that no number satisfies stays**, itself or with a larger constant. So the rows still say that there is no solution. -/
theorem contradiction_stays {rows : List Row} {r : Row} (hr : r ∈ rows) (h0 : 0 < r.2) : ∃ t ∈ simple.clean rows, t.1 = r.1 ∧ r.2 ≤ t.2 := by
  rcases simple_covers r hr with h | h
  · exact absurd (negative_iff.mp h).2 (Int.not_le.mpr h0)
  · exact h

/-- **Each left side at most once.** So the number of rows is at most the number of different left sides. -/
theorem simple_lefts : ∀ rows : List Row, (simple.clean rows).Pairwise fun r s => r.1 ≠ s.1
  | [] => .nil
  | r :: rows => by
    unfold Rule.clean
    dsimp only
    split
    · exact simple_lefts rows
    · rename_i hc
      refine .cons (fun s hs e => ?_) ((simple_lefts rows).sublist List.filter_sublist)
      obtain ⟨hs, hf⟩ := List.mem_filter.mp hs
      have hf : (!stronger r s) = true := hf
      by_cases h : s.2 ≤ r.2
      · rw [stronger_iff.mpr ⟨e, h⟩] at hf; cases hf
      · exact hc (by rw [show (simple.clean rows).any (simple.from_ · r) = true from
          List.any_eq_true.mpr ⟨s, hs, stronger_iff.mpr ⟨e.symm, Int.le_of_lt (Int.not_le.mp h)⟩⟩, Bool.or_true])

/-! ## Chains with cleaned rows -/

/-- **Eliminations one after another, with the rows cleaned after each.** As step M35's chain otherwise. -/
inductive Chain (R : Rule) : List Row → List Row → Type where
  | done {rows : List Row} : Chain R rows rows
  | take {rows out : List Row} (i : Nat) (p : Parts) (ok : split i 0 rows = .ok p) (rest : Chain R (R.clean p.project) out) : Chain R rows out

variable {α β : Type} {rows out : List Row}

/-- The list without the places of the chain. -/
def Chain.forget : {rows out : List Row} → Chain R rows out → List α → List α
  | _, _, .done, xs => xs
  | _, _, .take i _ _ rest, xs => rest.forget (without i xs)

/-- **The hidden numbers put back.** The rows that were left out aren't needed: each number is the least for the rows before its elimination. -/
def Chain.lift : {rows out : List Row} → Chain R rows out → List Nat → List Nat
  | _, _, .done, y => y
  | _, _, .take i p _ rest, y => let z := rest.lift y; insertAt i (p.witness z) z

def Chain.places : {rows out : List Row} → Chain R rows out → List Nat
  | _, _, .done => []
  | _, _, .take i _ _ rest => i :: rest.places

/-- Each place is one of the unknowns of that moment, for `n` at the start and `m` at the end. -/
def Chain.Fits : {rows out : List Row} → Chain R rows out → Nat → Nat → Prop
  | _, _, .done, n, m => n = m
  | _, _, .take i _ _ rest, n, m => i < n ∧ rest.Fits (n - 1) m

def Chain.kept (c : Chain R rows out) (n : Nat) : List Nat := c.forget (List.range n)

/-- The numbers of rows after each link: as they are made, and as they are left. -/
def Chain.counts : {rows out : List Row} → Chain R rows out → List (Nat × Nat)
  | _, _, .done => []
  | _, _, .take _ p _ rest => (leaves p, (R.clean p.project).length) :: rest.counts

theorem forget_map (f : α → β) : ∀ {rows out : List Row} (c : Chain R rows out) (xs : List α), c.forget (xs.map f) = (c.forget xs).map f
  | _, _, .done, _ => rfl
  | _, _, .take i _ _ rest, xs => by
    show rest.forget (without i (xs.map f)) = _
    rw [M35Chain.without_map, forget_map f rest]; rfl

theorem forget_length : ∀ {rows out : List Row} (c : Chain R rows out) {n m : Nat} {xs : List α}, c.Fits n m → xs.length = n →
    (c.forget xs).length = m
  | _, _, .done, _, _, _, h, hl => hl.trans h
  | _, _, .take i _ _ rest, _, _, xs, h, hl => forget_length rest h.2 (by
      have := length_without (y := xs) (hl ▸ h.1); omega)

theorem forget_eq_kept (c : Chain R rows out) (y : List Nat) : c.forget y = (c.kept y.length).map (at0 y) := by
  unfold Chain.kept
  rw [← forget_map, M35Chain.at0_map]

theorem lift_length : ∀ {rows out : List Row} (c : Chain R rows out) {n m : Nat} {y : List Nat}, c.Fits n m → y.length = m → (c.lift y).length = n
  | _, _, .done, _, _, _, h, hl => hl.trans h.symm
  | _, _, .take i p _ rest, n, _, y, h, hl => by
    have hi := h.1
    have := lift_length rest h.2 hl
    show (insertAt i (p.witness (rest.lift y)) (rest.lift y)).length = n
    rw [length_insertAt (by omega), this]; omega

theorem forget_lift : ∀ {rows out : List Row} (c : Chain R rows out) {n m : Nat} {y : List Nat}, c.Fits n m → y.length = m → c.forget (c.lift y) = y
  | _, _, .done, _, _, _, _, _ => rfl
  | _, _, .take i p _ rest, _, _, y, h, hl => by
    have hi := h.1
    show rest.forget (without i (insertAt i (p.witness (rest.lift y)) (rest.lift y))) = y
    rw [M35Chain.without_insertAt (by rw [lift_length rest h.2 hl]; omega)]
    exact forget_lift rest h.2 hl

/-- **From the end to the start**: the rows that were left out hold as well, and then step M29's witness completes the point. -/
theorem lift_holds : ∀ {rows out : List Row} (c : Chain R rows out) {y : List Nat}, Holds out y → Holds rows (c.lift y)
  | _, _, .done, _, h => h
  | _, _, .take _ p ok rest, _, h => (split_iff ok).mpr (p.at_witness ((clean_iff _ _).mp (lift_holds rest h)))

theorem forget_holds : ∀ {rows out : List Row} (c : Chain R rows out) {n m : Nat} {z : List Nat}, c.Fits n m → z.length = n → Holds rows z →
    Holds out (c.forget z)
  | _, _, .done, _, _, _, _, _, h => h
  | _, _, .take i _ ok rest, _, _, z, hf, hl, h => by
    have hi' : i < z.length := hl ▸ hf.1
    refine forget_holds rest hf.2 (by have := length_without hi'; omega) ((clean_iff _ _).mpr ((project_iff ok _).mpr ⟨at0 z i, ?_⟩))
    rw [insertAt_without hi']; exact h

/-! ## The driver -/

/-- The rows at the start are cleaned too. -/
structure Result (R : Rule) (rows : List Row) where
  out : List Row
  chain : Chain R (R.clean rows) out

/-- The numbers of rows at the start and after each link: as they are made, and as they are left. -/
def Result.counts (r : Result R rows) : List (Nat × Nat) := (rows.length, (R.clean rows).length) :: r.chain.counts

/-- **Step M35's driver with the rows cleaned.** The limit is for the rows as they are made, before any of them goes. -/
def go (R : Rule) (limit : Nat) : (names order : List Nat) → (after : Nat) → (rows : List Row) → Except Stop ((out : List Row) × Chain R rows out)
  | _, [], _, rows => .ok ⟨rows, .done⟩
  | names, x :: order, after, rows =>
    if x ∈ names then
      match ok : split (names.idxOf x) 0 rows with
      | .error why => .error (.unsupported x after why)
      | .ok p =>
        if leaves p ≤ limit then
          match go R limit (names.erase x) order (after + 1) (R.clean p.project) with
          | .error s => .error s
          | .ok r => .ok ⟨r.1, .take (names.idxOf x) p ok r.2⟩
        else .error (.rows x after (leaves p))
    else .error (.absent x after)

/-- For the rows of `n` unknowns. In a refusal, the number of the row is among the cleaned rows of that moment. -/
def run (R : Rule) (limit n : Nat) (order : List Nat) (rows : List Row) : Except Stop (Result R rows) :=
  match go R limit (List.range n) order 0 (R.clean rows) with
  | .error s => .error s
  | .ok r => .ok ⟨r.1, r.2⟩

variable {limit n : Nat} {order : List Nat}

theorem go_of_run {r : Result R rows} (h : run R limit n order rows = .ok r) : go R limit (List.range n) order 0 (R.clean rows) = .ok ⟨r.out, r.chain⟩ := by
  unfold run at h
  split at h
  · cases h
  · rename_i hg; cases h; exact hg

theorem go_spec {limit : Nat} : ∀ {order names : List Nat} {after : Nat} {rows : List Row} {r : (out : List Row) × Chain R rows out},
    go R limit names order after rows = .ok r →
    r.2.forget names = order.foldl List.erase names ∧ r.2.Fits names.length (names.length - order.length) ∧ order.length ≤ names.length ∧
      ∀ k ∈ r.2.counts, k.1 ≤ limit ∧ k.2 ≤ k.1
  | [], _, _, _, _, h => by cases h; exact ⟨rfl, rfl, Nat.zero_le _, nofun⟩
  | x :: order, names, after, rows, r, h => by
    unfold go at h
    split at h
    · rename_i hx
      split at h
      · cases h
      · rename_i p _
        split at h
        · rename_i hp
          split at h
          · cases h
          · rename_i r' hr
            cases h
            obtain ⟨h1, h2, h3, h4⟩ := go_spec hr
            obtain ⟨hw, hl, hi⟩ := M35Chain.without_idxOf x names hx
            have hl : (names.erase x).length = names.length - 1 := by omega
            rw [hl] at h2 h3
            refine ⟨?_, ⟨hi, ?_⟩, by rw [List.length_cons]; omega, List.forall_mem_cons.mpr ⟨⟨hp, ?_⟩, h4⟩⟩
            · show r'.2.forget (without (names.idxOf x) names) = _
              rw [hw]; exact h1
            · rw [List.length_cons, show names.length - (order.length + 1) = names.length - 1 - order.length by omega]; exact h2
            · exact M35Chain.project_length p ▸ (clean_sublist _).length_le
        · cases h
    · cases h

/-- **The driver is exact, for the original rows**: the last rows hold for some visible numbers exactly when hidden numbers complete them. -/
theorem run_iff {r : Result R rows} (h : run R limit n order rows = .ok r) {y : List Nat} (hy : y.length = n - order.length) :
    Holds r.out y ↔ ∃ z : List Nat, z.length = n ∧ Holds rows z ∧ (order.foldl List.erase (List.range n)).map (at0 z) = y := by
  obtain ⟨hk, hf, -⟩ := go_spec (go_of_run h)
  rw [List.length_range] at hf
  have hk : ∀ z : List Nat, z.length = n → r.chain.forget z = (order.foldl List.erase (List.range n)).map (at0 z) := fun z hz => by
    rw [forget_eq_kept, hz]; exact congrArg _ hk
  constructor
  · intro ho
    have hl := lift_length r.chain hf hy
    exact ⟨r.chain.lift y, hl, (clean_iff _ _).mp (lift_holds r.chain ho), by rw [← hk _ hl]; exact forget_lift r.chain hf hy⟩
  · rintro ⟨z, hl, hz, e⟩
    rw [← e, ← hk z hl]
    exact forget_holds r.chain hf hl ((clean_iff _ _).mpr hz)

/-- **The map from visible to complete solutions**: it gives a solution of the original rows, and it doesn't touch the visible numbers. -/
theorem run_lift {r : Result R rows} (h : run R limit n order rows = .ok r) {y : List Nat} (hy : y.length = n - order.length) (ho : Holds r.out y) :
    (r.chain.lift y).length = n ∧ Holds rows (r.chain.lift y) ∧ r.chain.forget (r.chain.lift y) = y := by
  have hf := (go_spec (go_of_run h)).2.1
  rw [List.length_range] at hf
  exact ⟨lift_length r.chain hf hy, (clean_iff _ _).mp (lift_holds r.chain ho), forget_lift r.chain hf hy⟩

/-- **The sizes**: no list of rows was longer than the limit when it was made. -/
theorem run_counts {r : Result R rows} (h : run R limit n order rows = .ok r) : ∀ k ∈ r.chain.counts, k.1 ≤ limit ∧ k.2 ≤ k.1 :=
  (go_spec (go_of_run h)).2.2.2

/-- **The same visible relation as step M35's**, where both come to the end, with orders that take out the same unknowns. -/
theorem run_same {limit' : Nat} {order' : List Nat} {r : Result R rows} {r' : M35Chain.Result rows} (hp : order.Perm order')
    (h : run R limit n order rows = .ok r) (h' : M35Chain.run limit' n order' rows = .ok r') {y : List Nat} (hy : y.length = n - order.length) :
    Holds r.out y ↔ Holds r'.out y := by
  rw [run_iff h hy, M35Chain.run_iff h' (hp.length_eq ▸ hy), M35Chain.run_kept h', M35Chain.erase_all_perm hp]

/-- **Two orders, and two rules, leave the same visible relation.** -/
theorem run_perm {R' : Rule} {limit' : Nat} {order' : List Nat} {r : Result R rows} {r' : Result R' rows} (hp : order.Perm order')
    (h : run R limit n order rows = .ok r) (h' : run R' limit' n order' rows = .ok r') {y : List Nat} (hy : y.length = n - order.length) :
    Holds r.out y ↔ Holds r'.out y := by
  rw [run_iff h hy, run_iff h' (hp.length_eq ▸ hy), M35Chain.erase_all_perm hp]

/-- The same step in both: equivalent rows leave equivalent projections, and the same least number for a point. -/
theorem parts_same {i j j' : Nat} {rows rows' : List Row} {p p' : Parts} (h : split i j rows = .ok p) (h' : split i j' rows' = .ok p')
    (he : ∀ y, Holds rows' y ↔ Holds rows y) (y : List Nat) : (Holds p'.project y ↔ Holds p.project y) ∧ (Holds p.project y → p'.witness y = p.witness y) := by
  have hp : Holds p'.project y ↔ Holds p.project y := by
    rw [project_iff h, project_iff h']
    exact ⟨fun ⟨t, ht⟩ => ⟨t, (he _).mp ht⟩, fun ⟨t, ht⟩ => ⟨t, (he _).mpr ht⟩⟩
  refine ⟨hp, fun hy => Nat.le_antisymm ?_ ?_⟩
  · exact Parts.At.witness_least ((split_iff h').mp ((he _).mpr ((split_iff h).mpr (p.at_witness hy))))
  · exact Parts.At.witness_least ((split_iff h).mp ((he _).mp ((split_iff h').mpr (p'.at_witness (hp.mpr hy)))))

theorem go_lift {limit limit' : Nat} : ∀ {order names : List Nat} {after after' : Nat} {rows rows' : List Row} {r : M35Chain.Result rows}
    {r' : (out : List Row) × Chain R rows' out}, (∀ y, Holds rows' y ↔ Holds rows y) → M35Chain.go limit names order after rows = .ok r →
    go R limit' names order after' rows' = .ok r' → ∀ {y : List Nat}, Holds r.out y → r'.2.lift y = r.chain.lift y
  | [], _, _, _, _, _, _, _, _, h, h', _, _ => by cases h; cases h'; rfl
  | x :: order, names, after, after', rows, rows', r, r', he, h, h', y, hy => by
    unfold M35Chain.go at h
    unfold go at h'
    split at h
    · rename_i hx
      rw [ite_eq_left hx] at h'
      split at h
      · cases h
      · rename_i p hp
        split at h
        · split at h
          · cases h
          · rename_i r₁ hr
            cases h
            split at h'
            · cases h'
            · rename_i p' hp'
              split at h'
              · split at h'
                · cases h'
                · rename_i r₂ hr'
                  cases h'
                  have hs := parts_same hp hp' he
                  have e := go_lift (fun y => (clean_iff y _).trans (hs y).1) hr hr' hy
                  have hz := M35Chain.lift_holds r₁.chain hy
                  show insertAt _ (p'.witness (r₂.2.lift y)) (r₂.2.lift y) = insertAt _ (p.witness (r₁.chain.lift y)) (r₁.chain.lift y)
                  rw [e, (hs _).2 hz]
              · cases h'
        · cases h
    · cases h

/-- **The same map from visible to complete solutions as step M35's**, for the same order: not only some completion, but the same numbers. -/
theorem run_lift_same {limit' : Nat} {r : M35Chain.Result rows} {r' : Result R rows} (h : M35Chain.run limit n order rows = .ok r)
    (h' : run R limit' n order rows = .ok r') {y : List Nat} (hy : Holds r.out y) : r'.chain.lift y = r.chain.lift y :=
  go_lift (fun y => clean_iff y rows) h (go_of_run h') hy

/-! ## No order is lost -/

/-- The parts of some of the rows are some of the parts. -/
theorem split_sublist {i : Nat} : ∀ {rows rows' : List Row} {j j' : Nat} {p : Parts}, rows'.Sublist rows → split i j rows = .ok p →
    ∃ p', split i j' rows' = .ok p' ∧ p'.free.Sublist p.free ∧ p'.lowers.Sublist p.lowers ∧ p'.uppers.Sublist p.uppers
  | [], _, _, _, _, .slnil, h => by cases h; exact ⟨⟨[], [], []⟩, rfl, .slnil, .slnil, .slnil⟩
  | r :: rows, rows', j, j', p, hs, h => by
    unfold split at h
    dsimp only at h
    split at h
    · rename_i hc
      obtain ⟨q, hq, rfl⟩ := map_ok h
      cases hs with
      | cons _ hs =>
        obtain ⟨p', h1, h2, h3, h4⟩ := split_sublist hs hq
        exact ⟨p', h1, .cons _ h2, h3, h4⟩
      | cons_cons _ hs =>
        obtain ⟨p', h1, h2, h3, h4⟩ := split_sublist (j' := j' + 1) hs hq
        refine ⟨{ p' with free := (without i r.1, r.2) :: p'.free }, ?_, .cons_cons _ h2, h3, h4⟩
        unfold split
        rw [ite_eq_left hc, h1]; rfl
    · rename_i hc
      split at h
      · rename_i hc1
        obtain ⟨q, hq, rfl⟩ := map_ok h
        cases hs with
        | cons _ hs =>
          obtain ⟨p', h1, h2, h3, h4⟩ := split_sublist hs hq
          exact ⟨p', h1, h2, .cons _ h3, h4⟩
        | cons_cons _ hs =>
          obtain ⟨p', h1, h2, h3, h4⟩ := split_sublist (j' := j' + 1) hs hq
          refine ⟨{ p' with lowers := (without i r.1, r.2) :: p'.lowers }, ?_, h2, .cons_cons _ h3, h4⟩
          unfold split
          rw [ite_eq_right hc, ite_eq_left hc1, h1]; rfl
      · rename_i hc1
        split at h
        · rename_i hc2
          obtain ⟨q, hq, rfl⟩ := map_ok h
          cases hs with
          | cons _ hs =>
            obtain ⟨p', h1, h2, h3, h4⟩ := split_sublist hs hq
            exact ⟨p', h1, h2, h3, .cons _ h4⟩
          | cons_cons _ hs =>
            obtain ⟨p', h1, h2, h3, h4⟩ := split_sublist (j' := j' + 1) hs hq
            refine ⟨{ p' with uppers := (without i r.1, r.2) :: p'.uppers }, ?_, h2, h3, .cons_cons _ h4⟩
            unfold split
            rw [ite_eq_right hc, ite_eq_right hc1, ite_eq_left hc2, h1]; rfl
        · cases h

theorem pairs_sublist {us us' : List Row} (hu : us'.Sublist us) : ∀ {ls ls' : List Row}, ls'.Sublist ls →
    (ls'.flatMap fun l => us'.map (meet l)).Sublist (ls.flatMap fun l => us.map (meet l))
  | _, _, .slnil => .slnil
  | l :: ls, _, .cons _ h => by
    rw [List.flatMap_cons]
    exact (pairs_sublist hu h).trans (List.sublist_append_right _ _)
  | l :: ls, _, .cons_cons _ h => by
    rw [List.flatMap_cons, List.flatMap_cons]
    exact (hu.map _).append (pairs_sublist hu h)

theorem project_sublist {p p' : Parts} (hf : p'.free.Sublist p.free) (hl : p'.lowers.Sublist p.lowers) (hu : p'.uppers.Sublist p.uppers) :
    p'.project.Sublist p.project := (hf.append hu).append (pairs_sublist hu hl)

/-- One list of numbers is as long as the other, and nowhere larger. -/
inductive NoMore : List Nat → List Nat → Prop where
  | nil : NoMore [] []
  | cons {a b : Nat} {as bs : List Nat} : a ≤ b → NoMore as bs → NoMore (a :: as) (b :: bs)

theorem go_take {limit x after : Nat} {names order : List Nat} {rows : List Row} {p : Parts} (hx : x ∈ names) (hp : split (names.idxOf x) 0 rows = .ok p)
    (hl : leaves p ≤ limit) {r : (out : List Row) × Chain R (R.clean p.project) out}
    (h : go R limit (names.erase x) order (after + 1) (R.clean p.project) = .ok r) :
    go R limit names (x :: order) after rows = .ok ⟨r.1, .take (names.idxOf x) p hp r.2⟩ := by
  unfold go
  rw [ite_eq_left hx]
  split
  · rename_i he; rw [hp] at he; cases he
  · rename_i q hq
    have : p = q := Except.ok.inj (hp.symm.trans hq)
    subst this
    rw [ite_eq_left hl, h]

theorem go_of_go {limit : Nat} : ∀ {order names : List Nat} {after : Nat} {rows rows' : List Row} {r : M35Chain.Result rows}, rows'.Sublist rows →
    M35Chain.go limit names order after rows = .ok r → ∃ r' : (out : List Row) × Chain R rows' out, go R limit names order after rows' = .ok r' ∧
      NoMore (r'.2.counts.map Prod.fst) r.chain.counts ∧ r'.1.length ≤ r.out.length
  | [], _, _, _, _, _, hs, h => by cases h; exact ⟨⟨_, .done⟩, rfl, .nil, hs.length_le⟩
  | x :: order, names, after, rows, rows', r, hs, h => by
    unfold M35Chain.go at h
    split at h
    · rename_i hx
      split at h
      · cases h
      · rename_i p hp
        split at h
        · rename_i hl
          split at h
          · cases h
          · rename_i r₁ hr
            cases h
            obtain ⟨p', h1, h2, h3, h4⟩ := split_sublist (j' := 0) hs hp
            have hps := project_sublist h2 h3 h4
            have hle : leaves p' ≤ leaves p := by rw [← M35Chain.project_length, ← M35Chain.project_length]; exact hps.length_le
            obtain ⟨r', g1, g2, g3⟩ := go_of_go ((clean_sublist _).trans hps) hr
            exact ⟨⟨r'.1, .take _ p' h1 r'.2⟩, go_take hx h1 (Nat.le_trans hle hl) g1, .cons hle g2, g3⟩
        · cases h
    · cases h

/-- **Where step M35's driver comes to the end, this one does too**, for each rule and with the same limit. After each link it has made at most as many rows,
and at most as many are left at the end. The other direction is false: a row that goes can be the one that stops step M35. -/
theorem run_of_run {r : M35Chain.Result rows} (h : M35Chain.run limit n order rows = .ok r) :
    ∃ r' : Result R rows, run R limit n order rows = .ok r' ∧ NoMore (r'.chain.counts.map Prod.fst) r.chain.counts ∧ r'.out.length ≤ r.out.length := by
  obtain ⟨r', h1, h2, h3⟩ := go_of_go (R := R) (clean_sublist rows) h
  exact ⟨⟨r'.1, r'.2⟩, by unfold run; rw [h1], h2, h3⟩

/-! ## The values of a term -/

open Cleap.Source (Ctx Ty Tm Val Env Total Derives)
open Cleap.Bridge.SumFibre (numIx)
open Cleap.Bridge.ValueAnswer (reachOk_sound)

/-- **The values of the term, from the last rows**, as in step M35: its result is the first unknown, and the order doesn't take that out. -/
theorem derives_iff_visible {Γ : Ctx} {a : Ty} {ρ : Env Γ} {e : Tm Γ a} (hf : FirstResult ρ e = true)
    {r : Result R (rowsOf (system (numIx ρ) 0 e).2)} (h : run R limit (system (numIx ρ) 0 e).1 order (rowsOf (system (numIx ρ) 0 e).2) = .ok r)
    (hk : (order.foldl List.erase (List.range (system (numIx ρ) 0 e).1)).head? = some 0) {v : Val a} (hv : Total v) {m : Nat} (hm : v.num? = some m) :
    Derives ρ e v ↔ ∃ ys : List Nat, ys.length + 1 = (system (numIx ρ) 0 e).1 - order.length ∧ Holds r.out (m :: ys) := by
  obtain ⟨ks, hks⟩ : ∃ ks, order.foldl List.erase (List.range (system (numIx ρ) 0 e).1) = 0 :: ks := by
    cases hc : order.foldl List.erase (List.range (system (numIx ρ) 0 e).1) with
    | nil => rw [hc] at hk; cases hk
    | cons k ks => rw [hc] at hk; cases hk; exact ⟨ks, rfl⟩
  constructor
  · intro hd
    obtain ⟨y, m', h1, h2, -, h3, h4⟩ := equation_sol (Under.zero ρ) hv hd (first_result hf).2
    rw [hm] at h3; cases h3
    rw [dot_first_only] at h4
    have hl : ((0 :: ks).map (at0 y)).length = (system (numIx ρ) 0 e).1 - order.length := by
      have hs := go_spec (go_of_run h)
      rw [List.length_map, ← hks, ← hs.1, forget_length r.chain hs.2.1 rfl, List.length_range]
    refine ⟨ks.map (at0 y), hl, ?_⟩
    have := (run_iff h hl).mpr ⟨y, h1, rowsOf_holds.mpr h2, by rw [hks]⟩
    rwa [List.map_cons, show at0 y 0 = m by omega] at this
  · rintro ⟨ys, hl, h1⟩
    obtain ⟨z, hz, hh, he⟩ := (run_iff h (y := m :: ys) hl).mp h1
    rw [hks, List.map_cons] at he
    exact (reachOk_sound (reachOk_of_first hf hm hz (rowsOf_holds.mp hh) (List.cons.inj he).1)).derives

end Cleap.Bridge.M42Thin
