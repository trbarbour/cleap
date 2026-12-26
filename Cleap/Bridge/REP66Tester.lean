/-!
# Cleap.Bridge.REP66Tester: a tester that chooses its next test (step REP66)

doc/TASK-LEAN-AFTER-811.md, "REP66"; doc/DESIGN.md D24, Q22. The cost model comes first. A `Tester` asks one question after
another.
The next question may depend on all reports so far, and in the end it gives a verdict.

* `Tester Q α`: the questions are of the type `Q` and the reports of the type `α`. With `α = Bool` the tester learns whether
  two pieces
  agree in a test. With a type of trees it sees what they did.
* `run`, `path`: the verdict and the questions for given reports. **The cost is the length of the path**, a repeated question
  included.
* `run_congr`: reports that are the same on the path give the same path and verdict.
* **`meets_block`**: if other reports, the same outside of a block of questions, need another verdict, then the path has
  a question of the block. So disjoint blocks with one common list of reports give a lower bound.
* `inOrder`: the tester that asks a fixed list and stops at the first bad report.
* **`LastField.Piece.last_field`**: a case where two tests imply a third, though not for every field. One field is left, and it
  has one value only.
-/

namespace Cleap.REP66

/-- **A tester**: a verdict, or a question and what to do for each report. -/
inductive Tester (Q α : Type) : Type
  | done (verdict : Bool)
  | ask (q : Q) (next : α → Tester Q α)

namespace Tester

variable {Q α : Type}

def run (v : Q → α) : Tester Q α → Bool
  | done b => b
  | ask q next => (next (v q)).run v

/-- **The questions that are asked**, if `v` gives the reports. -/
def path (v : Q → α) : Tester Q α → List Q
  | done _ => []
  | ask q next => q :: (next (v q)).path v

/-- **A tester knows no more than the reports on its path.** -/
theorem run_congr {v w : Q → α} : ∀ (T : Tester Q α), (∀ q ∈ T.path v, w q = v q) → T.run w = T.run v ∧ T.path w = T.path v
  | done _, _ => ⟨rfl, rfl⟩
  | ask q next, h => by
    unfold run path
    rw [h q List.mem_cons_self]
    have ih := run_congr (next (v q)) fun q' hq => h q' (List.mem_cons_of_mem _ hq)
    exact ⟨ih.1, congrArg _ ih.2⟩

/-- **A block is met** if some reports differ from `v` only there and need another verdict. -/
theorem meets_block {T : Tester Q α} {v w : Q → α} {b : Q → Prop} [DecidablePred b] (h : ∀ q ∈ T.path v, ¬ b q → w q = v q)
    (hv : T.run w ≠ T.run v) : ∃ q ∈ T.path v, b q := by
  refine Decidable.byContradiction fun hn => hv (T.run_congr fun q hq => h q hq fun hb => hn ⟨q, hq, hb⟩).1

/-- Ask the questions of a list, and stop at the first report that isn't `good`. -/
def inOrder (good : α → Bool) : List Q → Tester Q α
  | [] => done true
  | q :: qs => ask q fun a => if good a then inOrder good qs else done false

theorem inOrder_run (good : α → Bool) (v : Q → α) : ∀ qs : List Q, (inOrder good qs).run v = true ↔ ∀ q ∈ qs, good (v q) = true
  | [] => ⟨fun _ _ h => (List.not_mem_nil h).elim, fun _ => rfl⟩
  | q :: qs => by
    show (if good (v q) = true then inOrder good qs else done false).run v = true ↔ _
    rw [List.forall_mem_cons]
    by_cases h : good (v q) = true
    · rw [ite_eq_left h]
      exact (inOrder_run good v qs).trans ⟨fun hs => ⟨h, hs⟩, fun hs => hs.2⟩
    · rw [ite_eq_right h]
      exact ⟨nofun, fun hs => (h hs.1).elim⟩

theorem inOrder_path (good : α → Bool) (v : Q → α) : ∀ qs : List Q,
    ((inOrder good qs).path v).length ≤ qs.length ∧ ∀ q ∈ (inOrder good qs).path v, q ∈ qs
  | [] => ⟨Nat.le_refl _, fun _ h => h⟩
  | q :: qs => by
    show (q :: (if good (v q) = true then inOrder good qs else done false).path v).length ≤ _ ∧
      ∀ q' ∈ q :: (if good (v q) = true then inOrder good qs else done false).path v, _
    by_cases h : good (v q) = true
    · rw [ite_eq_left h]
      have ih := inOrder_path good v qs
      refine ⟨Nat.succ_le_succ ih.1, fun q' h => ?_⟩
      rcases List.mem_cons.mp h with rfl | h
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (ih.2 q' h)
    · rw [ite_eq_right h]
      exact ⟨Nat.succ_le_succ (Nat.zero_le _), fun _ h => List.mem_singleton.mp h ▸ List.mem_cons_self⟩

end Tester

/-! ## One field left, with one value only -/

namespace LastField

/-- The choices of a run, with results. -/
inductive Tree (β : Type) : Type
  | leaf (y : β)
  | node (t₀ t₁ : Tree β)

/-- **What a piece still does** when one field is left: give a result, toss a coin, or ask for the field. The field has one
value, so
the piece goes on in one way. -/
inductive Piece : Type
  | out (y : Bool)
  | toss (e₀ e₁ : Piece)
  | ask (e : Piece)

namespace Tree

def size {β : Type} : Tree β → Nat
  | leaf _ => 1
  | node t₀ t₁ => t₀.size + t₁.size

/-- The choices of `A`, and then `t` after each. -/
def before {β : Type} (t : Tree β) : Tree Unit → Tree β
  | leaf _ => t
  | node A₀ A₁ => node (t.before A₀) (t.before A₁)

theorem size_pos {β : Type} : ∀ t : Tree β, 0 < t.size
  | leaf _ => Nat.one_pos
  | node t₀ _ => Nat.lt_of_lt_of_le t₀.size_pos (Nat.le_add_right _ _)

theorem size_before {β : Type} (t : Tree β) : ∀ A : Tree Unit, (t.before A).size = A.size * t.size
  | leaf _ => (Nat.one_mul _).symm
  | node A₀ A₁ => by
    show (t.before A₀).size + (t.before A₁).size = (A₀.size + A₁.size) * t.size
    rw [size_before t A₀, size_before t A₁, Nat.add_mul]

end Tree

namespace Piece

/-- The run if the field is known already. -/
def known : Piece → Tree Bool
  | out y => .leaf y
  | toss e₀ e₁ => .node e₀.known e₁.known
  | ask e => e.known

/-- The run if it isn't. The field makes the choices `A` when it is asked for the first time. -/
def fresh (A : Tree Unit) : Piece → Tree Bool
  | out y => .leaf y
  | toss e₀ e₁ => .node (e₀.fresh A) (e₁.fresh A)
  | ask e => e.known.before A

/-- The same, and then the client asks for the field. -/
def andField (A : Tree Unit) : Piece → Tree Bool
  | out y => (Tree.leaf y).before A
  | toss e₀ e₁ => .node (e₀.andField A) (e₁.andField A)
  | ask e => e.known.before A

/-- Two bounds that are reached together are reached each. -/
theorem squeeze {a b x y : Nat} (h : a ≤ x) (h' : b ≤ y) (e : a + b = x + y) : a = x ∧ b = y :=
  ⟨Nat.le_antisymm h (Nat.le_of_add_le_add_right (e ▸ Nat.add_le_add_left h' a)),
    Nat.le_antisymm h' (Nat.le_of_add_le_add_left (e ▸ Nat.add_le_add_right h b))⟩

theorem size_fresh (A : Tree Unit) : ∀ e : Piece, (e.fresh A).size ≤ A.size * e.known.size ∧
    ((e.fresh A).size = A.size * e.known.size → e.fresh A = e.andField A)
  | out y => by
    refine ⟨Nat.le_trans A.size_pos (Nat.le_of_eq (Nat.mul_one _).symm), fun h => ?_⟩
    have h : 1 = A.size * 1 := h
    match A, h with
    | .leaf _, _ => rfl
    | .node A₀ A₁, h =>
      have h : 1 = A₀.size + A₁.size := h.trans (Nat.mul_one _)
      exact absurd (Nat.le_trans (Nat.add_le_add A₀.size_pos A₁.size_pos) (Nat.le_of_eq h.symm)) (Nat.not_succ_le_self 1)
  | toss e₀ e₁ => by
    obtain ⟨l₀, h₀⟩ := size_fresh A e₀
    obtain ⟨l₁, h₁⟩ := size_fresh A e₁
    have e : A.size * (toss e₀ e₁).known.size = A.size * e₀.known.size + A.size * e₁.known.size := Nat.mul_add ..
    rw [e]
    refine ⟨Nat.add_le_add l₀ l₁, fun h => ?_⟩
    have h : (e₀.fresh A).size + (e₁.fresh A).size = A.size * e₀.known.size + A.size * e₁.known.size := h
    show Tree.node _ _ = Tree.node _ _
    rw [h₀ (squeeze l₀ l₁ h).1, h₁ (squeeze l₀ l₁ h).2]
  | ask e => ⟨Nat.le_of_eq (Tree.size_before _ _), fun _ => rfl⟩

/-- **If the last field has one value only, its own test isn't needed.** Two pieces that agree before the field is known, and
once it is
known, agree also if the client asks for it after the result. -/
theorem last_field (A : Tree Unit) : ∀ {e e' : Piece}, e.fresh A = e'.fresh A → e.known = e'.known → e.andField A = e'.andField A
  | ask e, e', h, k => by
    have : (e'.fresh A).size = A.size * e'.known.size := by rw [← h, ← k]; exact Tree.size_before _ _
    exact h.trans ((size_fresh A e').2 this)
  | e, ask e', h, k => by
    have : (e.fresh A).size = A.size * e.known.size := by rw [h, k]; exact Tree.size_before _ _
    exact ((size_fresh A e).2 this).symm.trans h
  | out _, out _, h, _ => by cases h; rfl
  | toss e₀ e₁, toss e₀' e₁', h, k => by
    obtain ⟨h₀, h₁⟩ := Tree.node.inj h
    obtain ⟨k₀, k₁⟩ := Tree.node.inj k
    show Tree.node _ _ = Tree.node _ _
    rw [last_field A h₀ k₀, last_field A h₁ k₁]
  | out _, toss _ _, h, _ => nomatch h
  | toss _ _, out _, h, _ => nomatch h

end Piece

end LastField

end Cleap.REP66
