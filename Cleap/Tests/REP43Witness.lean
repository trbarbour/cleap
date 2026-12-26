import Cleap.Bridge.REP43Plan
import Cleap.Tests.REP29Three

/-!
# Cleap.Tests.REP43Witness: pieces that tell groups of orders apart, with answers that say nothing (step REP43)

doc/TASK-LEAN-AFTER-692.md; results in doc/reports/REPORT-REP43.md. The environment is `(x₁, (x₂, x₃))`, three bits.
The orders here are all 38 that ask for a set of fields, the result, and other fields; so also those that ask for every
field, which step REP29 left out.

A family decides every client only if it meets each of the 29 `groups`. For each group there are two pieces that only
its orders tell apart (`splits`). Their answers don't help a client that chooses: a field always answers `true` and the
result `false`. Where the pieces need an answer that varies, it is the last of four questions.
-/

namespace Cleap.Tests.REP43Three

open KicsLean
open Cleap.Trace Cleap.Trace.Obs Cleap.Trace.Obs.FieldsEnv Cleap.Trace.Obs.FieldsEnv.Adaptive
open Cleap.Tests.TraceCount (Bit)
open Cleap.Tests.REP27Env (toss Fields)
open Cleap.Tests.REP29Three hiding Order

/-- The environment and the result. -/
abbrev All : Ty := .pair Fields Bit
abbrev Order : Type := Adaptive.Order Fields

/-! ## The groups -/

/-- The result alone, after each set of fields. -/
def alone : List (List Order) := (parts (Leaf.all Fields)).map fun g => [(g, [])]
/-- The result, then `a` and `b` in this order, and `c` anywhere or not at all. -/
def two (a b c : Leaf Fields) : List Order := [([], [a, b]), ([], [c, a, b]), ([], [a, c, b]), ([], [a, b, c])]
/-- The fields `g`, the result, and `a`; and `m` before it, after it or not at all. -/
def one (g : List (Leaf Fields)) (a m : Leaf Fields) : List Order := [(g, [a]), (g, [a, m]), (g, [m, a])]

/-- **The groups that a family must meet.** -/
def groups : List (List Order) := alone ++
  [two x₁ x₂ x₃, two x₂ x₁ x₃, two x₁ x₃ x₂, two x₃ x₁ x₂, two x₂ x₃ x₁, two x₃ x₂ x₁,
    one [] x₁ x₂, one [] x₁ x₃, one [] x₂ x₁, one [] x₂ x₃, one [] x₃ x₁, one [] x₃ x₂,
    one [x₁] x₂ x₃, one [x₁] x₃ x₂, one [x₂] x₁ x₃, one [x₂] x₃ x₁, one [x₃] x₁ x₂, one [x₃] x₂ x₁,
    [([x₁, x₂], [x₃])], [([x₁, x₃], [x₂])], [([x₂, x₃], [x₁])]]

/-! ## What two pieces must do -/

/-- The usual answers: every field `true`, and the result `false`. -/
def usual : Leaf All → Bool
  | .fst _ => true
  | .snd _ => false

/-- The hint that every bit gives its usual answer. -/
def quiet : Hint All := fun l => some (usual l)
/-- The same, but nothing is said of the bit `m`. -/
def quietBut (m : Leaf All) : Hint All := fun l => if l = m then none else some (usual l)

/-- Whether the text of the program gives these answers. -/
def checkSays (ρ : Hint All) (e : Tm [] All) : Bool :=
  (Leaf.all All).all fun l => decide (ρ l = none) || decide (says e .nil l = ρ l)

theorem checkSays_sound {ρ : Hint All} {e : Tm [] All} (h : checkSays ρ e = true) : Says ρ e := fun l b hl => by
  rcases Bool.or_eq_true_iff.mp (List.all_eq_true.mp h l l.mem_all) with h | h
  · rw [of_decide_eq_true h] at hl
    cases hl
  · rw [of_decide_eq_true h, hl]

/-- The answers along the order `o` are the usual ones, but for the last of four questions. -/
def follows (ρ : Hint All) (o : Order) : Bool := (order o.1 o.2).all fun l => decide (ρ l = some (usual l)) ||
  (decide ((order o.1 o.2).getLast? = some l) && (Leaf.all All).all fun m => decide (m ∈ order o.1 o.2))

/-- **Only orders of the group `K` tell these two pieces apart**, and no other answer than the usual one helps to find
them. -/
structure Splits (K : List Order) (d : Tm [] Fields) (e e' : Piece) (ρ : Hint All) : Prop where
  says₁ : Says ρ (pack d e)
  says₂ : Says ρ (pack d e')
  follows : ∀ o ∈ K, follows ρ o = true
  others : ∀ o ∈ allOrders Fields, o ∉ K → SameOn d e e' (order o.1 o.2)
  differs : ∃ o ∈ K, ¬ SameOn d e e' (order o.1 o.2)

/-- A check of the texts and of all 38 orders. -/
def checkSplits (K : List Order) (d : Tm [] Fields) (e e' : Piece) : Bool :=
  (checkSays quiet (pack d e) && checkSays quiet (pack d e')) && (K.all (REP43Three.follows quiet) &&
    ((allOrders Fields).all (fun o => decide (o ∈ K) || sameWhole d e e' o.1 o.2) &&
      K.any fun o => !sameWhole d e e' o.1 o.2))

theorem checkSplits_sound {K : List Order} {d : Tm [] Fields} {e e' : Piece} (h : checkSplits K d e e' = true) :
    Splits K d e e' quiet := by
  obtain ⟨h₁, h⟩ := Bool.and_eq_true_iff.mp h
  obtain ⟨h₁, h₂⟩ := Bool.and_eq_true_iff.mp h₁
  obtain ⟨h₃, h⟩ := Bool.and_eq_true_iff.mp h
  obtain ⟨h₄, h₅⟩ := Bool.and_eq_true_iff.mp h
  refine ⟨checkSays_sound h₁, checkSays_sound h₂, List.all_eq_true.mp h₃, fun o ho hn => ?_, ?_⟩
  · rcases Bool.or_eq_true_iff.mp (List.all_eq_true.mp h₄ o ho) with h | h
    · exact (hn (of_decide_eq_true h)).elim
    · exact sameWhole_iff.mp h
  · obtain ⟨o, ho, h⟩ := List.any_eq_true.mp h₅
    refine ⟨o, ho, fun hs => ?_⟩
    rw [sameWhole_iff.mpr hs] at h
    cases h

/-! ## Orders that ask for every field, from the pieces of step REP29 -/

theorem erased {α : Type} : ∀ (t₁ : List α) (l : α) (t₂ : List α), (t₁ ++ l :: t₂).eraseIdx t₁.length = t₁ ++ t₂
  | [], _, _ => rfl
  | x :: t₁, l, t₂ => congrArg (x :: ·) (erased t₁ l t₂)

/-- With two or three fields before the result, the pieces of step REP29 are the same in the 12 further orders too: these
follow from orders with at most one field before it. -/
theorem others_of {o : Order} {d : Tm [] Fields} {e e' : Piece} (h : OnlyBy o d e e') (h₂ : 2 ≤ o.1.length) :
    ∀ q ∈ allOrders Fields, q ∉ [o] → SameOn d e e' (order q.1 q.2) := by
  have key : ∀ q ∈ allOrders Fields, q ∈ orders Fields ∨ (q.1.length ≤ 1 ∧ (∀ l ∈ Leaf.all Fields, l ∉ q.1 →
      l ∈ q.2 ∧ (q.1, [l]) ∈ orders Fields) ∧ (q.1, []) ∈ orders Fields ∧
      ∀ i ∈ List.range q.2.length, (q.1, q.2.eraseIdx i) ∈ orders Fields) := by decide +kernel
  intro q hq hn
  rcases key q hq with hq | ⟨hl, h₁, h₀, h₃⟩
  · exact (h q hq).mpr fun e => hn (e ▸ List.mem_cons_self)
  have use : ∀ t, (q.1, t) ∈ orders Fields → SameOn d e e' (order q.1 t) := fun t ht =>
    (h _ ht).mpr fun e => by rw [← e] at h₂; exact absurd (Nat.le_trans h₂ hl) (by decide)
  refine left_out (fun l hl => (h₁ l l.mem_all hl).1) (use [] h₀) (fun l hl => use _ (h₁ l l.mem_all hl).2)
    fun t₁ l t₂ e => use _ ?_
  have := h₃ t₁.length (by
    rw [e, List.mem_range, List.length_append, List.length_cons]
    exact Nat.lt_add_of_pos_right (Nat.succ_pos _))
  rwa [e, erased] at this

theorem splits_of {o : Order} {d : Tm [] Fields} {e e' : Piece} (ρ : Hint All) (h : OnlyBy o d e e')
    (h₂ : 2 ≤ o.1.length) (ho : o ∈ orders Fields)
    (hs : (checkSays ρ (pack d e) && checkSays ρ (pack d e') && follows ρ o) = true) : Splits [o] d e e' ρ := by
  obtain ⟨h₁, h₃⟩ := Bool.and_eq_true_iff.mp hs
  obtain ⟨h₁, h₂'⟩ := Bool.and_eq_true_iff.mp h₁
  exact ⟨checkSays_sound h₁, checkSays_sound h₂', fun q hq => by cases List.mem_singleton.mp hq; exact h₃,
    others_of h h₂, o, List.mem_cons_self, fun hs => (h o ho).mp hs rfl⟩

/-! ## The pieces -/

/-- All fields wait for one coin. One piece asks for a field, and the other for nothing. -/
def sameCoin : Tm [] Fields := .letS toss (.pair (waits p) (.pair (waits p) (waits p)))
theorem split_y : Splits [([], [])] sameCoin (thenDo Roles.f₁ no) no quiet := checkSplits_sound (by decide +kernel)

/-- A field before the toss of the piece, or after it. -/
abbrev askToss (x : Piece) : Piece := thenDo x (thenDo toss no)
abbrev tossAsk (x : Piece) : Piece := thenDo toss (thenDo x no)

/-- The first of four names. -/
abbrev s' {Γ : Ctx} {a b c d : Ty} : Tm (.shared d :: .shared c :: .shared b :: .shared a :: Γ) a :=
  .var (.there (.there (.there .here)))

/-- `c` waits for the coin `s'`, and `a` for `s'` and `s`. The coin `s'` says in which order `b` asks for `s` and `q`. That
order shows in what `b` costs only if `s` is known, so after `a`. -/
def order₂ (r : Roles) : Tm [] Fields := .letS toss (.letS toss (.letS toss (.letS toss (r.env
  (thenDo s' (waits s))
  (.ite s' (.ite s (waits q) (.ite q (waits p) (.lit true))) (.ite q (waits s) (.ite s (waits p) (.lit true))))
  (waits s')))))

theorem split_ab : Splits (two x₁ x₂ x₃) (order₂ .abc) (askToss Roles.f₃) (tossAsk Roles.f₃) quiet :=
  checkSplits_sound (by decide +kernel)
theorem split_ba : Splits (two x₂ x₁ x₃) (order₂ .bac) (askToss Roles.f₃) (tossAsk Roles.f₃) quiet :=
  checkSplits_sound (by decide +kernel)
theorem split_ac : Splits (two x₁ x₃ x₂) (order₂ .acb) (askToss Roles.f₂) (tossAsk Roles.f₂) quiet :=
  checkSplits_sound (by decide +kernel)
theorem split_ca : Splits (two x₃ x₁ x₂) (order₂ .bca) (askToss Roles.f₂) (tossAsk Roles.f₂) quiet :=
  checkSplits_sound (by decide +kernel)
theorem split_bc : Splits (two x₂ x₃ x₁) (order₂ .cab) (askToss Roles.f₁) (tossAsk Roles.f₁) quiet :=
  checkSplits_sound (by decide +kernel)
theorem split_cb : Splits (two x₃ x₂ x₁) (order₂ .cba) (askToss Roles.f₁) (tossAsk Roles.f₁) quiet :=
  checkSplits_sound (by decide +kernel)

/-- `b` waits for the coin `s`. `a` needs one or two more coins by `s`, and `c` waits for both of these. Once `c` is
known, `a` shows nothing. -/
def field₁ (r : Roles) : Tm [] Fields := .letS toss (.letS toss (.letS toss (r.env
  (.ite s (waits q) (thenDo q (waits p))) (waits s) (thenDo q (waits p)))))

theorem split_a_b : Splits (one [] x₁ x₂) (field₁ .abc) (askToss Roles.f₂) (tossAsk Roles.f₂) quiet :=
  checkSplits_sound (by decide +kernel)
theorem split_a_c : Splits (one [] x₁ x₃) (field₁ .acb) (askToss Roles.f₃) (tossAsk Roles.f₃) quiet :=
  checkSplits_sound (by decide +kernel)
theorem split_b_a : Splits (one [] x₂ x₁) (field₁ .bac) (askToss Roles.f₁) (tossAsk Roles.f₁) quiet :=
  checkSplits_sound (by decide +kernel)
theorem split_b_c : Splits (one [] x₂ x₃) (field₁ .cab) (askToss Roles.f₃) (tossAsk Roles.f₃) quiet :=
  checkSplits_sound (by decide +kernel)
theorem split_c_a : Splits (one [] x₃ x₁) (field₁ .bca) (askToss Roles.f₁) (tossAsk Roles.f₁) quiet :=
  checkSplits_sound (by decide +kernel)
theorem split_c_b : Splits (one [] x₃ x₂) (field₁ .cba) (askToss Roles.f₂) (tossAsk Roles.f₂) quiet :=
  checkSplits_sound (by decide +kernel)

/-- One field and then the result: the pieces of step REP29. -/
theorem split_ay : Splits [([x₁], [])] (twice .abc) (twiceOne .abc) (twiceTwo .abc) quiet :=
  checkSplits_sound (by decide +kernel)
theorem split_by : Splits [([x₂], [])] (twice .bac) (twiceOne .bac) (twiceTwo .bac) quiet :=
  checkSplits_sound (by decide +kernel)
theorem split_cy : Splits [([x₃], [])] (twice .cba) (twiceOne .cba) (twiceTwo .cba) quiet :=
  checkSplits_sound (by decide +kernel)

/-- `a` waits for a coin of its own, and `c` for the coin `q`. `b` asks for one coin more if `q` gave `true`. -/
def field₂ (r : Roles) : Tm [] Fields := .letS toss (.letS toss (.letS toss (r.env
  (waits s) (.ite q (.lit true) (waits p)) (waits q))))
def beforeToss (r : Roles) : Piece := thenDo r.a (thenDo r.c (thenDo toss no))
def afterToss (r : Roles) : Piece := thenDo toss (thenDo r.c (thenDo r.a no))

theorem split_a_y_b : Splits (one [x₁] x₂ x₃) (field₂ .abc) (beforeToss .abc) (afterToss .abc) quiet :=
  checkSplits_sound (by decide +kernel)
theorem split_a_y_c : Splits (one [x₁] x₃ x₂) (field₂ .acb) (beforeToss .acb) (afterToss .acb) quiet :=
  checkSplits_sound (by decide +kernel)
theorem split_b_y_a : Splits (one [x₂] x₁ x₃) (field₂ .bac) (beforeToss .bac) (afterToss .bac) quiet :=
  checkSplits_sound (by decide +kernel)
theorem split_b_y_c : Splits (one [x₂] x₃ x₁) (field₂ .cab) (beforeToss .cab) (afterToss .cab) quiet :=
  checkSplits_sound (by decide +kernel)
theorem split_c_y_a : Splits (one [x₃] x₁ x₂) (field₂ .bca) (beforeToss .bca) (afterToss .bca) quiet :=
  checkSplits_sound (by decide +kernel)
theorem split_c_y_b : Splits (one [x₃] x₂ x₁) (field₂ .cba) (beforeToss .cba) (afterToss .cba) quiet :=
  checkSplits_sound (by decide +kernel)

/-! ## Every group -/

/-- **Each group has two pieces that only its orders tell apart.** With two or three fields before the result they are
those of step REP29. -/
theorem splits : ∀ K ∈ groups, ∃ d e e' ρ, Splits K d e e' ρ := by
  have e : groups = [[([], [])], [([x₃], [])], [([x₂], [])], [([x₂, x₃], [])], [([x₁], [])], [([x₁, x₃], [])],
      [([x₁, x₂], [])], [([x₁, x₂, x₃], [])]] ++ groups.drop 8 := by decide +kernel
  rw [e]
  show ∀ K ∈ _ ++ [_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _], _
  simp only [List.cons_append, List.nil_append, List.forall_mem_cons]
  exact ⟨⟨_, _, _, _, split_y⟩, ⟨_, _, _, _, split_cy⟩, ⟨_, _, _, _, split_by⟩,
    ⟨_, _, _, _, splits_of quiet only_bc_y (by decide) (by decide +kernel) (by decide +kernel)⟩, ⟨_, _, _, _, split_ay⟩,
    ⟨_, _, _, _, splits_of quiet only_ac_y (by decide) (by decide +kernel) (by decide +kernel)⟩,
    ⟨_, _, _, _, splits_of quiet only_ab_y (by decide) (by decide +kernel) (by decide +kernel)⟩,
    ⟨_, _, _, _, splits_of (quietBut res) only_abc_y (by decide) (by decide +kernel) (by decide +kernel)⟩,
    ⟨_, _, _, _, split_ab⟩, ⟨_, _, _, _, split_ba⟩, ⟨_, _, _, _, split_ac⟩, ⟨_, _, _, _, split_ca⟩,
    ⟨_, _, _, _, split_bc⟩, ⟨_, _, _, _, split_cb⟩, ⟨_, _, _, _, split_a_b⟩, ⟨_, _, _, _, split_a_c⟩,
    ⟨_, _, _, _, split_b_a⟩, ⟨_, _, _, _, split_b_c⟩, ⟨_, _, _, _, split_c_a⟩, ⟨_, _, _, _, split_c_b⟩,
    ⟨_, _, _, _, split_a_y_b⟩, ⟨_, _, _, _, split_a_y_c⟩, ⟨_, _, _, _, split_b_y_a⟩, ⟨_, _, _, _, split_b_y_c⟩,
    ⟨_, _, _, _, split_c_y_a⟩, ⟨_, _, _, _, split_c_y_b⟩,
    ⟨_, _, _, _, splits_of (quietBut (field x₃)) only_ab_y_c (by decide) (by decide +kernel) (by decide +kernel)⟩,
    ⟨_, _, _, _, splits_of (quietBut (field x₂)) only_ac_y_b (by decide) (by decide +kernel) (by decide +kernel)⟩,
    ⟨_, _, _, _, splits_of (quietBut (field x₁)) only_bc_y_a (by decide) (by decide +kernel) (by decide +kernel)⟩,
    fun _ h => (List.not_mem_nil h).elim⟩

end Cleap.Tests.REP43Three
