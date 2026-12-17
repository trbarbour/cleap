import KicsLean.Goodness
import KicsLean.Accumulated
import KicsLean.Tests

/-!
# KicsLean.GoodPrograms: P2 and C2 (step 2d)

**P2.** The test programs built only from the functions P1 covers are good at every fuel
and every supply, by composing P1 (doc/TASK-2d.md): T1–T7 and the `N.L` unification
queries U1–U4, U7, U9a and U9b, in every order of their constraints. The list queries
U5, U6 and U8 use `List.L`, for which the brief asks no proofs (out of scope).

**C2.** C1, W3, S3 and E then hold for these programs with no hypothesis beyond the
search's own flags: `MergeSpec` is a theorem (M1) and `Good` is discharged here.
-/

namespace KicsLean.Tests

open KicsLean

/-! ## P2 -/

/-- `c₁ &> … &> x` is good when every guard and `x` are. -/
theorem guards_good (n : Nat) {Γ : Scope} :
    ∀ (cs : List Bool.L) {x : N.L}, (∀ c ∈ cs, Bool.L.Good Γ c) → N.L.Good Γ x →
      N.L.Good Γ (guards n cs x)
  | [], _, _, hx => hx
  | c :: cs, _, hcs, hx =>
    ensure.L_goodN n (hcs c List.mem_cons_self)
      (guards_good n cs (fun c' h => hcs c' (List.mem_cons_of_mem _ h)) hx)

/-- A query is good, in every order of its constraints, when each constraint and the
result are good for every supply. -/
theorem Query.prog_good (q : Query N.L)
    (hc : ∀ n v, ∀ c ∈ q.cs n v, ∀ s, Bool.L.Good [] (c s))
    (hr : ∀ n v, N.L.Good [] (q.res n v)) (perm : List Nat) :
    ∀ n s, N.L.Good [] (q.prog perm n s) := by
  intro n s
  simp only [Query.prog]
  apply guards_good n _ _ (hr n _)
  intro c hcm
  have base : ∀ c, c ∈ (q.cs n (nth (Supply.split s).1)).zipIdx.map
      (fun (p : (Supply → Bool.L) × Nat) => p.1 (nth (Supply.split s).2 p.2)) →
      Bool.L.Good [] c := by
    intro c hc'
    obtain ⟨⟨f, k⟩, hm, rfl⟩ := List.mem_map.mp hc'
    exact hc n _ f (List.fst_mem_of_mem_zipIdx hm) _
  split at hcm
  · exact base c hcm
  · obtain ⟨k, _, hk⟩ := List.mem_filterMap.mp hcm
    exact base c (List.mem_of_getElem? hk)

theorem vN_good (v : Nat → Supply) (k : Nat) : N.L.Good [] (vN v k) := .hole trivial

theorem num_good (m : Nat) : N.L.Good [] (num m) := ofNat_good [] m

theorem T1_good (n : Nat) (s : Supply) : N.L.Good [] (T1 n s) :=
  double.L_good n (coin_goodΓ _ _)

theorem T2_good (n : Nat) (s : Supply) : N.L.Good [] (T2 n s) :=
  add.L_good n (coin_goodΓ _ _) (coin_goodΓ _ _)

theorem T3_good (n : Nat) (s : Supply) : N.L.Good [] (T3 n s) :=
  add.L_good n (free_goodN _ _) (coin_goodΓ _ _)

theorem T4_good (n : Nat) (s : Supply) : N.L.Good [] (T4 n s) :=
  ensure.L_goodN n (N.L.unify_good _ (add.L_good n (free_goodN _ _) (free_goodN _ _))
    (ofNat_good _ 4)) (free_goodN _ _)

theorem T5a_good (n : Nat) (s : Supply) : N.L.Good [] (T5a n s) :=
  half.L_good n (coin_goodΓ _ _)

theorem T5b_good (n : Nat) (s : Supply) : N.L.Good [] (T5b n s) :=
  ensure.L_goodN n (N.L.unify_good _ (half.L_good n (free_goodN _ _)) (ofNat_good _ 1))
    (free_goodN _ _)

theorem T6_good (n : Nat) (s : Supply) : N.L.Good [] (T6 n s) :=
  ensure.L_goodN n (Bool.L.unify_good _ (isZeroSum.L_good n (free_goodN _ _) (free_goodN _ _))
    .true) (free_goodN _ _)

theorem T7_good (n : Nat) (s : Supply) : Bool.L.Good [] (T7 n s) := by
  refine not.L_good n (.choice trivial fun q a hq => ?_)
  match q, hq with
  | 0, _ => exact .true
  | 1, _ => exact .false

/-- Goodness of a query constraint `unify · a b`, for the shapes the queries use. -/
macro "cs_case" : tactic =>
  `(tactic| first
    | exact N.L.unify_good _ (vN_good _ _) (num_good _)
    | exact N.L.unify_good _ (vN_good _ _) (vN_good _ _)
    | exact N.L.unify_good _ (vN_good _ _) (.succ (vN_good _ _))
    | exact N.L.unify_good _ (add.L_good _ (vN_good _ _) .zero) (num_good _))

theorem U1_good (perm : List Nat) (n : Nat) (s : Supply) : N.L.Good [] (U1.prog perm n s) :=
  Query.prog_good U1 (by
    intro n v c hc s
    simp only [U1, List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl | rfl <;> cs_case) (fun _ _ => vN_good _ _) perm n s

theorem U2_good (perm : List Nat) (n : Nat) (s : Supply) : N.L.Good [] (U2.prog perm n s) :=
  Query.prog_good U2 (by
    intro n v c hc s
    simp only [U2, List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl | rfl <;> cs_case) (fun _ _ => vN_good _ _) perm n s

theorem U3_good (perm : List Nat) (n : Nat) (s : Supply) : N.L.Good [] (U3.prog perm n s) :=
  Query.prog_good U3 (by
    intro n v c hc s
    simp only [U3, List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl | rfl <;> cs_case) (fun _ _ => vN_good _ _) perm n s

theorem U4_good (perm : List Nat) (n : Nat) (s : Supply) : N.L.Good [] (U4.prog perm n s) :=
  Query.prog_good U4 (by
    intro n v c hc s
    simp only [U4, List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl | rfl <;> cs_case) (fun _ _ => vN_good _ _) perm n s

theorem U7_good (perm : List Nat) (n : Nat) (s : Supply) : N.L.Good [] (U7.prog perm n s) :=
  Query.prog_good U7 (by
    intro n v c hc s
    simp only [U7, List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl | rfl <;> cs_case) (fun _ _ => vN_good _ _) perm n s

theorem U9a_good (perm : List Nat) (n : Nat) (s : Supply) : N.L.Good [] (U9a.prog perm n s) :=
  Query.prog_good U9a (by
    intro n v c hc s
    simp only [U9a, List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl | rfl <;> cs_case) (fun _ _ => vN_good _ _) perm n s

theorem U9b_good (perm : List Nat) (n : Nat) (s : Supply) : N.L.Good [] (U9b.prog perm n s) :=
  Query.prog_good U9b (by
    intro n v c hc s
    simp only [U9b, List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl | rfl <;> cs_case) (fun _ _ => vN_good _ _) perm n s


/-! ## C2: C1, W3 and S3 for these programs, with no hypotheses

Every round of these programs reports well-scoped maps (W3) whose answers have instances
that are answers of the program (S3), and an exhaustive round covers every value under
every coherent valuation (C1). The only premise left is the search's own flag. -/

section C2

variable {α β : Type} [Normalize α] [Semantics α β] [Agrees α β] [Completes α β]

/-- A program that is good at every fuel and supply. -/
def GoodProgram (P : Program α) : Prop := ∀ n s, Completes.Good (P n s)

/-- **C2, W3.** -/
theorem GoodProgram.wellScoped {P : Program α} (hP : GoodProgram P) (n budget : Nat) :
    ∀ a ∈ (searchAt P n budget).answers, a.map.WellScoped :=
  searchAt_wellScoped P n budget (hP n _)

/-- **C2, S3.** -/
theorem GoodProgram.has_instance {P : Program α} (hP : GoodProgram P) (n budget : Nat) :
    ∀ a ∈ (searchAt P n budget).answers, ∃ (σ : Valuation) (v : β), Coherent σ ∧
      (σ ⊨ a.map) ∧ Instance σ a.value v ∧ answersRaw P v :=
  searchAt_has_instance P n budget (hP n _)

/-- **C2, C1.** -/
theorem GoodProgram.complete {P : Program α} (hP : GoodProgram P) (n budget : Nat)
    (hex : (searchAt P n budget).flags.exhaustive = true) (σ : Valuation) (v : β)
    (hc : Coherent σ) (hv : Semantics.sem σ (P n Supply.root) = .value v) :
    ∃ a ∈ (searchAt P n budget).answers, (σ ⊨ a.map) ∧ Instance σ a.value v :=
  searchAt_complete P n budget (hP n _) hex σ v hc hv

end C2

theorem T1_goodP : GoodProgram T1 := T1_good
theorem T2_goodP : GoodProgram T2 := T2_good
theorem T3_goodP : GoodProgram T3 := T3_good
theorem T4_goodP : GoodProgram T4 := T4_good
theorem T5a_goodP : GoodProgram T5a := T5a_good
theorem T5b_goodP : GoodProgram T5b := T5b_good
theorem T6_goodP : GoodProgram T6 := T6_good
theorem T7_goodP : GoodProgram T7 := T7_good
theorem U1_goodP (perm : List Nat) : GoodProgram (U1.prog perm) := U1_good perm
theorem U2_goodP (perm : List Nat) : GoodProgram (U2.prog perm) := U2_good perm
theorem U3_goodP (perm : List Nat) : GoodProgram (U3.prog perm) := U3_good perm
theorem U4_goodP (perm : List Nat) : GoodProgram (U4.prog perm) := U4_good perm
theorem U7_goodP (perm : List Nat) : GoodProgram (U7.prog perm) := U7_good perm
theorem U9a_goodP (perm : List Nat) : GoodProgram (U9a.prog perm) := U9a_good perm
theorem U9b_goodP (perm : List Nat) : GoodProgram (U9b.prog perm) := U9b_good perm

/-- C1 for T4 (`x + x =:= 4`), stated in full: an exhaustive round of T4 reports, for
every coherent `σ` under which T4 has a value, an answer covering it. -/
theorem T4_complete (n budget : Nat) (hex : (searchAt T4 n budget).flags.exhaustive = true)
    (σ : Valuation) (v : Nat) (hc : Coherent σ)
    (hv : N.L.sem σ (T4 n Supply.root) = .value v) :
    ∃ a ∈ (searchAt T4 n budget).answers, (σ ⊨ a.map) ∧ Instance σ a.value v :=
  T4_goodP.complete n budget hex σ v hc hv


/-! ## E2 for concrete refining programs

`guardedDoubleR c` (T4's shape) and `guardedAddR c` (M1's query) are good for every good
target `c`, so E2 applies to them with no hypothesis beyond the search's flags. -/

theorem guardedDouble_good {c : N.L} (hc : N.L.Good [] c) (n : Nat) (s : Supply) :
    N.L.Good [] (guardedDouble c n s) :=
  ensure.L_goodN n (N.L.unify_good _ (add.L_good n (free_goodN _ _) (free_goodN _ _)) hc)
    (free_goodN _ _)

theorem guardedAdd_good {c : N.L} (hc : N.L.Good [] c) (n : Nat) (s : Supply) :
    N.L.Good [] (guardedAdd c n s) :=
  ensure.L_goodN n (N.L.unify_good _ (add.L_good n (free_goodN _ _) (free_goodN _ _)) hc)
    (free_goodN _ _)

/-- **E2 for T4's shape**: if `Refining.search` on `guardedDoubleR c` reports exhaustive,
the reported list covers every value at every fuel from the last round on. -/
theorem guardedDouble_search_complete {c : N.L} (hc : N.L.Good [] c) (k budget : Nat)
    (hex : ((guardedDoubleR c).search k budget).flags.exhaustive = true) :
    ∃ n ∈ rounds k, ∀ m, n ≤ m → ∀ (σ : Valuation) (v : Nat), Coherent σ →
      N.L.sem σ (guardedDouble c m Supply.root) = .value v →
      ∃ a ∈ ((guardedDoubleR c).search k budget).answers, (σ ⊨ a.map) ∧
        Instance σ a.value v :=
  Refining.search_complete (guardedDoubleR c) (fun n => guardedDouble_good hc n _) k budget hex

/-- **E2 for M1's query** `add x y =:= c`. -/
theorem guardedAdd_search_complete {c : N.L} (hc : N.L.Good [] c) (k budget : Nat)
    (hex : ((guardedAddR c).search k budget).flags.exhaustive = true) :
    ∃ n ∈ rounds k, ∀ m, n ≤ m → ∀ (σ : Valuation) (v : Nat), Coherent σ →
      N.L.sem σ (guardedAdd c m Supply.root) = .value v →
      ∃ a ∈ ((guardedAddR c).search k budget).answers, (σ ⊨ a.map) ∧
        Instance σ a.value v :=
  Refining.search_complete (guardedAddR c) (fun n => guardedAdd_good hc n _) k budget hex

end KicsLean.Tests
