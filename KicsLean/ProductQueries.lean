import KicsLean.Products
import KicsLean.OpenAnswer
import KicsLean.ReferenceMilestone

/-!
# KicsLean.ProductQueries: joint answers (step R2, Z16–Z18)

doc/TASK-R2.md, R2.4; doc/DESIGN.md L17 ("An answer denotes a relation"), D28; doc/ADOPTION.md
R2, item 4. Reference-level programs over `Pair.L N.L N.L` (Y7), with fresh roots `x = [0]`,
`y = [1]`, `z = [3]` and the guard at `[2]`.

* **Z16** `pairSucc := (x =:= succ y) &> (x, y)`: every exhaustive run covers `(a, b)` iff
  `a = b + 1` (`pairSucc_covers_iff`).
* **Z17** `pairFresh := (x =:= succ y) &> (x, z)`: covers `(a, b)` iff `a` is positive
  (`pairFresh_covers_iff`). The coordinate projections are those of Z16, but `(1, 7)` is
  covered here and not there (`separates`): the second coordinate is tied to `y` in Z16 and
  free in Z17. This is L17's point: one valuation per answer, never one per coordinate.
* **Z18** `pairDiag := (x =:= y) &> (x, y)`: covers `(a, b)` iff `a = b` (`pairDiag_covers_iff`).

Each coverage theorem is `Refining.covers_iff` (K4) applied to a soundness theorem, without
search, and a search-free success theorem with an explicit coherent valuation (K5) at every
fuel. The runs are pinned by `decide +kernel`. Coverage needs no absence result, so no law that
values survive refinement is used (that law belongs to step E1).
-/

namespace KicsLean.ProductQueries

open KicsLean
open KicsLean (num)

/-- The root variables and the guard. -/
def xId : ID := .prog [0]
def yId : ID := .prog [1]
def zId : ID := .prog [3]
def gSup : Supply := [2]

/-! ## A constant guarded program -/

/-- `guard g bs r` at every fuel: what each query unfolds to (`=:=` takes no fuel, D10). -/
def guarded (bs : Binds) (r : Pair.L N.L N.L) : Refining (Pair.L N.L N.L) where
  run := fun _ _ => .guard gSup.id (.bind bs) r
  refines := fun _ _ => ApproxRefl.refl _

/-- The bindings of `x =:= succ y`, as `=:=` emits them (parent first, D10). -/
def bsSucc : Binds := [(xId, .ctor 1 1), (.arg 0 xId, .alias yId)]

/-- The bindings of `x =:= y`. -/
def bsDiag : Binds := [(xId, .alias yId)]

theorem unify_succ : unify gSup (N.L.hole xId) (.succ (.hole yId)) =
    .guard gSup.id (.bind bsSucc) .true := rfl

theorem unify_diag : unify gSup (N.L.hole xId) (.hole yId) =
    .guard gSup.id (.bind bsDiag) .true := rfl

/-- **Z16.** `(x =:= succ y) &> (x, y)`. -/
def pairSucc : Refining (Pair.L N.L N.L) := guarded bsSucc (.mk (.hole xId) (.hole yId))

/-- **Z17.** `(x =:= succ y) &> (x, z)`. -/
def pairFresh : Refining (Pair.L N.L N.L) := guarded bsSucc (.mk (.hole xId) (.hole zId))

/-- **Z18.** `(x =:= y) &> (x, y)`. -/
def pairDiag : Refining (Pair.L N.L N.L) := guarded bsDiag (.mk (.hole xId) (.hole yId))

/-- The programs are what the surface writes: `ensure` of the unification, at every fuel. -/
theorem pairSucc_eq (n : Nat) : pairSucc.run n Supply.root =
    ensure.L n (unify gSup (N.L.hole xId) (.succ (.hole yId))) (.mk (.hole xId) (.hole yId)) := by
  rw [unify_succ]; cases n <;> rfl

theorem pairFresh_eq (n : Nat) : pairFresh.run n Supply.root =
    ensure.L n (unify gSup (N.L.hole xId) (.succ (.hole yId))) (.mk (.hole xId) (.hole zId)) := by
  rw [unify_succ]; cases n <;> rfl

theorem pairDiag_eq (n : Nat) : pairDiag.run n Supply.root =
    ensure.L n (unify gSup (N.L.hole xId) (.hole yId)) (.mk (.hole xId) (.hole yId)) := by
  rw [unify_diag]; cases n <;> rfl

/-! ## Goodness -/

/-- A guard that comes from a good unification is `GuardOK`. -/
theorem guardOK_of_good {g : ID} {c : Constraint} (h : Bool.L.Good [] (.guard g c .true)) :
    GuardOK [] c := by
  cases h with
  | guard hc _ => exact hc

theorem guardOK_succ : GuardOK [] (.bind bsSucc) :=
  guardOK_of_good (unify_succ ▸ N.L.unify_good (Γ := []) gSup (.hole (i := xId) trivial)
    (.succ (.hole (i := yId) trivial)))

theorem guardOK_diag : GuardOK [] (.bind bsDiag) :=
  guardOK_of_good (unify_diag ▸ N.L.unify_good (Γ := []) gSup (.hole (i := xId) trivial)
    (.hole (i := yId) trivial))

theorem pairSucc_good (n : Nat) : Completes.Good (pairSucc.run n Supply.root) :=
  Pair.L.Good.guard guardOK_succ (.mk (N.L.Good.hole trivial) (N.L.Good.hole trivial))

theorem pairFresh_good (n : Nat) : Completes.Good (pairFresh.run n Supply.root) :=
  Pair.L.Good.guard guardOK_succ (.mk (N.L.Good.hole trivial) (N.L.Good.hole trivial))

theorem pairDiag_good (n : Nat) : Completes.Good (pairDiag.run n Supply.root) :=
  Pair.L.Good.guard guardOK_diag (.mk (N.L.Good.hole trivial) (N.L.Good.hole trivial))

/-! ## Concrete runs -/

/-- Z16, Z17, Z18 runs: each exhaustive at the first round, one residual answer. -/
theorem runs :
    (pairSucc.search 1).flags.exhaustive = true ∧ (pairSucc.search 1).answers.length = 1 ∧
    (pairFresh.search 1).flags.exhaustive = true ∧ (pairFresh.search 1).answers.length = 1 ∧
    (pairDiag.search 1).flags.exhaustive = true ∧ (pairDiag.search 1).answers.length = 1 ∧
    (pairSucc.search 1).perRound = [(1, 2, 1)] := by
  decide +kernel

/-- The answer of Z16 is `(succ _y, _y)`: one hole, shared by both coordinates. -/
theorem pairSucc_answer :
    ((pairSucc.search 1).answers.map fun a => a.value matches
      .mk (.succ (.hole (.prog [1]))) (.hole (.prog [1]))) = [true] := by
  decide +kernel

/-- The answer of Z17 is `(succ _y, _z)`: two independent holes. -/
theorem pairFresh_answer :
    ((pairFresh.search 1).answers.map fun a => a.value matches
      .mk (.succ (.hole (.prog [1]))) (.hole (.prog [3]))) = [true] := by
  decide +kernel

/-- The answer of Z18 is `(_y, _y)`. -/
theorem pairDiag_answer :
    ((pairDiag.search 1).answers.map fun a => a.value matches
      .mk (.hole (.prog [1])) (.hole (.prog [1]))) = [true] := by
  decide +kernel

/-! ## Semantics of a guarded pair -/

/-- The value of a guarded pair of holes. -/
theorem sem_guarded (σ : Valuation) (bs : Binds) (i j : ID) (m : Nat) (s : Supply) (v : Nat × Nat) :
    Semantics.sem σ ((guarded bs (Pair.L.mk (N.L.hole i) (N.L.hole j))).run m s) = .value v ↔
      (σ ⊨ bs) ∧ N.L.decode (σ i) = some v.1 ∧ N.L.decode (σ j) = some v.2 := by
  show Pair.L.sem σ (.guard _ (.bind bs) (Pair.L.mk (N.L.hole i) (N.L.hole j))) = _ ↔ _
  simp only [Pair.L.sem, Constraint.gate_bind]
  show (if satB σ bs = true then _ else _) = _ ↔ _
  by_cases hb : satB σ bs = true
  · rw [ite_eq_left hb, ← satB_iff]
    simp only [hb, true_and, Semantics.sem, N.L.sem]
    cases h1 : N.L.decode (σ i) <;> cases h2 : N.L.decode (σ j) <;>
      simp [Sem.ofOption, Sem.seq2, Sem.map, Prod.ext_iff, eq_comm]
  · rw [ite_eq_right hb, ← satB_iff]
    simp [hb]

/-- `x =:= succ y` under a coherent valuation: `σ x = succ (σ y)`. -/
theorem sat_succ {σ : Valuation} (hc : Coherent σ) (h : σ ⊨ bsSucc) :
    σ xId = .app 1 [σ yId] := by
  have h1 := h _ (List.mem_cons_self)
  have h2 := h _ (List.mem_cons_of_mem _ List.mem_cons_self)
  simp only [Decision.holds, decide_eq_true_eq] at h1 h2
  obtain ⟨as, he, hlen⟩ := GTerm.ctorIs_iff.mp h1
  obtain ⟨g, rfl⟩ : ∃ g, as = [g] := by
    match as, hlen with
    | [g], _ => exact ⟨g, rfl⟩
  have hg : g = σ (.arg 0 xId) := by
    have := hc.getElem? (i := xId) (t := 0) (by rw [he]; simp)
    rw [he] at this
    simpa using this
  rw [he, hg, h2]

/-- The witness valuation: roots `[0]`, `[1]`, `[3]` read `a`, `b`, `c`. Coherent by
construction (K5). -/
def σabc (a b c : Nat) : Valuation :=
  Valuation.ofRoots fun p =>
    if p = [0] then num a else if p = [1] then num b else if p = [3] then num c else .app 0 []

theorem σabc_coherent (a b c : Nat) : Coherent (σabc a b c) := Valuation.ofRoots_coherent _

theorem σabc_sat_succ (b c : Nat) : σabc (b + 1) b c ⊨ bsSucc := by
  intro e he
  simp only [bsSucc, List.mem_cons, List.mem_nil_iff, or_false] at he
  rcases he with rfl | rfl
  · simp [Decision.holds, σabc, Valuation.ofRoots, xId, num, GTerm.ctorIs]
  · simp [Decision.holds, σabc, Valuation.ofRoots, xId, yId, num]

theorem σabc_sat_diag (a c : Nat) : σabc a a c ⊨ bsDiag := by
  intro e he
  simp only [bsDiag, List.mem_cons, List.mem_nil_iff, or_false] at he
  rcases he with rfl
  simp [Decision.holds, σabc, Valuation.ofRoots, xId, yId]

theorem decode_σabc_x (a b c : Nat) : N.L.decode (σabc a b c xId) = some a := N.L.decode_num a
theorem decode_σabc_y (a b c : Nat) : N.L.decode (σabc a b c yId) = some b := N.L.decode_num b
theorem decode_σabc_z (a b c : Nat) : N.L.decode (σabc a b c zId) = some c := N.L.decode_num c

/-! ## Z16: `(x, y)` -/

theorem pairSucc_sound {v : Nat × Nat} (h : answersRaw pairSucc.run v) : v.1 = v.2 + 1 := by
  obtain ⟨m, σ, hc, hv⟩ := h
  obtain ⟨hs, h1, h2⟩ := (sem_guarded σ _ _ _ m _ v).mp hv
  rw [sat_succ hc hs] at h1
  simp only [N.L.decode, h2, Option.map_some, Option.some.injEq] at h1
  omega

/-- **Z16.** For every exhaustive run, `(x =:= succ y) &> (x, y)` covers `(a, b)` iff
`a = b + 1`. -/
theorem pairSucc_covers_iff (k budget : Nat)
    (hex : (pairSucc.search k budget).flags.exhaustive = true) (a b : Nat) :
    Covers (pairSucc.search k budget) (a, b) ↔ a = b + 1 :=
  Refining.covers_iff pairSucc pairSucc_good k budget hex (fun v => v.1 = v.2 + 1)
    (fun _ h => pairSucc_sound h)
    (fun v hv => ⟨σabc v.1 v.2 0, 0, σabc_coherent _ _ _, fun m _ => by
      obtain ⟨v₁, v₂⟩ := v
      simp only at hv; subst hv
      exact (sem_guarded _ _ _ _ m _ _).mpr ⟨σabc_sat_succ _ _, decode_σabc_x _ _ _,
        decode_σabc_y _ _ _⟩⟩)
    (a, b)

/-! ## Z17: `(x, z)` -/

theorem pairFresh_sound {v : Nat × Nat} (h : answersRaw pairFresh.run v) : ∃ n, v.1 = n + 1 := by
  obtain ⟨m, σ, hc, hv⟩ := h
  obtain ⟨hs, h1, _⟩ := (sem_guarded σ _ _ _ m _ v).mp hv
  rw [sat_succ hc hs] at h1
  cases h2 : N.L.decode (σ yId) with
  | none => simp [N.L.decode, h2] at h1
  | some w =>
    simp only [N.L.decode, h2, Option.map_some, Option.some.injEq] at h1
    exact ⟨w, h1.symm⟩

/-- **Z17.** For every exhaustive run, `(x =:= succ y) &> (x, z)` covers `(a, b)` iff `a` is
positive, whatever `b`. -/
theorem pairFresh_covers_iff (k budget : Nat)
    (hex : (pairFresh.search k budget).flags.exhaustive = true) (a b : Nat) :
    Covers (pairFresh.search k budget) (a, b) ↔ ∃ n, a = n + 1 :=
  Refining.covers_iff pairFresh pairFresh_good k budget hex (fun v => ∃ n, v.1 = n + 1)
    (fun _ h => pairFresh_sound h)
    (fun v hv => by
      obtain ⟨n, hn⟩ := hv
      refine ⟨σabc v.1 n v.2, 0, σabc_coherent _ _ _, fun m _ => ?_⟩
      obtain ⟨v₁, v₂⟩ := v
      simp only at hn; subst hn
      exact (sem_guarded _ _ _ _ m _ _).mpr ⟨σabc_sat_succ _ _, decode_σabc_x _ _ _,
        decode_σabc_z _ _ _⟩)
    (a, b)

/-! ## Z18: the diagonal -/

theorem pairDiag_sound {v : Nat × Nat} (h : answersRaw pairDiag.run v) : v.1 = v.2 := by
  obtain ⟨m, σ, _, hv⟩ := h
  obtain ⟨hs, h1, h2⟩ := (sem_guarded σ _ _ _ m _ v).mp hv
  have he := hs _ List.mem_cons_self
  simp only [Decision.holds, decide_eq_true_eq] at he
  rw [he, h2] at h1
  exact (Option.some.inj h1).symm

/-- **Z18.** For every exhaustive run, `(x =:= y) &> (x, y)` covers `(a, b)` iff `a = b`. -/
theorem pairDiag_covers_iff (k budget : Nat)
    (hex : (pairDiag.search k budget).flags.exhaustive = true) (a b : Nat) :
    Covers (pairDiag.search k budget) (a, b) ↔ a = b :=
  Refining.covers_iff pairDiag pairDiag_good k budget hex (fun v => v.1 = v.2)
    (fun _ h => pairDiag_sound h)
    (fun v hv => ⟨σabc v.1 v.1 0, 0, σabc_coherent _ _ _, fun m _ => by
      obtain ⟨v₁, v₂⟩ := v
      simp only at hv; subst hv
      exact (sem_guarded _ _ _ _ m _ _).mpr ⟨σabc_sat_diag _ _, decode_σabc_x _ _ _,
        decode_σabc_y _ _ _⟩⟩)
    (a, b)

/-! ## `(1, 7)` separates Z16 from Z17 -/

/-- **Z17 against Z16.** On the pinned runs, `(1, 7)` is covered by `(x, z)` and not by `(x, y)`;
the first coordinates of both are exactly the positive numbers. -/
theorem separates :
    Covers (pairFresh.search 1) (1, 7) ∧ ¬ Covers (pairSucc.search 1) (1, 7) ∧
    (∀ a, (∃ b, Covers (pairSucc.search 1) (a, b)) ↔ (∃ b, Covers (pairFresh.search 1) (a, b))) := by
  have hs := runs.1
  have hf := runs.2.2.1
  refine ⟨(pairFresh_covers_iff 1 _ hf 1 7).mpr ⟨0, rfl⟩,
    fun h => by have := (pairSucc_covers_iff 1 _ hs 1 7).mp h; omega, fun a => ?_⟩
  constructor
  · rintro ⟨b, h⟩
    have := (pairSucc_covers_iff 1 _ hs a b).mp h
    exact ⟨0, (pairFresh_covers_iff 1 _ hf a 0).mpr ⟨b, this⟩⟩
  · rintro ⟨b, h⟩
    obtain ⟨n, hn⟩ := (pairFresh_covers_iff 1 _ hf a b).mp h
    exact ⟨n, (pairSucc_covers_iff 1 _ hs a n).mpr hn⟩

/-- info: 'KicsLean.ProductQueries.pairSucc_covers_iff' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms pairSucc_covers_iff

/-- info: 'KicsLean.ProductQueries.pairFresh_covers_iff' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms pairFresh_covers_iff

/-- info: 'KicsLean.ProductQueries.pairDiag_covers_iff' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms pairDiag_covers_iff

/-- info: 'KicsLean.ProductQueries.separates' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms separates

/-- info: 'KicsLean.ProductQueries.runs' does not depend on any axioms -/
#guard_msgs in #print axioms runs

end KicsLean.ProductQueries
