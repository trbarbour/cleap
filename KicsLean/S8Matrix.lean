import KicsLean.PairField
import KicsLean.S7Matrix
theorem CleapLibraryModule.KicsLean.S8Matrix.runtime : True := trivial

/-!
# KicsLean.S8Matrix: a number field of a pair under a constraint, the cases (step S8)

doc/TASK-S8.md S8.0 to S8.5; the general statements are in `KicsLean.PairField`. Everything here is
by hand, beside the search (the branch search for pair programs is step P6).

* **S8.0 (Z1)** `completion_misses`: the completion of the decisions alone gives the undecided root
  zero, which violates `x ≥ 1`; `table`: today's admission of `p.0` and `p` for a pair root `p`.
* **S8.1 (Z2, I1, I2)** the joint test: the pair `(x, x)` under `x ≥ 1`, from every model of the
  store (`z2`); a pair root whose two fields are aliased, posted through both (`i1`); a model that
  gives `x` three (`i2`).
* **S8.2 (I3)** a pair of a number and a pair of numbers, the atom on the inner first field.
* **S8.3 (Z4, Z5)** the same through an alias in both orientations, the atom on either side; and the
  contradiction `x ≥ 1`, `y ≤ 0` with `x ~ y`.
* **S8.4 (Z6, Z7, Z8)** admission by type; a projection of an unopened pair; dead parents.
* **S8.5** a pair-valued operand stays refused, with its reason.
-/

namespace KicsLean.S8

open DecisionMap Linear KicsLean.S6 KicsLean.S7

/-! ## The setup -/

/-- A pair root of two numbers. -/
def p : ID := .prog [7]
def p0 : ID := .arg 0 p
def p1 : ID := .arg 1 p
/-- A pair root of a number and a pair of numbers (I3). -/
def q : ID := .prog [8]
def q1 : ID := .arg 1 q
/-- The inner first field of `q`. -/
def q10 : ID := .arg 0 q1

/-- `x` and `y` are numbers (as in `S6ctx`), `p` a pair of numbers, `q` a nested pair. -/
def ctxP : TypingCtx := fun r =>
  if r = [0] ∨ r = [1] then some (.data .nat)
  else if r = [7] then some (.data (.prod .nat .nat))
  else if r = [8] then some (.data (.prod .nat (.prod .nat .nat)))
  else none

/-- Pairs of numbers. -/
abbrev NN := Pair.L N.L N.L

/-- The reference solver with the interval closer, radius five. -/
def solver5 : List Atom → Verdict := refSolverC intervalCloser 5

/-- A solver whose model gives the one column three (I2); the leaf check verifies it. -/
def three : List Atom → Verdict := fun _ => .model [3]

/-! ## Lemmas -/

section Lemmas

theorem truth_ge1 {σ : Valuation} {i : ID} :
    (ge1 i).truth σ = true ↔ ∃ n, N.L.decode (σ i) = some n ∧ 1 ≤ n := by
  simp only [LinAtom.truth, LinAtom.truthR, ge1, LinAtom.sumRead]
  cases N.L.decode (σ i) with
  | none => exact ⟨fun h => Bool.noConfusion h, fun ⟨_, h, _⟩ => Option.noConfusion h⟩
  | some n =>
    simp only [LinAtom.relHolds, decide_eq_true_eq]
    constructor
    · intro h; exact ⟨n, rfl, by omega⟩
    · rintro ⟨m, hm, h1⟩; cases hm; omega

theorem truth_le0 {σ : Valuation} {i : ID} :
    (le0 i).truth σ = true ↔ ∃ n, N.L.decode (σ i) = some n ∧ n = 0 := by
  simp only [LinAtom.truth, LinAtom.truthR, le0, LinAtom.sumRead]
  cases N.L.decode (σ i) with
  | none => exact ⟨fun h => Bool.noConfusion h, fun ⟨_, h, _⟩ => Option.noConfusion h⟩
  | some n =>
    simp only [LinAtom.relHolds, decide_eq_true_eq]
    constructor
    · intro h; exact ⟨n, rfl, by omega⟩
    · rintro ⟨m, hm, h1⟩; cases hm; omega

/-- A pair of two holes has the instance of their numbers. -/
theorem inst_mk {σ : Valuation} {i j : ID} {n m : Nat} (hi : N.L.decode (σ i) = some n)
    (hj : N.L.decode (σ j) = some m) :
    Instance σ (Pair.L.mk (N.L.hole i) (N.L.hole j) : NN) (n, m) := by
  simp [Instance, Semantics.sem, Pair.L.sem, N.L.sem, hi, hj, Sem.seq2, Sem.map, Sem.ofOption]

/-- A coherent valuation that gives `i` the pair constructor reads `i` as the pair of its fields. -/
theorem pair_term {σ : Valuation} (hc : Coherent σ) {i : ID} (h : (σ i).ctorIs 0 2 = true) :
    σ i = .app 0 [σ (.arg 0 i), σ (.arg 1 i)] := by
  obtain ⟨as, he, hl⟩ := GTerm.ctorIs_iff.mp h
  match as, hl with
  | [a0, a1], _ =>
    have h0 := hc i 0 (by rw [he]; simp [GTerm.arity])
    have h1 := hc i 1 (by rw [he]; simp [GTerm.arity])
    simp only [he, GTerm.args] at h0 h1
    rw [he]
    simp only [List.getElem_cons_zero, List.getElem_cons_succ] at h0 h1
    rw [h0, h1]

/-- A pair hole whose fields read numbers has the instance of the pair of them. -/
theorem inst_hole {σ : Valuation} (hc : Coherent σ) {i : ID} (h : (σ i).ctorIs 0 2 = true) {n m : Nat}
    (h0 : N.L.decode (σ (.arg 0 i)) = some n) (h1 : N.L.decode (σ (.arg 1 i)) = some m) :
    Instance σ (Pair.L.hole i : NN) (n, m) := by
  simp [Instance, Semantics.sem, Semantics.decode, Pair.L.sem, Pair.L.decode, pair_term hc h, h0, h1,
    Sem.ofOption]

/-- An instance is unique. -/
theorem inst_unique {α β : Type} [Semantics α β] {σ : Valuation} {a : α} {v w : β}
    (hv : Instance σ a v) (hw : Instance σ a w) : v = w := by
  unfold Instance at hv hw
  rw [hv] at hw
  cases hw; rfl

/-- Validity of a branch, from its checks. -/
theorem valid_of {S : TypingCtx} {b : Branch} (hw : b.map.wellScoped = true)
    (hc : compatibleB S b.map = true) (hr : b.log.all (fun e => e.2.refsOK S b.map) = true)
    (hk : decide (b.log.map Prod.fst).Nodup = true) : b.Valid S :=
  ⟨wellScoped_sound hw, (compatibleB_iff _ _).mp hc,
    fun e he z hz => LinAtom.refsOK_spec (List.all_eq_true.mp hr e he) z hz, of_decide_eq_true hk⟩

end Lemmas

/-! ## S8.0 (Z1): the completion misses, and today's table -/

/-- **Z1.** The completion of the decisions alone gives the undecided number root zero, and the
atom `x ≥ 1` is false there. -/
theorem completion_misses : (ge1 x).truth (smodel S6ctx []) = false := by decide

/-- `p` opened with the pair constructor. -/
def Dp : DecisionMap := [(p, .ctor 0 2)]

/-- **Z1, the table.** Today's admission (`refsOK`): `p.0` with `p` opened, yes; `p.0` with `p`
unopened, no; `p` itself, no. -/
theorem table : (ge1 p0).refsOK ctxP Dp = true ∧ (ge1 p0).refsOK ctxP [] = false ∧
    (ge1 p).refsOK ctxP Dp = false := by decide

/-! ## S8.1 (Z2, I1, I2): the joint test -/

/-- The pair value with one number hole `x` in both fields (X3). -/
def pxx : NN := .mk (.hole x) (.hole x)
/-- X3's branch: nothing decided, `x ≥ 1` logged. -/
def bX : Branch := ⟨[], [(g1, ge1 x)]⟩

theorem bX_valid : bX.Valid S6ctx := valid_of (by decide) (by decide) (by decide) (by decide)

theorem pxx_typed : TermTyping.ValTyped S6ctx pxx :=
  Pair.L.ValTyped.mk (N.L.ValTyped.hole rfl) (N.L.ValTyped.hole rfl)

/-- **Z2 (X3).** For every model of the store: one valuation holds for the branch (coherent,
well-typed, satisfies the map, makes the log true), meets the certificate at the raw columns, and
decodes both fields of the pair to the same number, at least one. -/
theorem z2 {E : ExactStore} (hE : exactStore S6ctx bX.map bX.clog.cols = some E) {m : List Int}
    (hm : Linear.Models (envOf m) (E.atoms ++ bX.clog.toAtoms)) :
    ∃ (σ : Valuation) (n : Nat), bX.Holds S6ctx σ ∧
      ModelCert σ bX.log.cols (bX.log.expand bX.map m) ∧ Instance σ pxx (n, n) ∧ 1 ≤ n := by
  obtain ⟨hH, hC, _⟩ := pinnedModel_spec bX_valid hE hm
  obtain ⟨n, hn, h1⟩ := truth_ge1.mp (hH.atoms _ List.mem_cons_self)
  exact ⟨_, n, hH, hC, inst_mk hn hn, h1⟩

/-- The store of X3's branch. -/
def E_X : ExactStore := (exactStore S6ctx bX.map bX.clog.cols).getD ⟨[], []⟩

theorem E_X_built : exactStore S6ctx bX.map bX.clog.cols = some E_X := rfl

/-- **I2.** A model that gives `x` three: the leaf check accepts it, and both fields decode to
three, not to the default. -/
theorem i2 : leafLabel S6ctx three 1 bX = some (.witnessed [3]) ∧
    N.L.decode (pinnedModel S6ctx bX.map E_X [3] x) = some 3 := by decide

theorem i2_instance : Instance (pinnedModel S6ctx bX.map E_X [3] x |> fun _ =>
    pinnedModel S6ctx bX.map E_X [3]) pxx (3, 3) :=
  inst_mk i2.2 i2.2

#guard leafLabel S6ctx three 1 bX == some (.witnessed [3])
#guard N.L.decode (pinnedModel S6ctx bX.map E_X [3] x) == some 3

/-- I1's map: `p` opened, then its fields aliased (`p.0 ~ p.1`), as `addBinds` builds it. -/
def D_I1 : DecisionMap := [(p0, .alias p1), (p, .ctor 0 2)]

theorem D_I1_built : addBinds [] [(p, .ctor 0 2), (p0, .alias p1)] = some D_I1 := by decide

/-- I1: `x ≥ 1` posted through both fields. -/
def bI1 : Branch := ⟨D_I1, [(g1, ge1 p0), (g2, ge1 p1)]⟩

theorem bI1_valid : bI1.Valid ctxP := valid_of (by decide) (by decide) (by decide) (by decide)

/-- **I1.** The witness's raw vector has both entries equal, and at least one; one column in the
canonical store. -/
theorem i1 : leafLabel ctxP solver5 32 bI1 = some (.witnessed [1, 1]) ∧ bI1.log.cols = [p0, p1] ∧
    bI1.clog.cols.length = 1 := by decide

#guard leafLabel ctxP solver5 32 bI1 == some (.witnessed [1, 1])

/-- **I1, the valuation.** One valuation holds for the branch, meets the certificate for the
witness `[1, 1]`, and decodes the pair root to `(n, n)` with `n ≥ 1`. -/
theorem i1_joint : ∃ (σ : Valuation) (n : Nat), bI1.Holds ctxP σ ∧ ModelCert σ bI1.log.cols [1, 1] ∧
    Instance σ (Pair.L.hole p : NN) (n, n) ∧ 1 ≤ n := by
  obtain ⟨σ, _, hH, hC, _⟩ := joint_of_leaf (a := (Pair.L.hole p : NN)) bI1_valid i1.1 rfl
    (Pair.L.ValTyped.hole rfl)
  obtain ⟨hsP, hsD⟩ := (sat_cons σ _ _).mp ((sat_cons σ _ _).mp hH.sat).2
  have hal := (sat_cons σ _ _).mp hH.sat
  have he : σ p0 = σ p1 := by simpa [Decision.holds] using hal.1
  obtain ⟨n, hn, h1⟩ := truth_ge1.mp (hH.atoms _ List.mem_cons_self)
  have hn' : N.L.decode (σ p1) = some n := he ▸ hn
  exact ⟨σ, n, hH, hC, inst_hole hH.coherent hsP hn hn', h1⟩

/-! ## S8.2 (I3): through the nesting -/

/-- I3's map: `q` and its second field opened as pairs. -/
def D_I3 : DecisionMap := [(q1, .ctor 0 2), (q, .ctor 0 2)]

theorem D_I3_built : addBinds [] [(q, .ctor 0 2), (q1, .ctor 0 2)] = some D_I3 := by decide

/-- I3: `q.1.0 ≥ 1`. -/
def bI3 : Branch := ⟨D_I3, [(g1, ge1 q10)]⟩

theorem bI3_valid : bI3.Valid ctxP := valid_of (by decide) (by decide) (by decide) (by decide)

def E_I3 : ExactStore := (exactStore ctxP bI3.map bI3.clog.cols).getD ⟨[], []⟩

/-- **I3.** Z3 applies through the nesting: the leaf is witnessed, and the pinned model decodes `q`
to `(0, (1, 0))`, its inner first field the model's number. -/
theorem i3 : leafLabel ctxP solver5 32 bI3 = some (.witnessed [1]) ∧
    exactStore ctxP bI3.map bI3.clog.cols = some E_I3 ∧
    Pair.L.decode (α := N.L) (β := NN) (pinnedModel ctxP bI3.map E_I3 [1] q) = some (0, (1, 0)) :=
  ⟨by decide, rfl, by decide⟩

#guard Pair.L.decode (α := N.L) (β := NN) (pinnedModel ctxP bI3.map E_I3 [1] q) == some (0, (1, 0))

/-- **I3, the joint valuation** for the nested pair, from the general statement. -/
theorem i3_joint : ∃ (σ : Valuation) (v : Nat × (Nat × Nat)), bI3.Holds ctxP σ ∧
    ModelCert σ bI3.log.cols [1] ∧ Instance σ (Pair.L.hole q : Pair.L N.L NN) v :=
  joint_of_leaf bI3_valid i3.1 rfl (Pair.L.ValTyped.hole rfl)

/-! ## S8.3 (Z4, Z5): through an alias; the contradiction -/

/-- The pair of the two roots. -/
def pxy : NN := .mk (.hole x) (.hole y)

/-- `x ~ y` and `y ~ x`, as `addBinds` records them. -/
def D_xy : DecisionMap := [(x, .alias y)]
def D_yx : DecisionMap := [(y, .alias x)]

theorem D_xy_built : addBinds [] [(x, .alias y)] = some D_xy ∧
    addBinds [] [(y, .alias x)] = some D_yx := by decide

/-- The four variants: both orientations, the atom on either side. -/
def bA1 : Branch := ⟨D_xy, [(g1, ge1 x)]⟩
def bA2 : Branch := ⟨D_xy, [(g1, ge1 y)]⟩
def bA3 : Branch := ⟨D_yx, [(g1, ge1 x)]⟩
def bA4 : Branch := ⟨D_yx, [(g1, ge1 y)]⟩

/-- What every variant means: the roots agree and are at least one. -/
def AliasMeaning (σ : Valuation) : Prop :=
  Coherent σ ∧ WellTypedValuation S6ctx σ ∧ σ x = σ y ∧ ∃ n, N.L.decode (σ x) = some n ∧ 1 ≤ n

theorem sat_alias1 {σ : Valuation} {i j : ID} : (σ ⊨ [(i, Decision.alias j)]) ↔ σ i = σ j := by
  rw [sat_cons]; simp [Decision.holds, Sat]

theorem holds_A {σ : Valuation} {D : DecisionMap} {i j r : ID}
    (hD : (σ ⊨ D) ↔ σ i = σ j) (hij : (i = x ∧ j = y) ∨ (i = y ∧ j = x))
    (hr : r = x ∨ r = y) :
    (Branch.mk D [(g1, ge1 r)]).Holds S6ctx σ ↔ AliasMeaning σ := by
  have hxy : (σ ⊨ D) ↔ σ x = σ y := by
    rw [hD]
    rcases hij with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact Iff.rfl
    · exact eq_comm
  constructor
  · intro h
    have he := hxy.mp h.sat
    obtain ⟨n, hn, h1⟩ := truth_ge1.mp (h.atoms _ List.mem_cons_self)
    refine ⟨h.coherent, h.wellTyped, he, n, ?_, h1⟩
    rcases hr with rfl | rfl
    · exact hn
    · rw [he]; exact hn
  · rintro ⟨hc, hw, he, n, hn, h1⟩
    refine ⟨hc, hw, hxy.mpr he, ?_⟩
    intro e he'
    simp only [List.mem_singleton] at he'
    subst he'
    refine truth_ge1.mpr ⟨n, ?_, h1⟩
    rcases hr with rfl | rfl
    · exact hn
    · rw [← he]; exact hn

/-- **Z4.** The four variants hold under the same valuations, so they have the same represented
pairs on the public roots. -/
theorem z4 (σ : Valuation) :
    (bA1.Holds S6ctx σ ↔ AliasMeaning σ) ∧ (bA2.Holds S6ctx σ ↔ AliasMeaning σ) ∧
    (bA3.Holds S6ctx σ ↔ AliasMeaning σ) ∧ (bA4.Holds S6ctx σ ↔ AliasMeaning σ) :=
  ⟨holds_A sat_alias1 (.inl ⟨rfl, rfl⟩) (.inl rfl), holds_A sat_alias1 (.inl ⟨rfl, rfl⟩) (.inr rfl),
    holds_A sat_alias1 (.inr ⟨rfl, rfl⟩) (.inl rfl), holds_A sat_alias1 (.inr ⟨rfl, rfl⟩) (.inr rfl)⟩

theorem z4_represented (v : List GTerm) :
    (Represented S6ctx bA2 roots v ↔ Represented S6ctx bA1 roots v) ∧
    (Represented S6ctx bA3 roots v ↔ Represented S6ctx bA1 roots v) ∧
    (Represented S6ctx bA4 roots v ↔ Represented S6ctx bA1 roots v) := by
  have k : ∀ b : Branch, (∀ σ, b.Holds S6ctx σ ↔ AliasMeaning σ) →
      (Represented S6ctx b roots v ↔ Represented S6ctx bA1 roots v) := fun b hb =>
    ⟨fun ⟨σ, h, e⟩ => ⟨σ, (z4 σ).1.mpr ((hb σ).mp h), e⟩,
     fun ⟨σ, h, e⟩ => ⟨σ, (hb σ).mpr ((z4 σ).1.mp h), e⟩⟩
  exact ⟨k _ fun σ => (z4 σ).2.1, k _ fun σ => (z4 σ).2.2.1, k _ fun σ => (z4 σ).2.2.2⟩

theorem bA_valid : bA1.Valid S6ctx ∧ bA2.Valid S6ctx ∧ bA3.Valid S6ctx ∧ bA4.Valid S6ctx :=
  ⟨valid_of (by decide) (by decide) (by decide) (by decide),
   valid_of (by decide) (by decide) (by decide) (by decide),
   valid_of (by decide) (by decide) (by decide) (by decide),
   valid_of (by decide) (by decide) (by decide) (by decide)⟩

/-- Each variant's leaf is witnessed with `[1]`. -/
theorem z4_leaves : [bA1, bA2, bA3, bA4].map (leafLabel S6ctx solver5 32) =
    [some (.witnessed [1]), some (.witnessed [1]), some (.witnessed [1]), some (.witnessed [1])] := by
  decide

/-- **Z4, the valuation of X1 for each variant**: the pair of the two roots decodes to `(n, n)`,
`n ≥ 1`, under a valuation that holds and meets the certificate. -/
theorem z4_joint {b : Branch} (hb : b ∈ [bA1, bA2, bA3, bA4]) :
    ∃ (σ : Valuation) (n : Nat), b.Holds S6ctx σ ∧ ModelCert σ b.log.cols [1] ∧
      Instance σ pxy (n, n) ∧ 1 ≤ n := by
  have hV : b.Valid S6ctx ∧ leafLabel S6ctx solver5 32 b = some (.witnessed [1]) ∧
      (b.Holds S6ctx = AliasMeaning) := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
    rcases hb with rfl | rfl | rfl | rfl
    · exact ⟨bA_valid.1, by decide, funext fun σ => propext (z4 σ).1⟩
    · exact ⟨bA_valid.2.1, by decide, funext fun σ => propext (z4 σ).2.1⟩
    · exact ⟨bA_valid.2.2.1, by decide, funext fun σ => propext (z4 σ).2.2.1⟩
    · exact ⟨bA_valid.2.2.2, by decide, funext fun σ => propext (z4 σ).2.2.2⟩
  have hne : b.log.isEmpty = false := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
    rcases hb with rfl | rfl | rfl | rfl <;> rfl
  obtain ⟨σ, _, hH, hC, _⟩ := joint_of_leaf (a := pxy) hV.1 hV.2.1 hne
    (Pair.L.ValTyped.mk (N.L.ValTyped.hole rfl) (N.L.ValTyped.hole rfl))
  have hM : AliasMeaning σ := by rw [← hV.2.2]; exact hH
  obtain ⟨_, _, he, n, hn, h1⟩ := hM
  exact ⟨σ, n, hH, hC, inst_mk hn (he ▸ hn), h1⟩

/-- Z5's branch: `x ~ y`, `x ≥ 1` and `y ≤ 0`. -/
def bC : Branch := ⟨D_xy, [(g1, ge1 x), (g2, le0 y)]⟩

theorem bC_valid : bC.Valid S6ctx := valid_of (by decide) (by decide) (by decide) (by decide)

/-- No valuation holds for Z5's branch. -/
theorem bC_none (σ : Valuation) : ¬ bC.Holds S6ctx σ := by
  intro h
  have he : σ x = σ y := sat_alias1.mp h.sat
  obtain ⟨n, hn, h1⟩ := truth_ge1.mp (h.atoms _ List.mem_cons_self)
  obtain ⟨n', hn', h0⟩ := truth_le0.mp (h.atoms _ (List.mem_cons_of_mem _ List.mem_cons_self))
  rw [← he, hn] at hn'
  cases hn'
  omega

/-- **Z5.** The canonical store of Z5's branch has no model, no valuation satisfies the branch,
so no valuation of X1 exists; and the leaf check refutes it. -/
theorem z5 : (∀ E, exactStore S6ctx bC.map bC.clog.cols = some E →
      ∀ ρ, ¬ Linear.Models ρ (E.atoms ++ bC.clog.toAtoms)) ∧
    (∀ σ, ¬ bC.Holds S6ctx σ) ∧
    (∀ (m : List Int), ¬ ∃ (σ : Valuation) (v : Nat × Nat), bC.Holds S6ctx σ ∧
      ModelCert σ bC.log.cols (bC.log.expand bC.map m) ∧ Instance σ pxy v) ∧
    leafLabel S6ctx solver5 32 bC = none := by
  refine ⟨fun E hE ρ hm => ?_, bC_none, fun _ ⟨σ, _, h, _⟩ => bC_none σ h, by decide⟩
  obtain ⟨σ, hc, hs, hN, hM⟩ :=
    (exactStore_law bC_valid.ws hE bC.clog.atomsWithin).mp ⟨ρ, hm⟩
  have hA : bC.clog.AllTrue σ := AtomLog.true_iff.mpr ⟨hN, hM⟩
  have hA' := (bC_valid.allTrue_clog hc hs).mp hA
  -- a coherent valuation that satisfies the map and the log: the log's two atoms contradict
  have he : σ x = σ y := sat_alias1.mp hs
  obtain ⟨n, hn, h1⟩ := truth_ge1.mp (hA' _ List.mem_cons_self)
  obtain ⟨n', hn', h0⟩ := truth_le0.mp (hA' _ (List.mem_cons_of_mem _ List.mem_cons_self))
  rw [← he, hn] at hn'
  cases hn'
  omega

/-! ## S8.4 (Z6, Z7, Z8): a projection of an unopened pair -/

/-- **Z6, the check.** Admission by type admits `p.0` with `p` unopened, and agrees with today's
admission where `p` is opened; neither admits `p` itself. -/
theorem z6 : (ge1 p0).refsOKT ctxP [] = true ∧ (ge1 p0).refsOK ctxP [] = false ∧
    (ge1 p0).refsOKT ctxP Dp = (ge1 p0).refsOK ctxP Dp ∧
    (ge1 p).refsOKT ctxP [] = false ∧ (ge1 p).refsOKT ctxP Dp = false := by decide

/-- Z7's branch: `p` unopened, `p.0 ≥ 1` posted. -/
def bZ7 : Branch := ⟨[], [(g1, ge1 p0)]⟩
/-- Z7's branch through X5's store: `p` opened with its one constructor. -/
def bZ7o : Branch := ⟨Dp, [(g1, ge1 p0)]⟩

theorem Dp_built : addBinds [] [(p, .ctor 0 2)] = some Dp := by decide

theorem bZ7o_valid : bZ7o.Valid ctxP := valid_of (by decide) (by decide) (by decide) (by decide)

/-- Opening `p` changes no valuation that holds: `bZ7o` is `bZ7` opened. -/
theorem bZ7_open (σ : Valuation) : bZ7.Holds ctxP σ ↔ bZ7o.Holds ctxP σ :=
  holds_open_iff (S := ctxP) (b := bZ7) (p := p) (s := .prod .nat .nat) rfl rfl

/-- **Z7.** For `p` unopened with `p.0 ≥ 1` posted: X5 admits it, the store through X5 is built,
a model of it is found, and one valuation holds for the **unopened** branch, meets the certificate,
and decodes `p` to a pair whose first field is at least one. -/
theorem z7 : (ge1 p0).refsOKT ctxP bZ7.map = true ∧ (exactStore ctxP bZ7o.map bZ7o.clog.cols).isSome ∧
    leafLabel ctxP solver5 32 bZ7o = some (.witnessed [1]) ∧
    ∃ (σ : Valuation) (n₀ n₁ : Nat), bZ7.Holds ctxP σ ∧ ModelCert σ bZ7.log.cols [1] ∧
      Instance σ (Pair.L.hole p : NN) (n₀, n₁) ∧ 1 ≤ n₀ := by
  have hl : leafLabel ctxP solver5 32 bZ7o = some (.witnessed [1]) := by decide
  refine ⟨by decide, by decide, hl, ?_⟩
  obtain ⟨σ, _, hH, hC, _⟩ := joint_of_leaf (a := (Pair.L.hole p : NN)) bZ7o_valid hl rfl
    (Pair.L.ValTyped.hole rfl)
  have hP : (σ p).ctorIs 0 2 = true := ((sat_cons σ _ _).mp hH.sat).1
  obtain ⟨n₀, hn, h1⟩ := truth_ge1.mp (hH.atoms _ List.mem_cons_self)
  obtain ⟨n₁, hn₁⟩ := liveT_decodes (S := ctxP) hH.wellTyped (x := p1) rfl
  exact ⟨σ, n₀, n₁, (bZ7_open σ).mpr hH, hC, inst_hole hH.coherent hP hn hn₁, h1⟩

#guard leafLabel ctxP solver5 32 bZ7o == some (.witnessed [1])

/-- A number root decided zero: the successor alternative was not selected. -/
def Dn : DecisionMap := [(x, .ctor 0 0)]
/-- The same, with a constructor recorded below the dead field (not a well-scoped map): it does not
make the dead field live. -/
def Dj : DecisionMap := [(x0, .ctor 1 1), (x, .ctor 0 0)]

/-- **Z8 (X8), the test.** Below a dead parent nothing is live, whatever is decided below it; a field
of an undecided number root is not live by type either (two constructors), as today (M5). -/
theorem z8 : liveTB S6ctx Dn x0 = false ∧ liveTB S6ctx Dn (.arg 0 x0) = false ∧
    liveTB S6ctx Dj (.arg 0 x0) = false ∧ (ge1 x0).refsOKT S6ctx Dn = false ∧
    (ge1 (.arg 0 x0)).refsOKT S6ctx Dj = false ∧ (ge1 x0).refsOKT S6ctx [] = false := by decide

/-! ## S8.5: a pair-valued operand stays refused -/

/-- The reason an atom is refused under admission by type, as a message (X7). -/
def refusalT (S : TypingCtx) (D : DecisionMap) (a : LinAtom) : Option String :=
  if a.refsOKT S D then none
  else if a.refs.all (liveTB S D) then
    some "wrong type: an operand is not a number; a linear atom relates numbers, and a pair-valued operand has no linear meaning (X7)"
  else some "dead field: an operand is not live (X5)"

/-- **S8.5.** `p ≥ 1` on the pair root is refused, opened or not, by today's admission (as a wrong
type, `refusalOf`) and by admission by type, with its message. -/
theorem s85 : refusalOf ctxP (α := NN) ⟨Dp, []⟩ (.post g1 (ge1 p)) = some .wrongType ∧
    refusalOf ctxP (α := NN) ⟨[], []⟩ (.post g1 (ge1 p)) = some .wrongType ∧
    refusalT ctxP Dp (ge1 p) = some
      "wrong type: an operand is not a number; a linear atom relates numbers, and a pair-valued operand has no linear meaning (X7)" ∧
    refusalT ctxP [] (ge1 p) = refusalT ctxP Dp (ge1 p) ∧
    refusalT S6ctx Dn (ge1 x0) = some "dead field: an operand is not live (X5)" := by
  decide +kernel

/-! ## Axioms (pinned) -/

/-- info: 'KicsLean.S8.z2' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms z2
/-- info: 'KicsLean.S8.i1_joint' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms i1_joint
/-- info: 'KicsLean.S8.z4_joint' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms z4_joint
/-- info: 'KicsLean.S8.z5' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms z5
/-- info: 'KicsLean.S8.z7' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms z7
/-- info: 'KicsLean.S8.z8' does not depend on any axioms -/
#guard_msgs in #print axioms z8

end KicsLean.S8
