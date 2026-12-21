import KicsLean.AliasBranch
theorem CleapLibraryModule.KicsLean.AliasMatrix.runtime : True := trivial

/-!
# KicsLean.AliasMatrix: the test matrix of step S6 (S6.0, S6.4)

doc/TASK-S6.md "The test matrix", S6.0 and R6.

Two number roots `x` and `y` (`S6ctx`), each possibly opened as a successor, and the atom
`i ≤ 2` (`at2 i`) on a root or a field. Maps are the ones `addBinds` builds from the root
(`D_M1 = addBinds [] [x ↦ succ, x ~ y]`, …; each is checked by `rfl`).

* **S6.0** pinned what the search did before step S7 on each case; since S7 the `today_*` theorems
  pin what the switched search does: admission `refsOK` (through representatives), the raw-column
  store `exactStore`, and one round of `bbfs` on the terms `tM1`, `tM2`, `tM5`, `tM7`.
* **S6.4 (R6)** states each case as a statement about **represented assignments** (X6): the
  valuations that hold for the branch, projected to the public roots `[x, y]` (`Represented`), or as
  a refusal. The internal columns of the store are not compared (X6): `exactStoreA_law` relates the
  store to the branch's valuations, whatever its columns.

**M2's reading.** Once `x` is opened, `addBinds` records an alias from the undecided side whichever
orientation `=:=` gives (`D_M1` is built from `x ~ y` and from `y ~ x`). The other orientation of
the brief is therefore the alias made **before** `x` is opened: `x ↦ y` is recorded and the
constructor lands on `y` (`D_M2`); the post goes through the aliased side, `x.0`.

**M7's finding.** In `t6`'s shape, `x =:= succ y` records `x ↦ succ` and `x.0 ~ y`: `x.0` is in the
raw scope, so the search admitted both atoms already before step S7 (`today_M7`). The refusal of REPORT-S4 F1 is the
shape of M1 and M2 (the field of an aliased **parent**), not `t6`'s.
-/

namespace KicsLean.S6

open DecisionMap Linear

/-! ## The setup -/

def x : ID := .prog [0]
def y : ID := .prog [1]
def x0 : ID := .arg 0 x
def y0 : ID := .arg 0 y
def g0 : ID := .prog [2]
def g1 : ID := .prog [3]
def g2 : ID := .prog [4]

/-- Both roots are numbers. -/
def S6ctx : TypingCtx := fun p => if p = [0] ∨ p = [1] then some (.data .nat) else none

/-- The atom `i ≤ 2`. -/
def at2 (i : ID) : LinAtom := ⟨[(i, 1)], -2, .le⟩

/-- The public roots. -/
def roots : List ID := [x, y]

/-- **X6. Represented assignments**: the values on the roots `R` of the valuations that hold for the
branch. -/
def Represented (S : TypingCtx) (b : Branch) (R : List ID) (v : List GTerm) : Prop :=
  ∃ σ, b.Holds S σ ∧ R.map σ = v

/-- M1: `x` opened, then `x ~ y`. -/
def D_M1 : DecisionMap := [(y, .alias x), (x, .ctor 1 1)]
/-- M2: `x ~ y` first, then `x` opened: the constructor lands on `y`. -/
def D_M2 : DecisionMap := [(y, .ctor 1 1), (x, .alias y)]
/-- M3, before the alias: `x` opened. -/
def D_x : DecisionMap := [(x, .ctor 1 1)]
/-- M5: neither opened, aliased. -/
def D_M5 : DecisionMap := [(x, .alias y)]
/-- M6, before the alias: both opened. -/
def D_xy : DecisionMap := [(y, .ctor 1 1), (x, .ctor 1 1)]
/-- M6, after `x ~ y`: the fields are aliased, `x.0 ~ y.0`. -/
def D_M6 : DecisionMap := [(x0, .alias y0), (y, .ctor 1 1), (x, .ctor 1 1)]
/-- M7, `t6`'s shape: `x =:= succ y` records `x ↦ succ` and `x.0 ~ y`. -/
def D_M7 : DecisionMap := [(x0, .alias y), (x, .ctor 1 1)]

theorem D_M1_built : addBinds [] [(x, .ctor 1 1), (x, .alias y)] = some D_M1 := rfl
theorem D_M1_built' : addBinds [] [(x, .ctor 1 1), (y, .alias x)] = some D_M1 := rfl
theorem D_M2_built : addBinds [] [(x, .alias y), (x, .ctor 1 1)] = some D_M2 := rfl
theorem D_M5_built : addBinds [] [(x, .alias y)] = some D_M5 := rfl
theorem D_M6_built : addBinds D_xy [(x, .alias y)] = some D_M6 := rfl
theorem D_M7_built : addBinds [] [(x, .ctor 1 1), (x0, .alias y)] = some D_M7 := rfl

/-! ## The terms, for whole rounds -/

/-- M1 as a term: bind `x ↦ succ, x ~ y`, then the atom on `y.0`. -/
def tM1 : N.L := .guard g0 (.bind [(x, .ctor 1 1), (x, .alias y)]) (.guard g1 (.atom (at2 y0)) .zero)
/-- M2 as a term: bind `x ~ y, x ↦ succ`, then the atom on `x.0`. -/
def tM2 : N.L := .guard g0 (.bind [(x, .alias y), (x, .ctor 1 1)]) (.guard g1 (.atom (at2 x0)) .zero)
/-- M5 as a term: bind `x ~ y`, then the atom on `y.0`. -/
def tM5 : N.L := .guard g0 (.bind [(x, .alias y)]) (.guard g1 (.atom (at2 y0)) .zero)
/-- M7 as a term: `x =:= succ y`, then an atom on `x`, then one on `x.0`. -/
def tM7 : N.L := .guard g0 (.bind [(x, .ctor 1 1), (x0, .alias y)])
  (.guard g1 (.atom (at2 x)) (.guard g2 (.atom (at2 x0)) .zero))

/-- One round of the search (through representatives since step S7). -/
def today (t : N.L) : BResult N.L := bbfs S6ctx t 50 [Branch.root] [] ⟨[], Flags.none, [], 0⟩

def logs (r : BResult N.L) : List AtomLog := r.answers.map (·.branch.log)

/-! ## S6.0, after the switch of step S7

Step S6 pinned here what the search did before S7 (M1, M2 and M5 refused as dead fields; M3, M6, M7
admitted; no store for `y.0` in raw scope). Since S7 the search admits through representatives
(`refsOK` checks `Reach`); the earlier pins are recorded in doc/reports/REPORT-S7.md (I1) and in
`KicsLean.S7Matrix`. -/

/-- M1 since S7: the field of the aliased parent is admitted, and the round answers with it logged. -/
theorem today_M1 : (at2 y0).refsOK S6ctx D_M1 = true ∧ (today tM1).answers.length = 1 ∧
    (today tM1).refused = [] := by decide
/-- M2 since S7: the same, through the other side. -/
theorem today_M2 : (at2 x0).refsOK S6ctx D_M2 = true ∧ (today tM2).answers.length = 1 ∧
    (today tM2).refused = [] := by decide
/-- M3/M4: the post on the opened side is admitted, before and after the alias. -/
theorem today_M3 : (at2 x0).refsOK S6ctx D_x = true ∧ (at2 x0).refsOK S6ctx D_M1 = true := by decide
/-- M5: refused, as before. -/
theorem today_M5 : (at2 y0).refsOK S6ctx D_M5 = false ∧ (today tM5).refused = [⟨g1, .deadField⟩] := by
  decide
/-- M6: the post on `x.0` before the alias is admitted, stays admitted after it, and the guard probed
again under the alias goes on (raw payloads compared). -/
theorem today_M6 : (at2 x0).refsOK S6ctx D_xy = true ∧ (at2 x0).refsOK S6ctx D_M6 = true ∧
    N.L.bprobe ⟨D_M6, [(g1, at2 x0)]⟩ (.guard g1 (.atom (at2 x0)) .zero) = .value .zero :=
  ⟨by decide, by decide, rfl⟩
/-- M7: both atoms admitted, one answer whose log holds both. -/
theorem today_M7 : (at2 x).refsOK S6ctx D_M7 = true ∧ (at2 x0).refsOK S6ctx D_M7 = true ∧
    logs (today tM7) = [[(g2, at2 x0), (g1, at2 x)]] ∧ (today tM7).refused = [] := by decide
/-- The raw-column store of M1's log column `y.0` is still not built (it is out of raw scope); the
store the search builds reads it as `x.0` (`M1`). -/
theorem today_store_M1 : (exactStore S6ctx D_M1 [y0]).isNone = true := by decide

/-! ## S6.4: the matrix (R6) -/

section Lemmas

variable {σ : Valuation}

theorem truth_at2 {i j : ID} (h : σ i = σ j) : (at2 i).truth σ = (at2 j).truth σ := by
  simp [LinAtom.truth, LinAtom.truthR, at2, LinAtom.sumRead, h]

/-- The fields of two equal successors are equal. -/
theorem field_eq (hc : Coherent σ) {u v : ID} (he : σ u = σ v) (ha : 0 < (σ u).arity) :
    σ (.arg 0 u) = σ (.arg 0 v) := by
  have h1 := hc.getElem? ha
  have h2 := hc.getElem? (he ▸ ha)
  rw [he] at h1
  exact Option.some.inj (h1.symm.trans h2)

theorem sat_M1 : (σ ⊨ D_M1) ↔ σ y = σ x ∧ (σ x).ctorIs 1 1 = true := by
  simp [Sat, D_M1, Decision.holds]

theorem sat_M2 : (σ ⊨ D_M2) ↔ (σ y).ctorIs 1 1 = true ∧ σ x = σ y := by
  simp [Sat, D_M2, Decision.holds]

theorem arity_of_ctorIs {g : GTerm} (h : g.ctorIs 1 1 = true) : 0 < g.arity := by
  obtain ⟨as, rfl, hl⟩ := GTerm.ctorIs_iff.mp h
  simp [GTerm.arity, hl]

end Lemmas

/-- The branch of M1, its atom posted through the alias. -/
def bM1 : Branch := ⟨D_M1, [(g1, at2 y0)]⟩
/-- The branch of M2. -/
def bM2 : Branch := ⟨D_M2, [(g1, at2 x0)]⟩

/-- **M1, admitted.** The atom on `y.0` is admitted through `x`'s decision, the search
answers with it logged, and the store reads the column as `x.0` (its representative). -/
theorem M1 : (at2 y0).refsOK S6ctx D_M1 = true ∧ logs (today tM1) = [bM1.log] ∧
    (today tM1).refused = [] ∧ bM1.log.canonize D_M1 = [(g1, at2 x0)] ∧
    (exactStoreA S6ctx D_M1 bM1.log).map (·.cols) = some [x0] := by decide

theorem M1_valid : bM1.Valid S6ctx :=
  ⟨wellScoped_sound (by decide), (compatibleB_iff _ _).mp (by decide),
    fun e he z hz => (LinAtom.refsOK_spec (a := at2 y0) (by decide) z (by
      simp only [bM1, List.mem_singleton] at he; subst he; exact hz)), by decide⟩

/-- M1's store relates the column to `x.0`: a model of it gives a valuation that satisfies the map
and makes the atom on `y.0` true (R4), and every valuation that holds gives a model (R4). -/
theorem M1_store : ∃ E, exactStoreA S6ctx D_M1 bM1.log = some E ∧ E.cols = [x0] ∧
    ((∃ ρ, Linear.Models ρ (E.atoms ++ bM1.clog.toAtoms)) ↔
      ∃ σ, Coherent σ ∧ (σ ⊨ D_M1) ∧ bM1.log.AllTrue σ) := by
  obtain ⟨E, hE⟩ := exactStoreA_of_valid M1_valid
  change exactStoreA S6ctx D_M1 bM1.log = some E at hE
  have hc : E.cols = [x0] := by
    have := congrArg (Option.map (·.cols)) hE
    rw [M1.2.2.2.2] at this
    exact (Option.some.inj this).symm
  exact ⟨E, hE, hc, exactStoreA_law M1_valid hE⟩

/-- **M2, admitted**, and **the same represented assignments** as M1: under every valuation, M1's
branch holds exactly when M2's does. -/
theorem M2_admitted : (at2 x0).refsOK S6ctx D_M2 = true ∧ logs (today tM2) = [bM2.log] ∧
    (today tM2).refused = [] := by decide

theorem M2_holds_iff (σ : Valuation) : bM1.Holds S6ctx σ ↔ bM2.Holds S6ctx σ := by
  have key : ∀ (hc : Coherent σ), (σ ⊨ D_M1) ∨ (σ ⊨ D_M2) →
      σ x = σ y ∧ (σ x).ctorIs 1 1 = true ∧ σ x0 = σ y0 := by
    intro hc h
    have hxy : σ x = σ y ∧ (σ x).ctorIs 1 1 = true := by
      rcases h with h | h
      · obtain ⟨h1, h2⟩ := sat_M1.mp h; exact ⟨h1.symm, h2⟩
      · obtain ⟨h1, h2⟩ := sat_M2.mp h; exact ⟨h2, h2 ▸ h1⟩
    exact ⟨hxy.1, hxy.2, field_eq hc hxy.1 (arity_of_ctorIs hxy.2)⟩
  have atoms : ∀ (h0 : σ x0 = σ y0), bM1.log.AllTrue σ ↔ bM2.log.AllTrue σ := by
    intro h0
    simp only [AtomLog.AllTrue, bM1, bM2, List.mem_singleton, forall_eq]
    rw [truth_at2 h0.symm]
  constructor
  · intro h
    obtain ⟨h1, h2, h3⟩ := key h.coherent (.inl h.sat)
    exact ⟨h.coherent, h.wellTyped, sat_M2.mpr ⟨h1 ▸ h2, h1⟩, (atoms h3).mp h.atoms⟩
  · intro h
    obtain ⟨h1, h2, h3⟩ := key h.coherent (.inr h.sat)
    exact ⟨h.coherent, h.wellTyped, sat_M1.mpr ⟨h1.symm, h2⟩, (atoms h3).mpr h.atoms⟩

theorem M2 (v : List GTerm) : Represented S6ctx bM1 roots v ↔ Represented S6ctx bM2 roots v :=
  ⟨fun ⟨σ, h, e⟩ => ⟨σ, (M2_holds_iff σ).mp h, e⟩, fun ⟨σ, h, e⟩ => ⟨σ, (M2_holds_iff σ).mpr h, e⟩⟩

/-- M3's branch before the alias. -/
def bM3old : Branch := ⟨D_x, [(g1, at2 x0)]⟩
/-- M3's branch after the alias. -/
def bM3 : Branch := ⟨D_M1, [(g1, at2 x0)]⟩

theorem M3_old_valid : bM3old.Valid S6ctx :=
  ⟨wellScoped_sound (by decide), (compatibleB_iff _ _).mp (by decide),
    fun e he z hz => (LinAtom.refsOK_spec (a := at2 x0) (by decide) z (by
      simp only [bM3old, List.mem_singleton] at he; subst he; exact hz)), by decide⟩

/-- **M3.** Post on `x.0`, then alias `x` and `y`: the post stays admitted, its reading through the
representatives is unchanged (`x.0` is its own representative before and after), and every
valuation that holds for the new branch holds for the old one (a model of the new store restricts to
one of the old, by R4 at both maps). -/
theorem M3 : bM3.Valid S6ctx ∧ bM3.log.canonize D_M1 = bM3old.log.canonize D_x ∧
    ∀ σ, bM3.Holds S6ctx σ → bM3old.Holds S6ctx σ := by
  have hsub : ∀ e ∈ D_x, e ∈ D_M1 := by decide
  have hs := fun σ => M3_old_valid.stable (S := S6ctx) (wellScoped_sound (by decide))
    ((compatibleB_iff _ _).mp (by decide)) hsub (σ := σ)
  exact ⟨(hs (fun _ => .app 0 [])).1, by decide, fun σ => (hs σ).2⟩

/-- **M4.** Alias first, then the same post: admitted, and the same branch as M3, hence the same
represented assignments. -/
theorem M4 : addBinds [] [(x, .ctor 1 1), (x, .alias y)] = some bM3.map ∧
    (at2 x0).refsOK S6ctx D_M1 = true ∧ ∀ v, Represented S6ctx bM3 roots v ↔ Represented S6ctx bM3 roots v :=
  ⟨rfl, by decide, fun _ => Iff.rfl⟩

/-- **M5.** Neither opened, aliased, post on `y.0` (or on `x.0`): refused, there is no decision to
locate; the search refuses it as a dead field. -/
theorem M5 : (at2 y0).refsOK S6ctx D_M5 = false ∧ (at2 x0).refsOK S6ctx D_M5 = false ∧
    (today tM5).refused = [⟨g1, .deadField⟩] ∧ (today tM5).answers.length = 0 := by decide

/-- **M6.** A guard on `x.0` posted with both roots opened, then `x ~ y` (the fields are aliased,
and `x.0`'s representative becomes `y.0`), then the same guard probed again: no clash and one log
entry, because the log keeps the raw payload (X3). A log that kept payloads read through the
representatives would clash with itself: `x.0`'s reading changed between the two probes. -/
theorem M6 : D_M6.canon x0 = y0 ∧ D_xy.canon x0 = x0 ∧
    N.L.bprobe ⟨D_M6, [(g1, at2 x0)]⟩ (.guard g1 (.atom (at2 x0)) .zero) = .value .zero ∧
    N.L.bprobe ⟨D_M6, AtomLog.canonize D_M6 [(g1, at2 x0)]⟩ (.guard g1 (.atom (at2 x0)) .zero) =
      .clash g1 (at2 x0) :=
  ⟨by decide, by decide, rfl, rfl⟩

/-- **M7.** `t6`'s shape: both atoms admitted, by the present admission and the alias-aware one; the
store reads `x.0` through its representative `y`. -/
theorem M7 : (at2 x).refsOK S6ctx D_M7 = true ∧ (at2 x0).refsOK S6ctx D_M7 = true ∧
    logs (today tM7) = [[(g2, at2 x0), (g1, at2 x)]] ∧ (today tM7).refused = [] ∧
    AtomLog.canonize D_M7 [(g2, at2 x0), (g1, at2 x)] = [(g2, at2 y), (g1, at2 x)] := by decide

/-! ## Axioms (pinned) -/

/-- info: 'KicsLean.S6.M2' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms M2
/-- info: 'KicsLean.S6.M1_store' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms M1_store

end KicsLean.S6
