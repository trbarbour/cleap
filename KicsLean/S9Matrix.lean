import KicsLean.S8Matrix
import KicsLean.Derive
import KicsLean.SortedTests

/-!
# KicsLean.S9Matrix: the transition at a post, the cases (step S9)

doc/TASK-S9.md S9.0 and S9.4; the operation is `KicsLean.Prepare` (S9.1), the universe and the
invariant are in `KicsLean.Derive` (S9.2), and the switch is in `KicsLean.BranchSearch` (S9.3).
Every search below is the running branch search (`searchB`), not a model of it.

* **S9.0 (Z1, I1).** The term `t g` posts `p.0 ≥ 1` for a pair root `p` that nothing else uses.
  `N.L.roots` skips an atom, so the term's roots are empty (`roots_nil`); after the opening the
  map is `[(p, ctor 0 2)]`, which the old universe does not contain (`not_rootsIn`), and the old size
  bound counts one possible post and no position against a branch of size two (`old_bound_fails`).
  Before the switch the search refused the post as a dead field (`i1_old`, through today's
  admission `refsOK` and its reason, which the search used until S9.3).
* **S9.4 (Z6–Z8, I2–I4, I6).** The term after the switch (`i2`), the leaf refuted (`i3`), the two
  refusals kept (`i4`), the nested projection and both orientations of an alias (`z7_*`), two
  projections in one atom and in two atoms (`z8_*`), the cost of the walk (`i6`); derivations at
  every coherent, well-typed valuation that makes the atoms true (`derivation_of_guards`), a run
  theorem (`z6_run`) and the witness's reading of `p` (`z6_witness`).
-/

namespace KicsLean.S9

open DecisionMap Linear KicsLean.S6 KicsLean.S7 KicsLean.S8

/-! ## The setup -/

/-- A second pair root of two numbers, for the alias (Z7). -/
def r : ID := .prog [9]

/-- `x`, `y` numbers; `p`, `r` pairs of numbers; `q` a number beside a pair of numbers. -/
def ctx : TypingCtx := fun z =>
  if z = [0] ∨ z = [1] then some (.data .nat)
  else if z = [7] ∨ z = [9] then some (.data (.prod .nat .nat))
  else if z = [8] then some (.data (.prod .nat (.prod .nat .nat)))
  else none

/-- Guard keys. -/
def g : ID := .prog [50]
def g' : ID := .prog [51]
def gb : ID := .prog [52]

/-- **The brief's term**: post `p.0 ≥ 1`, then zero. -/
def t (k : ID) : N.L := .guard k (.atom (ge1 p0)) .zero
/-- I3: `p.0 ≥ 1`, then `p.0 ≤ 0`. -/
def tC : N.L := .guard g (.atom (ge1 p0)) (.guard g' (.atom (le0 p0)) .zero)
/-- I4: a field of the undecided number root `x`. -/
def tX : N.L := .guard g (.atom (ge1 (.arg 0 x))) .zero
/-- I4: the pair root `p` as an operand. -/
def tP : N.L := .guard g (.atom (ge1 p)) .zero
/-- Z7: the nested projection `q.1.0`. -/
def tN : N.L := .guard g (.atom (ge1 q10)) .zero
/-- Z7: `p ~ r`, then `p.0 ≥ 1`. -/
def tAl : N.L := .guard gb (.bind [(p, .alias r)]) (t g)
/-- Z7, the other orientation: `r ~ p`, then `p.0 ≥ 1`. -/
def tAr : N.L := .guard gb (.bind [(r, .alias p)]) (t g)
/-- Z8: `p.0 + p.1 ≥ 2`, one atom on both fields. -/
def sum2 : LinAtom := ⟨[(p0, -1), (p1, -1)], 2, .le⟩
def tS1 : N.L := .guard g (.atom sum2) .zero
/-- Z8: `p.0 ≥ 1`, then `p.1 ≥ 1`, two atoms. -/
def tS2 : N.L := .guard g (.atom (ge1 p0)) (.guard g' (.atom (ge1 p1)) .zero)

/-- A round of the running search, viewed: each candidate's map, log and label; the refusals; the
nodes; exhaustive. -/
structure View where
  cands : List (List (ID × Decision) × List (ID × LinAtom) × BLabel)
  refused : List Refusal
  nodes : Nat
  exhaustive : Bool
  deriving DecidableEq, Repr

/-- The view of a round of the running search (solver with the interval closer, budget twenty). -/
def view (u : N.L) : View :=
  let res := searchB ctx solver5 100 u 20
  ⟨res.candidates.map fun c => (c.answer.branch.map, c.answer.branch.log, c.label), res.refused,
    res.nodes, res.exhaustive⟩

/-! ## S9.0 (Z1, I1): the gap, and today's refusal -/

/-- **Z1.** `N.L.roots` skips an atom: the term's roots are empty. -/
theorem roots_nil (k : ID) : N.L.roots (t k) = [] := rfl

/-- **Z1.** The opened map is not rooted in the term's roots: `RootsIn`, the old fourth field of the
derivation's invariant, is false for it. -/
theorem not_rootsIn (k : ID) : ¬ RootsIn (N.L.roots (t k)) [(p, .ctor 0 2)] := by
  intro h
  exact nomatch (h _ List.mem_cons_self).1

/-- **Z1, the old size bound fails.** Over the old universe (the term's roots), the bound is no
position and one possible post, whatever the valuation; the opened branch has one map entry and
one log entry. -/
theorem old_bound_fails (σ : Valuation) (k : ID) :
    (univ σ (fun r => sizeOf (σ (.prog r))) (N.L.roots (t k))).length + (N.L.posts σ (t k)).length
      = 1 ∧
    ([(p, Decision.ctor 0 2)] : DecisionMap).length + ([(k, ge1 p0)] : AtomLog).length = 2 := by
  refine ⟨?_, rfl⟩
  simp only [univ, t, N.L.posts]
  split <;> rfl

/-- **I1, pinned before the switch.** Today's admission (`refsOK`, the search's check until S9.3)
refuses `p.0` on the empty map, and the reason it reported is a dead field: `p.0` is not reachable.
The search after the switch opens `p` instead (`i2`). -/
theorem i1_old : (ge1 p0).refsOK ctx [] = false ∧ (ge1 p0).refs.all (DecisionMap.reachB [] []) = false := by
  decide

/-! ## S9.1 (Z2): the operation on the cases -/

/-- **Z2 on the cases.** `p.0` opens `p`; `q.1.0` opens `q` then `q.1`, top-down; `p.0` through the
alias `p ~ r` opens the representative `r`; a field of a number root and a pair operand are refused,
with their reasons; an admitted atom is prepared with no opening; preparing twice is once. -/
theorem z2_cases :
    preparePost ctx [] (ge1 p0) = .ok [(p, .ctor 0 2)] ∧
    preparePost ctx [] (ge1 q10) = .ok [(q1, .ctor 0 2), (q, .ctor 0 2)] ∧
    preparePost ctx [(p, .alias r)] (ge1 p0) = .ok [(r, .ctor 0 2), (p, .alias r)] ∧
    preparePost ctx [] (ge1 (.arg 0 x)) = .refused .deadField ∧
    preparePost ctx [] (ge1 p) = .refused .wrongType ∧
    preparePost ctx [(p, .ctor 0 2)] (ge1 p0) = .ok [(p, .ctor 0 2)] ∧
    preparePost ctx [] sum2 = .ok [(p, .ctor 0 2)] := by
  decide

/-! ## S9.4: the running search -/

/-- **I2.** One answer; the map holds `p`'s constructor; the log holds the raw atom; the leaf's
model gives `p.0` one; nothing refused; exhaustive. -/
theorem i2 : view (t g) =
    ⟨[([(p, .ctor 0 2)], [(g, ge1 p0)], .witnessed [1])], [], 2, true⟩ := by
  decide +kernel

/-- **I3.** `p.0 ≥ 1` and `p.0 ≤ 0`: the leaf is refuted; no answer; no refusal. -/
theorem i3 : view tC = ⟨[], [], 3, true⟩ := by
  decide +kernel

/-- **I4.** A field of an undecided number root is still a dead field (a number has two
constructors), and a pair root as an operand is still a wrong type. -/
theorem i4 : view tX = ⟨[], [⟨g, .deadField⟩], 1, false⟩ ∧
    view tP = ⟨[], [⟨g, .wrongType⟩], 1, false⟩ := by
  decide +kernel

/-- **Z7, nested.** `q.1.0 ≥ 1`: `q` and `q.1` opened, top-down, in one post. -/
theorem z7_nested : view tN =
    ⟨[([(q1, .ctor 0 2), (q, .ctor 0 2)], [(g, ge1 q10)], .witnessed [1])], [], 2, true⟩ := by
  decide +kernel

/-- **Z7, through an alias**, `p ~ r`: the opening goes to the representative `r`; the log keeps the
raw `p.0`. -/
theorem z7_alias : view tAl =
    ⟨[([(r, .ctor 0 2), (p, .alias r)], [(g, ge1 p0)], .witnessed [1])], [], 3, true⟩ := by
  decide +kernel

/-- **Z7, the other orientation**, `r ~ p`: `p` is its own representative and is opened. -/
theorem z7_alias' : view tAr =
    ⟨[([(p, .ctor 0 2), (r, .alias p)], [(g, ge1 p0)], .witnessed [1])], [], 3, true⟩ := by
  decide +kernel

/-- **Z8, one atom on both fields**: one opening. -/
theorem z8_one : view tS1 =
    ⟨[([(p, .ctor 0 2)], [(g, sum2)], .witnessed [0, 2])], [], 2, true⟩ := by
  decide +kernel

/-- **Z8, two atoms**: the first opens `p`, the second finds it decided (one opening, the map
unchanged by the second post). -/
theorem z8_two : view tS2 =
    ⟨[([(p, .ctor 0 2)], [(g', ge1 p1), (g, ge1 p0)], .witnessed [1, 1])], [], 3, true⟩ := by
  decide +kernel

/-- **Z8, the second post on its own**: at the branch after the first, the walk passes the decided
parent and opens nothing. -/
theorem z8_second : preparePost ctx [(p, .ctor 0 2)] (ge1 p1) = .ok [(p, .ctor 0 2)] := by
  decide

/-- **I6, the cost of X4**: the walk's length and the openings, apart from the nodes (two for `t g`
and for `q.1.0`: the post and the value) and from the branching (one child per post). -/
theorem i6 :
    (prepareCost (ge1 p0), (preparePost ctx [] (ge1 p0)).openings []) = (2, 1) ∧
    (prepareCost (ge1 q10), (preparePost ctx [] (ge1 q10)).openings []) = (3, 2) ∧
    (prepareCost sum2, (preparePost ctx [] sum2).openings []) = (4, 1) := by
  decide

/-! ## Z6–Z8: derivations, through the derivation theorem with the enlarged universe -/

/-- **Z5 on a hand-built term.** A good, typed reference term whose guards reuse a key only with one
payload, and whose atoms refer only to number fields along paths of single-constructor parents,
has a derivation at every coherent, well-typed valuation under which its joint meaning is a value:
legality is stated through `preparePost` and holds at every branch (`preparePost_ok_of_solePath`). -/
theorem derivation_of_guards {S : TypingCtx} {u : N.L} (hG : Simulates.Good (β := Nat) [] u)
    (ht : TermTyping.Typed (β := Nat) S u) (hK : KeysOK (N.L.guards u) = true)
    (hP : (N.L.guards u).all (fun e => e.2.refs.all fun z => solePathB S z && typeCodeOf S z == some .nat)
      = true)
    {σ : Valuation} (hc : Coherent σ) (hw : WellTypedValuation S σ) {v : Nat}
    (hv : BranchTerm.semA σ u = .value v) :
    ∃ d b a, JDerivation S u σ d b a ∧ Instance σ a v := by
  refine derivation_of_semA_legal hG ht (N.L.keyCons_of_guards hK) ?_ hc hw hv
  intro b hI k a h
  have hm := N.L.posts_sub_guards σ u (DemandBound.posts_mem_nil (β := Nat) hG hI.valid hI.holds h)
  have ha := List.all_eq_true.mp hP _ hm
  obtain ⟨D', hD'⟩ := preparePost_ok_of_solePath hI.valid fun z hz => by
    have := List.all_eq_true.mp ha z hz
    simp only [Bool.and_eq_true, beq_iff_eq] at this
    exact ⟨solePathB_sound S z this.1, this.2⟩
  simp only at hD'
  rw [hD']
  rfl

theorem t_good (k : ID) : Simulates.Good (β := Nat) [] (t k) := .guard ⟨trivial, fun _ h => nomatch h⟩ .zero
theorem t_typed (k : ID) : TermTyping.Typed (β := Nat) ctx (t k) := .guard trivial .zero

/-- **Z6, the derivation.** At every coherent, well-typed valuation with `p.0 ≥ 1`. -/
theorem z6_derivation {σ : Valuation} (hc : Coherent σ) (hw : WellTypedValuation ctx σ)
    (h1 : (ge1 p0).truth σ = true) : ∃ d b a, JDerivation ctx (t g) σ d b a ∧ Instance σ a 0 :=
  derivation_of_guards (t_good g) (t_typed g) (by decide) (by decide) hc hw
    (by simp [BranchTerm.semA, N.L.semA, t, h1])

/-- A binding guard that aliases two roots is good in the empty scope. -/
theorem guardOK_alias (i j : ID) (hi : ∃ q, i = .prog q) (hj : ∃ q, j = .prog q) :
    GuardOK [] (.bind [(i, .alias j)]) := by
  obtain ⟨_, rfl⟩ := hi
  obtain ⟨_, rfl⟩ := hj
  refine ⟨⟨trivial, fun _ h => by cases h; trivial, trivial⟩, fun bs hbs D _ _ => ?_⟩
  cases hbs
  exact ⟨⟨trivial, fun _ h => by cases h; trivial⟩, fun _ _ => trivial⟩

theorem tN_good : Simulates.Good (β := Nat) [] tN := .guard ⟨trivial, fun _ h => nomatch h⟩ .zero
theorem tN_typed : TermTyping.Typed (β := Nat) ctx tN := .guard trivial .zero
theorem tAl_good : Simulates.Good (β := Nat) [] tAl :=
  .guard (guardOK_alias _ _ ⟨_, rfl⟩ ⟨_, rfl⟩) (t_good g)
theorem tAl_typed : TermTyping.Typed (β := Nat) ctx tAl :=
  .guard (SortedTests.constraintOK_of_check (by decide)) (t_typed g)
theorem tAr_good : Simulates.Good (β := Nat) [] tAr :=
  .guard (guardOK_alias _ _ ⟨_, rfl⟩ ⟨_, rfl⟩) (t_good g)
theorem tAr_typed : TermTyping.Typed (β := Nat) ctx tAr :=
  .guard (SortedTests.constraintOK_of_check (by decide)) (t_typed g)
theorem tS1_good : Simulates.Good (β := Nat) [] tS1 := .guard ⟨trivial, fun _ h => nomatch h⟩ .zero
theorem tS1_typed : TermTyping.Typed (β := Nat) ctx tS1 := .guard trivial .zero
theorem tS2_good : Simulates.Good (β := Nat) [] tS2 :=
  .guard ⟨trivial, fun _ h => nomatch h⟩ (.guard ⟨trivial, fun _ h => nomatch h⟩ .zero)
theorem tS2_typed : TermTyping.Typed (β := Nat) ctx tS2 := .guard trivial (.guard trivial .zero)

/-- **Z7, the derivations.** The nested projection, and `p.0` through the alias in both
orientations, at every coherent, well-typed valuation that makes the guards true. -/
theorem z7_derivation {σ : Valuation} (hc : Coherent σ) (hw : WellTypedValuation ctx σ) :
    ((ge1 q10).truth σ = true → ∃ d b a, JDerivation ctx tN σ d b a ∧ Instance σ a 0) ∧
    ((Constraint.bind [(p, .alias r)]).holds σ = true → (ge1 p0).truth σ = true →
      ∃ d b a, JDerivation ctx tAl σ d b a ∧ Instance σ a 0) ∧
    ((Constraint.bind [(r, .alias p)]).holds σ = true → (ge1 p0).truth σ = true →
      ∃ d b a, JDerivation ctx tAr σ d b a ∧ Instance σ a 0) := by
  refine ⟨fun h1 => ?_, fun hb h1 => ?_, fun hb h1 => ?_⟩
  · exact derivation_of_guards tN_good tN_typed (by decide) (by decide) hc hw
      (by simp [BranchTerm.semA, N.L.semA, tN, h1])
  · exact derivation_of_guards tAl_good tAl_typed (by decide) (by decide) hc hw
      (by simp only [BranchTerm.semA, N.L.semA, tAl, t, hb, h1, ite_true])
  · exact derivation_of_guards tAr_good tAr_typed (by decide) (by decide) hc hw
      (by simp only [BranchTerm.semA, N.L.semA, tAr, t, hb, h1, ite_true])

/-- **Z8, the derivations.** Two projections in one atom, and in two successive atoms. -/
theorem z8_derivation {σ : Valuation} (hc : Coherent σ) (hw : WellTypedValuation ctx σ) :
    (sum2.truth σ = true → ∃ d b a, JDerivation ctx tS1 σ d b a ∧ Instance σ a 0) ∧
    ((ge1 p0).truth σ = true → (ge1 p1).truth σ = true →
      ∃ d b a, JDerivation ctx tS2 σ d b a ∧ Instance σ a 0) := by
  refine ⟨fun h1 => ?_, fun h1 h2 => ?_⟩
  · exact derivation_of_guards tS1_good tS1_typed (by decide) (by decide) hc hw
      (by simp [BranchTerm.semA, N.L.semA, tS1, h1])
  · exact derivation_of_guards tS2_good tS2_typed (by decide) (by decide) hc hw
      (by simp [BranchTerm.semA, N.L.semA, tS2, h1, h2])

/-! ## Z6: the run, and the witness's reading -/

/-- The program of the brief's term, with no fuel. -/
def tR : Refining N.L := ⟨fun _ _ => t g, fun _ _ => N.L.Approx.refl _⟩

/-- At most one child per branch: a post has one child or none (X4: an opening adds no branching). -/
theorem t_branching (m : Nat) : BBranching ctx (tR.run m Supply.root) 1 := by
  intro b
  show (bchildren ctx b (N.L.bprobe b (t g))).length ≤ 1
  simp only [t, N.L.bprobe]
  split
  · simp only [bchildren]; split <;> simp
  · split <;> simp [bchildren]

/-- The value of the term is reached only past the post: its branch has a log. -/
theorem t_log {b : Branch} {a : N.L} (h : N.L.bprobe b (t g) = .value a) : b.log.isEmpty = false := by
  cases hl : b.log with
  | nil => simp [t, N.L.bprobe, hl] at h
  | cons _ _ => rfl

/-- **Z6, the run.** At every coherent, well-typed valuation with `p.0 ≥ 1`, from one stage on,
every round of the reference schedule witnesses a leaf of a derivation whose value observes zero,
and the leaf holds under the valuation. -/
theorem z6_run {σ : Valuation} (hc : Coherent σ) (hw : WellTypedValuation ctx σ)
    (h1 : (ge1 p0).truth σ = true) :
    ∃ b a J, Instance σ a 0 ∧ ∀ j, J ≤ j → ∃ m, ⟨⟨a, b⟩, .witnessed m⟩ ∈
      (roundI ctx 5 (refSchedule fun _ => none) tR.run j).candidates ∧ b.Holds ctx σ := by
  obtain ⟨d, b, a, hD, hI⟩ := z6_derivation hc hw h1
  obtain ⟨J, hJ⟩ := run_witnessed_valid (β := Nat) ctx (fun _ => none) 5 tR (n := 0) (A := 1)
    (fun m _ => t_branching m) hD (t_log hD.2)
  exact ⟨b, a, J, hI, hJ⟩

/-- The pair constructor and the atom of the leaf of I2, read by any valuation that holds for it. -/
theorem reads_pair {σ : Valuation} (hH : Branch.Holds ctx σ ⟨[(p, .ctor 0 2)], [(g, ge1 p0)]⟩) :
    σ p = .app 0 [σ p0, σ p1] ∧ ∃ n, N.L.decode (σ p0) = some n ∧ 1 ≤ n := by
  have hs := (sat_cons σ _ _).mp hH.sat
  refine ⟨pair_term hH.coherent (by simpa [Decision.holds] using hs.1), ?_⟩
  exact truth_ge1.mp ((AtomLog.true_cons.mp hH.atoms).1)

/-- **Z6, the witness.** The run's one candidate is witnessed by `[1]`; a valuation holds for its
branch, meets the certificate for that witness at the raw columns, reads `p` as a pair, and reads
its first field as a number of at least one. -/
theorem z6_witness : ∃ c ∈ (searchB ctx solver5 100 (t g) 20).candidates,
    c.label = .witnessed [1] ∧ ∃ σ, c.answer.branch.Holds ctx σ ∧
      ModelCert σ c.answer.branch.log.cols [1] ∧
      σ p = .app 0 [σ p0, σ p1] ∧ ∃ n, N.L.decode (σ p0) = some n ∧ 1 ≤ n := by
  have hv := i2
  simp only [view, View.mk.injEq] at hv
  obtain ⟨hcs, -⟩ := hv
  generalize (searchB ctx solver5 100 (t g) 20).candidates = cs at hcs ⊢
  match cs, hcs with
  | [c], hcs =>
    simp only [List.map_cons, List.map_nil, List.cons.injEq, Prod.mk.injEq, and_true] at hcs
    obtain ⟨hm, hl, hlab⟩ := hcs
    have hb : c.answer.branch = ⟨[(p, .ctor 0 2)], [(g, ge1 p0)]⟩ := by
      cases hc : c.answer.branch; rw [hc] at hm hl; simp only at hm hl; rw [hm, hl]
    refine ⟨c, List.mem_cons_self, hlab, ?_⟩
    rw [hb]
    have hV : Branch.Valid ctx ⟨[(p, .ctor 0 2)], [(g, ge1 p0)]⟩ :=
      valid_of (by decide) (by decide) (by decide) (by decide)
    have hlab' : leafLabel ctx solver5 100 ⟨[(p, .ctor 0 2)], [(g, ge1 p0)]⟩ = some (.witnessed [1]) := by
      decide +kernel
    obtain ⟨E, m, hE, hmod, hw⟩ := leaf_model hlab' rfl
    obtain ⟨hH, hcert, -⟩ := pinnedModel_spec hV hE hmod
    rw [← hw] at hcert
    exact ⟨_, hH, hcert, reads_pair hH⟩
  | [], hcs => exact nomatch hcs
  | _ :: _ :: _, hcs => simp at hcs

/-! ## Axioms (pinned) -/

/-- info: 'KicsLean.S9.z6_derivation' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms z6_derivation
/-- info: 'KicsLean.S9.z6_run' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms z6_run
/-- info: 'KicsLean.S9.z6_witness' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms z6_witness
/-- info: 'KicsLean.S9.z7_derivation' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms z7_derivation
/-- info: 'KicsLean.S9.z8_derivation' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms z8_derivation
/-- info: 'KicsLean.S9.i2' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms i2

end KicsLean.S9
