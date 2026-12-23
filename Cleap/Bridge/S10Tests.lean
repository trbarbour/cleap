import Cleap.Meta.Legal
import KicsLean.S9Matrix

/-!
# Cleap.Bridge.S10Tests: legality per reference, through the preparation of a post (step S10)

doc/TASK-S10.md. The rule (X1, `KicsLean.AtomLegal`), its proof by a fold (X2, Z2:
`KicsLean.AtomLegal.prepare`), the restated class (X3, Z3: `KicsLean.LegalProbe`) and the bridge
(Z4: `KicsLean.LegalS.refsLegal`) are in `KicsLean/Legal.lean` and `KicsLean/Derive.lean`. Here:

* **Z1** `z1`: the brief's table, pinned. The mixed atom `n.0 − p.0 ≤ 0`, with the number root
  `n` decided as a successor and the pair root `p` undecided, is refused by both whole-atom rules
  and admitted by the per-reference rule in either order of its references, as by the search.
* **I1–I4** `i1`–`i4`: one opening for both orders and for one reference twice; the aliased
  projections legal; a field of an undecided number root a dead field and a pair root a wrong type,
  each naming the reference (X4), dead fields reported first as by the search.
* **Z6** `z6_legal`, `tN_legal`, `tAl_legal`, `tAr_legal` and the derivations: step S9's hand-built
  terms are legal by the walk (`cleap_legal`), whose atom premise closes by evaluation (X5).
* **Z5 / I7** `z5`: the surface reads no projection of an unopened pair in an atom today (pinned in
  `i7_*` by the messages of `@[logic]`); the term is built through the lift by hand, its legality is
  walked by `cleap_legal` with the lemmas `@[logic]` emission uses, and it has a derivation at every
  coherent, well-typed valuation under which its meaning is a value (`z5_derivation`).
* **I6, X8** `i6`, `x8`: visits and openings counted apart; the children and the refusal of a post
  are functions of one prepared result.
-/

namespace Cleap.Bridge.S10Tests

open KicsLean KicsLean.DecisionMap KicsLean.Linear KicsLean.S6 KicsLean.S7 KicsLean.S8 KicsLean.S9

/-! ## The setup: S9's context (`x` a number root, `p` a pair of numbers) -/

/-- `n.0`: the field of the number root `n` (the brief's `n`, S9's `x`). -/
def n0 : ID := .arg 0 x

/-- **The mixed atom** `n.0 − p.0 ≤ 0`, and its references in the other order. -/
def mix : LinAtom := ⟨[(n0, 1), (p0, -1)], 0, .le⟩
def mixR : LinAtom := ⟨[(p0, -1), (n0, 1)], 0, .le⟩

/-- The map after a match on `n` took the successor; the scope it decides. -/
def Dn : DecisionMap := [(x, .ctor 1 1)]
def Γn : Scope := [(x, 1)]

/-! ## Z1: the table, pinned -/

/-- **Z1.** Both references are numbers; the rule "all in scope" (`refsOK`) refuses; the rule "all
through single-constructor parents" refuses (`n.0`'s parent has two constructors); per reference,
`n.0` is not on such a path and `p.0` is; the preparation admits the atom in either order and the
map grows by one entry; with `n` undecided it refuses (a dead field). The per-reference rule
(`atomCheck`, X1) admits the atom in either order at the scope the map decides, and refuses it,
naming `n.0`, in the empty scope. -/
theorem z1 :
    (typeCodeOf ctx n0, typeCodeOf ctx p0) = (some .nat, some .nat) ∧
    mix.refsOK ctx Dn = false ∧
    mix.refs.all (solePathB ctx) = false ∧
    (solePathB ctx n0, solePathB ctx p0) = (false, true) ∧
    preparePost ctx Dn mix = .ok ((p, .ctor 0 2) :: Dn) ∧
    preparePost ctx Dn mixR = .ok ((p, .ctor 0 2) :: Dn) ∧
    (preparePost ctx Dn mix).openings Dn = 1 ∧
    preparePost ctx [] mix = .refused .deadField ∧
    atomCheck ctx Γn mix = none ∧ atomCheck ctx Γn mixR = none ∧
    atomCheck ctx [] mix = some (.deadField, n0) := by
  decide

/-- The scope `Γn` is decided by `Dn`. -/
theorem Γn_in : ScopeIn Dn Γn := fun i a hm => by
  simp only [Γn, List.mem_singleton, Prod.mk.injEq] at hm
  obtain ⟨rfl, rfl⟩ := hm
  exact ⟨1, rfl⟩

/-- **Z1, the theorem behind the table**: legality per reference (X1) gives the preparation at every
valid branch whose map decides the scope (Z2), here at `Dn`. -/
theorem z1_prepare : ∃ D', preparePost ctx Dn mix = .ok D' ∧ mix.refsOK ctx D' = true :=
  AtomLegal.prepare (b := ⟨Dn, []⟩) (valid_of (by decide) (by decide) (by decide) (by decide)) Γn_in
    (AtomLegal.of_check (by decide))

/-! ## I1–I4 -/

/-- One reference twice in one atom. -/
def twice : LinAtom := ⟨[(p0, 1), (p0, 1)], 0, .le⟩

/-- **I1.** Both orders of the mixed atom, and one reference twice: legal, one opening each. -/
theorem i1 :
    atomCheck ctx Γn mix = none ∧ atomCheck ctx Γn mixR = none ∧ atomCheck ctx [] twice = none ∧
    (preparePost ctx Dn mix).openings Dn = 1 ∧ (preparePost ctx Dn mixR).openings Dn = 1 ∧
    (preparePost ctx [] twice).openings [] = 1 := by
  decide

/-- **I2.** A projection through an alias of two pair roots, in both orientations: the atom is
legal in the empty scope (the bind-guard rule keeps the scope; `p.0` is on a path of
single-constructor parents), and so are both terms. -/
theorem i2 : atomCheck ctx [] (ge1 p0) = none := by decide

/-- **I3.** A field of the undecided number root `x`: a dead field, naming the reference. -/
theorem i3 : atomCheck ctx [] (ge1 (.arg 0 x)) = some (.deadField, .arg 0 x) := by decide

/-- **I4.** The pair root `p` as an operand: a wrong type, naming the reference. -/
theorem i4 : atomCheck ctx [] (ge1 p) = some (.wrongType, p) := by decide

/-- **I4, the order of the reasons** (Fable's ruling): an ill-typed first reference and a dead
second one give a dead field, as the search's reason (`refusalOf`, through `preparePost`). -/
def deadAfterWrong : LinAtom := ⟨[(p, 1), (.arg 0 x, 1)], 0, .le⟩

theorem i4_order : atomCheck ctx [] deadAfterWrong = some (.deadField, .arg 0 x) ∧
    preparePost ctx [] deadAfterWrong = .refused .deadField := by
  decide

/-! ## I3, I4 through the walk: its diagnostics name the reason and the reference (X4) -/

-- **I3 through the walk.** S9's `tX` posts on `x.0` with `x` undecided: `cleap_legal` fails and
-- names the refused atom, the reason (a dead field) and the reference.
/--
error: cleap_legal: no congruence lemma closes the goal
  LegalS ctx [] (N.L.guard g (Constraint.atom (ge1 (ID.arg 0 x))) N.L.zero)
legality: atom ge1 (ID.arg 0 x) refused: some (RefusalReason.deadField, ID.arg 0 (ID.prog [0]))
-/
#guard_msgs in
example : LegalS ctx [] tX := by
  unfold tX
  cleap_legal [N.L.Legal.guard, N.L.Legal.zero, N.L.Legal.bind, AtomLegal.of_check]

-- **I4 through the walk.** S9's `tP` has the pair root `p` as an operand: a wrong type, naming
-- `p`.
/--
error: cleap_legal: no congruence lemma closes the goal
  LegalS ctx [] (N.L.guard g (Constraint.atom (ge1 p)) N.L.zero)
legality: atom ge1 p refused: some (RefusalReason.wrongType, ID.prog [7])
-/
#guard_msgs in
example : LegalS ctx [] tP := by
  unfold tP
  cleap_legal [N.L.Legal.guard, N.L.Legal.zero, N.L.Legal.bind, AtomLegal.of_check]

/-! ## Z6: step S9's hand-built terms, legal by the walk -/

/-- **Z6.** `p.0 ≥ 1`: legal by the walk, its atom premise closed by evaluation. -/
theorem z6_legal : LegalS ctx [] (t g) := by
  unfold t
  cleap_legal [N.L.Legal.guard, N.L.Legal.zero, N.L.Legal.bind, AtomLegal.of_check]

/-- **Z6.** The nested projection `q.1.0`. -/
theorem tN_legal : LegalS ctx [] tN := by
  unfold tN
  cleap_legal [N.L.Legal.guard, N.L.Legal.zero, N.L.Legal.bind, AtomLegal.of_check]

/-- **Z6.** `p ~ r`, then `p.0 ≥ 1`; and `r ~ p`, then `p.0 ≥ 1`. -/
theorem tAl_legal : LegalS ctx [] tAl := by
  unfold tAl t
  cleap_legal [N.L.Legal.guard, N.L.Legal.zero, N.L.Legal.bind, AtomLegal.of_check]

theorem tAr_legal : LegalS ctx [] tAr := by
  unfold tAr t
  cleap_legal [N.L.Legal.guard, N.L.Legal.zero, N.L.Legal.bind, AtomLegal.of_check]

/-- **Z6, the derivations through the bridge** (`LegalS.refsLegal`): no hand proof of legality at a
branch, unlike S9's `derivation_of_guards`. -/
theorem z6_derivation {σ : Valuation} (hc : Coherent σ) (hw : WellTypedValuation ctx σ)
    (h1 : (ge1 p0).truth σ = true) : ∃ d b a, JDerivation ctx (t g) σ d b a ∧ Instance σ a 0 :=
  derivation_of_semA_legal (t_good g) (t_typed g) (N.L.keyCons_of_guards (by decide))
    (LegalS.refsLegal z6_legal) hc hw (by simp [BranchTerm.semA, N.L.semA, t, h1])

theorem z6_nested {σ : Valuation} (hc : Coherent σ) (hw : WellTypedValuation ctx σ)
    (h1 : (ge1 q10).truth σ = true) : ∃ d b a, JDerivation ctx tN σ d b a ∧ Instance σ a 0 :=
  derivation_of_semA_legal tN_good tN_typed (N.L.keyCons_of_guards (by decide))
    (LegalS.refsLegal tN_legal) hc hw (by simp [BranchTerm.semA, N.L.semA, tN, h1])

theorem z6_alias {σ : Valuation} (hc : Coherent σ) (hw : WellTypedValuation ctx σ)
    (hb : (Constraint.bind [(p, .alias r)]).holds σ = true) (h1 : (ge1 p0).truth σ = true) :
    ∃ d b a, JDerivation ctx tAl σ d b a ∧ Instance σ a 0 :=
  derivation_of_semA_legal tAl_good tAl_typed (N.L.keyCons_of_guards (by decide))
    (LegalS.refsLegal tAl_legal) hc hw
    (by simp only [BranchTerm.semA, N.L.semA, tAl, t, hb, h1, ite_true])

theorem z6_alias' {σ : Valuation} (hc : Coherent σ) (hw : WellTypedValuation ctx σ)
    (hb : (Constraint.bind [(r, .alias p)]).holds σ = true) (h1 : (ge1 p0).truth σ = true) :
    ∃ d b a, JDerivation ctx tAr σ d b a ∧ Instance σ a 0 :=
  derivation_of_semA_legal tAr_good tAr_typed (N.L.keyCons_of_guards (by decide))
    (LegalS.refsLegal tAr_legal) hc hw
    (by simp only [BranchTerm.semA, N.L.semA, tAr, t, hb, h1, ite_true])

/-! ## Z5 (I7): the mixed atom below a match on `n`, built through the lift by hand -/

/-- **The term of Z5**, in the shape the lift gives a match on `n` followed by
`atom!(n − p.0 ≤ 0) &> n` (`N.L.narrow`, `linAtom`, `ensure.L`): in the successor branch the atom
is `n.0 + 1 − p.0 ≤ 0`, whose references are the field `n.0` (in the scope the match decides) and
the projection `p.0` (on a path of single-constructor parents). -/
def z5 : N.L :=
  N.L.narrow x fun m => ensure.L 1 (linAtom Supply.root .le [(1, m), (-1, .hole p0)] 0) m

/-- **Z5, legality by the walk** that `@[logic]` emission calls (`cleap_legal`), with its lemmas
(`Cleap.Meta.legalLemmaIdents`: `linAtom_lg`, the operand rules, `ensure.L_lg`) and narrowing
of a number. The projection operand closes by `OpsLegal.proj`, by evaluation. -/
theorem z5_legal : LegalS ctx [] z5 := by
  unfold z5
  cleap_legal [N.L.narrow_lg, ensure.L_lg, linAtom_lg, OpsLegal.nil, OpsLegal.cons, OpsLegal.proj,
    LegalS.fail, LegalS.cut]

/-- The two atoms of `z5`, one per branch of the match. -/
def a0 : LinAtom := ⟨[(p0, -1)], 0, .le⟩
def a1 : LinAtom := ⟨[(n0, 1), (p0, -1)], 1, .le⟩

theorem z5_eq : z5 = .choice x [0, 1] fun
    | 0 => ensure.L 1 (.guard Supply.root.id (.atom a0) .true) .zero
    | 1 => ensure.L 1 (.guard Supply.root.id (.atom a1) .true) (.succ (.hole n0))
    | _ => .fail := by
  unfold z5 N.L.narrow
  congr 1

theorem z5_good : Simulates.Good (β := Nat) [] z5 := by
  rw [z5_eq]
  refine .choice trivial fun q a h => ?_
  match q, h with
  | 0, h => cases h; exact ensure.L_goodN 1 (.guard ⟨trivial, fun _ h => nomatch h⟩ .true) .zero
  | 1, h =>
    cases h
    exact ensure.L_goodN 1 (.guard ⟨trivial, fun _ h => nomatch h⟩ .true)
      (.succ (.hole ⟨trivial, 1, List.mem_cons_self, Nat.zero_lt_one⟩))

theorem z5_typed : TermTyping.Typed (β := Nat) ctx z5 :=
  N.L.narrow_typed (by decide) fun _ ht =>
    ensure.L_typed 1 (linAtom_typed _ _ (fun e he => by
      simp only [List.mem_cons, List.mem_nil_iff, or_false] at he
      rcases he with rfl | rfl
      · exact ht
      · exact .hole (by decide)) _) ht

/-- Each branch posts one atom: along a valuation's path the key has one payload. -/
theorem z5_keyCons (σ : Valuation) : KeyCons (β := Nat) σ z5 := by
  intro g a a' ha ha'
  have hm := fun {e} (h : e ∈ DemandBound.posts (β := Nat) σ z5) => N.L.posts_sub_guards σ z5 h
  have hk : KeysOK (N.L.guards z5) = false := by rw [z5_eq]; decide
  -- the guards of both branches share the key: reason along the chosen branch
  rw [z5_eq] at ha ha'
  simp only [DemandBound.posts, N.L.posts] at ha ha'
  cases hc : choose σ x [0, 1] with
  | none => rw [hc] at ha; exact nomatch ha
  | some k =>
    rw [hc] at ha ha'
    have hs := (choose_some hc).2
    match k, hs with
    | 0, _ =>
      have h0 : KeysOK (N.L.guards (ensure.L 1 (.guard Supply.root.id (.atom a0) .true) .zero)) =
        true := by decide
      exact KeysOK.eq h0 (N.L.posts_sub_guards σ _ ha) (N.L.posts_sub_guards σ _ ha')
    | 1, _ =>
      have h1 : KeysOK (N.L.guards (ensure.L 1 (.guard Supply.root.id (.atom a1) .true)
        (.succ (.hole n0)))) = true := by decide
      exact KeysOK.eq h1 (N.L.posts_sub_guards σ _ ha) (N.L.posts_sub_guards σ _ ha')

/-- **Z5, the derivation.** At every coherent, well-typed valuation under which the term's meaning
is a value, a joint derivation whose value has it as an instance: legality from the walk, through
the bridge, with no hand proof at a branch. -/
theorem z5_derivation {σ : Valuation} (hc : Coherent σ) (hw : WellTypedValuation ctx σ) {v : Nat}
    (hv : BranchTerm.semA σ z5 = .value v) : ∃ d b a, JDerivation ctx z5 σ d b a ∧ Instance σ a v :=
  derivation_of_semA_legal z5_good z5_typed (z5_keyCons σ) (LegalS.refsLegal z5_legal) hc hw hv

/-! ## I6 and X8: measurements -/

/-- Two atoms on `p.0` in succession. -/
def p0Twice : N.L := .guard g (.atom (ge1 p0)) (.guard g' (.atom (ge1 p0)) .zero)

/-- **I6.** Visits per reference (`prepareCost`) and openings (the growth of the map), apart:
`p.0 + p.1` visits four IDs and opens `p` once; two atoms on `p.0` in succession visit two each and
open `p` once in all (the second finds it decided). The mixed atom visits four and opens once. -/
theorem i6 :
    (prepareCost sum2, (preparePost ctx [] sum2).openings []) = (4, 1) ∧
    (prepareCost (ge1 p0), (preparePost ctx [] (ge1 p0)).openings []) = (2, 1) ∧
    (prepareCost (ge1 p0), (preparePost ctx [(p, .ctor 0 2)] (ge1 p0)).openings [(p, .ctor 0 2)])
      = (2, 0) ∧
    (prepareCost mix, (preparePost ctx Dn mix).openings Dn) = (4, 1) := by
  decide

/-- **I6, through the running search.** The two atoms on `p.0`: the first post opens `p`, the
second leaves the map as it is; nodes are counted as before (three: two posts and the value). -/
theorem i6_search : view p0Twice =
    ⟨[([(p, .ctor 0 2)], [(g', ge1 p0), (g, ge1 p0)], .witnessed [1])], [], 3, true⟩ := by
  decide +kernel

/-- **X8, one evaluation, by the code's shape.** At a post, the children and the recorded reason
are functions of the one value `preparePost S b.map a`: equal prepared results give equal
children and equal reasons. (Until step S11 the search computed that value twice, once in
`bchildren` and once in `refusalOf`: REPORT-S10, F4. Since step S11, `bvisit` computes it once and
equals the old pair, `bvisit_eq`; `Cleap/Bridge/S11Tests.lean`. Nothing here is a claim about cost or
about what the compiler shares.) -/
theorem x8 {α : Type} (S : TypingCtx) (b : Branch) (g : ID) (a : LinAtom) (P : Prep)
    (hP : preparePost S b.map a = P) :
    bchildren (α := α) S b (.post g a) =
      (match P with | .ok D' => [⟨D', (g, a) :: b.log⟩] | .refused _ => []) ∧
    refusalOf (α := α) S b (.post g a) = P.reason? := by
  cases P <;> simp [bchildren, refusalOf, hP]

/-! ## Axioms (pinned) -/

/-- info: 'Cleap.Bridge.S10Tests.z5_derivation' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms z5_derivation
/-- info: 'Cleap.Bridge.S10Tests.z6_derivation' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms z6_derivation
/-- info: 'Cleap.Bridge.S10Tests.z1_prepare' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms z1_prepare

end Cleap.Bridge.S10Tests
