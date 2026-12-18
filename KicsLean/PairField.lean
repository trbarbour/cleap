import KicsLean.IndexedRounds
import KicsLean.Canonize

/-!
# KicsLean.PairField: a number field of a pair under a constraint (step S8)

doc/TASK-S8.md, the general part (S8.2, S8.4); the cases are in `KicsLean.S8Matrix`. This module
defines things **beside** the search: no definition of the search, the store, admission, validity or
a class is changed.

* **X1, X2 (Z3).** `pinnedModel S D E m` is the valuation that the scalar search already builds at a
  witnessed leaf: the map pinned to the numbers of a model `m` of the exact store (`pinsOf`), then
  completed **by type** (`smodel`). For a valid branch whose canonized store `E` the model `m`
  satisfies (with the canonized log's column atoms), it holds for the branch, meets `ModelCert` at
  the raw columns for the expanded model, reads every store column as `m` does
  (`pinnedModel_spec`), and gives **every** typed value, of any type with `TermTyping` (a pair
  included), an instance (`joint_valuation`). The scalar pinning lemmas (`pinned_decode`,
  `pinned_env`) carry over unchanged: they need only that the valuation satisfies the pinned map,
  which the typed completion does. `joint_of_leaf` is the same at the search's checked model.
* **X5 (Z6, Z8).** `LiveT S D`: a root, or a field of a live parent that is either decided with that
  field (the step of `Reach`) or **undecided** and of a single-constructor type code with that field
  (`TypeCode.sole`). `undecided` reads through representatives (`D.decision p` is the lookup of
  `D.canon p`), so a parent aliased to a decided ID takes the decision step. Admission by type is
  `LinAtom.refsOKT`. The laws: every reachable ID is live (`reach_liveT`), and on an opened path the
  two agree (`liveT_reach_of_opened`, `refsOKT_of_refsOK`, `refsOK_of_refsOKT`); a live field
  reads a number under every valuation that holds (`liveT_decodes`: from typing alone, for any
  number-typed ID) and **reads through representatives** (`liveT_canon_value`: the alias law, which
  a dead field breaks, `canon_value_dead`). A dead parent has no live field (`LiveT.parent`).
* **The store through X5.** Opening a single-constructor ID with its one constructor loses no
  valuation that holds: a well-typed coherent valuation satisfies the opening
  (`holds_open_iff`). On a valid branch, opening one reachable, undecided single-constructor ID
  keeps the branch valid and makes its fields reachable (`open_one`): the projection is then S7's
  case. The search would open each unopened single-constructor ancestor of a projection, top-down,
  then build the S7 store on the opened branch; the chain is `open_one` repeated (P6).
-/

namespace KicsLean

open DecisionMap Linear

/-! ## X2: the pinned model, completed by type -/

/-- The map pinned to the numbers of `m` (the pins of the exact store `E`), or the map itself if
the pins do not add (they always do on a well-scoped map whose store is built, `exact_pins_add`). -/
def pinnedMap (D : DecisionMap) (E : ExactStore) (m : List Int) : DecisionMap :=
  (D.addBinds (pinsOf D E.cols (envOf m))).getD D

/-- **X2. The pinned model, completed by type**: the well-typed model of the pinned map. -/
def pinnedModel (S : TypingCtx) (D : DecisionMap) (E : ExactStore) (m : List Int) : Valuation :=
  smodel S (pinnedMap D E m)

section Pinned

variable {S : TypingCtx}

/-- **Z3, the lemma of X2.** For a valid branch, its canonized store `E` and a model `m` of the
store with the canonized log's column atoms: the pinned model completed by type holds for the branch
(coherent, well-typed, satisfies the map and the raw log), meets `ModelCert` at the raw columns for
the expanded model, and reads every store column (each pinned column, a field of a pair included)
as `m` does. -/
theorem pinnedModel_spec {b : Branch} (hV : b.Valid S) {E : ExactStore}
    (hE : exactStore S b.map b.clog.cols = some E) {m : List Int}
    (hm : Linear.Models (envOf m) (E.atoms ++ b.clog.toAtoms)) :
    b.Holds S (pinnedModel S b.map E m) ∧
    ModelCert (pinnedModel S b.map E m) b.log.cols (b.log.expand b.map m) ∧
    ∀ u ∈ E.cols, N.L.decode (pinnedModel S b.map E m u) = some (envOf m (idxIn E.cols u)).toNat := by
  obtain ⟨hmE, hmA⟩ := models_append.mp hm
  obtain ⟨hbs, D', hadd, hws'⟩ := exact_pins_add hV.ws hE (envOf m)
  have hP : pinnedMap b.map E m = D' := by simp only [pinnedMap, hadd, Option.getD_some]
  have hC' := addBinds_compatible hV.compat (pins_ok hE (envOf m)) hadd
  obtain ⟨hc', hs', hso⟩ := smodel_spec (Γ := S) hws' hC'
  obtain ⟨hsD, hsP⟩ := (DecisionMap.addBinds_sat_iff hV.ws hbs hadd hc').mp hs'
  obtain ⟨hN, henv⟩ := pinned_env hV.ws hE hmE hc' hsD hsP
  have hA : b.log.AllTrue (smodel S D') :=
    (hV.allTrue_clog hc' hsD).mp
      (AtomLog.true_iff.mpr ⟨hN, (models_congr b.clog.atomsWithin henv).mpr hmA⟩)
  unfold pinnedModel
  rw [hP]
  refine ⟨⟨hc', hso, hsD, hA⟩,
    AtomLog.expand_cert hV.ws (fun e he x hx => (hV.refs e he x hx).1) hc' hsD hN henv, ?_⟩
  -- every column of the store, not only the listed ones: the pins and the store's equations
  intro u hu
  obtain ⟨hok, hc, ha⟩ := exactStore_spec hE
  obtain ⟨_, hent, _⟩ := exactOK_parts hV.ws hok
  rw [ha] at hmE
  rw [hc] at hsP hu ⊢
  have hm' : ∀ w ∈ interned b.map b.clog.cols,
      Linear.Models (envOf m) (entryAtoms b.map (interned b.map b.clog.cols) w) :=
    fun w hw => models_flatMap.mp hmE w (mem_nubID.mpr hw)
  obtain ⟨r, hr⟩ := hV.ws.acyclic
  exact pinned_decode hc' hsD hsP hm' hent hr (r u + 1) u hu (Nat.lt_succ_self _)

variable {α β : Type} [NonDet α] [Normalize α] [Semantics α β] [TermTyping α β]

/-- **X1 (Z3, the joint instance).** The same valuation gives every typed value an instance: a pair
value's instance is read from the same valuation that makes the log true and meets the
certificate. -/
theorem pinnedModel_instance {b : Branch} (hV : b.Valid S) {E : ExactStore}
    (hE : exactStore S b.map b.clog.cols = some E) {m : List Int}
    (hm : Linear.Models (envOf m) (E.atoms ++ b.clog.toAtoms)) {a : α} (ha : TermTyping.ValTyped S a) :
    ∃ v, Instance (pinnedModel S b.map E m) a v :=
  TermTyping.sem_value (pinnedModel_spec hV hE hm).1.wellTyped ha

/-- **X1, as one existential**, for a valid branch and a checked model of its store: one coherent,
well-typed valuation that satisfies the map, makes the raw log true, meets `ModelCert` at the raw
columns for the expanded model, and gives the value an instance. -/
theorem joint_valuation {b : Branch} (hV : b.Valid S) {E : ExactStore}
    (hE : exactStore S b.map b.clog.cols = some E) {m : List Int}
    (hm : Linear.Models (envOf m) (E.atoms ++ b.clog.toAtoms)) {a : α} (ha : TermTyping.ValTyped S a) :
    ∃ (σ : Valuation) (v : β), b.Holds S σ ∧ ModelCert σ b.log.cols (b.log.expand b.map m) ∧
      Instance σ a v :=
  let ⟨v, hv⟩ := pinnedModel_instance hV hE hm ha
  ⟨_, v, (pinnedModel_spec hV hE hm).1, (pinnedModel_spec hV hE hm).2.1, hv⟩

/-- The checked model of a witnessed leaf with a non-empty log: the leaf's store, and a model of it
with the canonized log's atoms, whose expansion is the witness. -/
theorem leaf_model {solver : List Atom → Verdict} {credit : Nat} {b : Branch} {w : List Int}
    (hlab : leafLabel S solver credit b = some (.witnessed w)) (hne : b.log.isEmpty = false) :
    ∃ E m, exactStore S b.map b.clog.cols = some E ∧ Linear.Models (envOf m) (E.atoms ++ b.clog.toAtoms) ∧
      w = b.log.expand b.map m := by
  unfold leafLabel at hlab
  rw [if_neg (by rw [hne]; exact Bool.false_ne_true)] at hlab
  split at hlab
  · cases hlab
  · rename_i E hE
    dsimp only at hlab
    split at hlab
    · cases hlab
    · split at hlab
      · rename_i m' hm
        cases hlab
        obtain ⟨Δ, hΔ⟩ := findSome_modelOf _ hm
        exact ⟨E, m', hE, solve_model_sound solver credit _ _ Δ hΔ, rfl⟩
      · cases hlab

/-- **X1 at the search's checked model.** A witnessed leaf with a non-empty log: one valuation
holds for the branch, meets `ModelCert` for the returned witness, and gives any typed value (of
any type with `TermTyping`, a pair included) an instance. -/
theorem joint_of_leaf {solver : List Atom → Verdict} {credit : Nat} {b : Branch} (hV : b.Valid S)
    {w : List Int} (hlab : leafLabel S solver credit b = some (.witnessed w))
    (hne : b.log.isEmpty = false) {a : α} (ha : TermTyping.ValTyped S a) :
    ∃ (σ : Valuation) (v : β), b.Holds S σ ∧ ModelCert σ b.log.cols w ∧ Instance σ a v := by
  obtain ⟨E, m, hE, hm, rfl⟩ := leaf_model hlab hne
  exact joint_valuation hV hE hm ha

end Pinned

/-! ## X5: admission of a projection by type -/

/-- The arity of the one constructor of a single-constructor type code: a pair has one, with two
fields; numbers and booleans have two constructors. -/
def TypeCode.sole : TypeCode → Option Nat
  | .prod _ _ => some 2
  | _ => none

/-- A term of a single-constructor type code has that constructor's arity. -/
theorem TypeCode.arity_of_sole {s : TypeCode} {a : Nat} (hs : s.sole = some a) {g : GTerm}
    (hg : matchesTypeCode s g = true) : g.ctorIs 0 a = true := by
  cases s with
  | nat => cases hs
  | bool => cases hs
  | prod c d =>
    cases hs
    match g, hg with
    | .app 0 [_, _], _ => rfl

/-- **X5. Live by type.** A root; or a field of a live parent that is decided with a constructor
having that field (`Reach`'s step); or a field of a live parent that is **undecided** (read through
its representative) and of a single-constructor type code with that field. A constructor below an
ID does not make the ID live: liveness is inherited from the parent (`LiveT.parent`). -/
inductive LiveT (S : TypingCtx) (D : DecisionMap) : ID → Prop
  | root (q : Path) : LiveT S D (.prog q)
  | dec {t : Nat} {p : ID} {k a : Nat} : LiveT S D p → D.decision p = some (.ctor k a) → t < a →
      LiveT S D (.arg t p)
  | sole {t : Nat} {p : ID} {s : TypeCode} {a : Nat} : LiveT S D p → D.decision p = none →
      typeCodeOf S p = some s → s.sole = some a → t < a → LiveT S D (.arg t p)

/-- `LiveT`, as a function. -/
def liveTB (S : TypingCtx) (D : DecisionMap) : ID → Bool
  | .prog _ => true
  | .arg t p => liveTB S D p &&
      match D.decision p with
      | some (.ctor _ a) => decide (t < a)
      | some (.alias _) => false
      | none => match (typeCodeOf S p).bind TypeCode.sole with
        | some a => decide (t < a)
        | none => false

theorem liveTB_iff (S : TypingCtx) (D : DecisionMap) : ∀ i, liveTB S D i = true ↔ LiveT S D i
  | .prog q => ⟨fun _ => .root q, fun _ => rfl⟩
  | .arg t p => by
    constructor
    · intro h
      simp only [liveTB, Bool.and_eq_true] at h
      have hp := (liveTB_iff S D p).mp h.1
      have h2 := h.2
      split at h2
      · rename_i k a hd; exact .dec hp hd (of_decide_eq_true h2)
      · cases h2
      · rename_i hd
        split at h2
        · rename_i a hs
          cases ht : typeCodeOf S p with
          | none => rw [ht] at hs; cases hs
          | some s =>
            rw [ht] at hs
            exact .sole hp hd ht hs (of_decide_eq_true h2)
        · cases h2
    · intro h
      cases h with
      | dec hp hd ht =>
        simp only [liveTB, Bool.and_eq_true, (liveTB_iff S D _).mpr hp, hd, decide_eq_true ht,
          and_self]
      | sole hp hd hs ha ht =>
        simp only [liveTB, Bool.and_eq_true, (liveTB_iff S D _).mpr hp, hd, hs, Option.bind_some,
          ha, decide_eq_true ht, and_self]

/-- **X5 admission**: every referenced ID is live by type and has the type code of numbers. -/
def LinAtom.refsOKT (S : TypingCtx) (D : DecisionMap) (a : LinAtom) : Bool :=
  a.refs.all fun x => liveTB S D x && typeCodeOf S x == some .nat

theorem LinAtom.refsOKT_spec {S : TypingCtx} {D : DecisionMap} {a : LinAtom}
    (h : a.refsOKT S D = true) : ∀ x ∈ a.refs, LiveT S D x ∧ typeCodeOf S x = some .nat := by
  intro x hx
  have := List.all_eq_true.mp h x hx
  simp only [Bool.and_eq_true, beq_iff_eq] at this
  exact ⟨(liveTB_iff S D x).mp this.1, this.2⟩

section Live

variable {S : TypingCtx} {D : DecisionMap}

/-- **Z8 (X8), signature-independent.** A dead parent has no live field. -/
theorem LiveT.parent {t : Nat} {p : ID} (h : LiveT S D (.arg t p)) : LiveT S D p := by
  cases h with
  | dec hp _ _ => exact hp
  | sole hp _ _ _ _ => exact hp

/-- **X8 in this signature.** A pair-typed field has a pair-typed parent: in the closed signature
(numbers, booleans, pairs) no type with two constructors has a pair below it, so a pair lies below
no alternative and X8's hypothesis cannot be met by a typed ID. It gains content with sums (Q21). -/
theorem typeCodeOf_prod_parent {t : Nat} {i : ID} {c d : TypeCode}
    (h : typeCodeOf S (.arg t i) = some (.prod c d)) : ∃ c' d', typeCodeOf S i = some (.prod c' d') := by
  rw [typeCodeOf_arg] at h
  cases hi : typeCodeOf S i with
  | none => rw [hi] at h; cases h
  | some s =>
    rw [hi] at h
    cases s with
    | nat => match t, h with | 0, h => cases h
    | bool => cases h
    | prod c' d' => exact ⟨c', d', rfl⟩

/-- **Z6, agreement (one way).** Every reachable ID is live by type. -/
theorem reach_liveT : ∀ {i : ID}, D.Reach [] i → LiveT S D i
  | .prog q, _ => .root q
  | .arg t p, ⟨hp, h⟩ => by
    rcases h with ⟨k, a, hd, ht⟩ | ⟨a, hm, _⟩
    · exact .dec (reach_liveT hp) hd ht
    · cases hm

/-- Every parent on the path is opened: its representative carries a constructor decision. -/
def Opened (D : DecisionMap) : ID → Prop
  | .prog _ => True
  | .arg _ p => Opened D p ∧ ∃ k a, D.decision p = some (.ctor k a)

/-- **Z6, agreement (the other way).** On an opened path, a live ID is reachable. -/
theorem liveT_reach_of_opened : ∀ {i : ID}, LiveT S D i → Opened D i → D.Reach [] i
  | .prog _, _, _ => trivial
  | .arg t p, h, ⟨ho, k', a', hd'⟩ => by
    cases h with
    | dec hp hd ht => exact ⟨liveT_reach_of_opened hp ho, .inl ⟨_, _, hd, ht⟩⟩
    | sole _ hd _ _ _ => rw [hd] at hd'; cases hd'

/-- **Z6, agreement of the checks.** Every atom admitted today is admitted by type. -/
theorem LinAtom.refsOKT_of_refsOK {a : LinAtom} (h : a.refsOK S D = true) : a.refsOKT S D = true := by
  refine List.all_eq_true.mpr fun x hx => ?_
  obtain ⟨hr, hty⟩ := LinAtom.refsOK_spec h x hx
  simp only [Bool.and_eq_true, beq_iff_eq]
  exact ⟨(liveTB_iff S D x).mpr (reach_liveT hr), hty⟩

/-- **Z6, agreement of the checks.** Where every reference's parents are opened, admission by
type is today's admission. -/
theorem LinAtom.refsOK_of_refsOKT {a : LinAtom} (h : a.refsOKT S D = true)
    (ho : ∀ x ∈ a.refs, Opened D x) : a.refsOK S D = true := by
  refine List.all_eq_true.mpr fun x hx => ?_
  obtain ⟨hl, hty⟩ := LinAtom.refsOKT_spec h x hx
  simp only [Bool.and_eq_true, beq_iff_eq]
  exact ⟨reachB_complete D x (liveT_reach_of_opened hl (ho x hx)), hty⟩

/-- **Z6, the reading law as the brief words it.** A live number-typed reference decodes as a
number under every valuation that holds: by typing alone (`WellTypedValuation`), for any
number-typed ID, live or not. -/
theorem liveT_decodes {σ : Valuation} (hw : WellTypedValuation S σ) {x : ID}
    (hty : typeCodeOf S x = some .nat) : ∃ n, N.L.decode (σ x) = some n :=
  N.L.decode_of_matchesTypeCode (hw x .nat hty)

/-- A coherent valuation reads a field of an ID with enough arity as the argument. -/
theorem field_of_arity {σ : Valuation} (hc : Coherent σ) {i : ID} {t : Nat} (ht : t < (σ i).arity) :
    σ (.arg t i) = (σ i).args[t] := (hc i t ht).symm

/-- **Z6, the alias law, which carries the weight.** Under a coherent, well-typed valuation that
satisfies a well-scoped map, a live ID reads as its representative. A dead field does not
(`canon_value_dead`). -/
theorem liveT_canon_value (hD : D.WellScoped) {σ : Valuation} (hc : Coherent σ)
    (hw : WellTypedValuation S σ) (hs : σ ⊨ D) :
    ∀ {i : ID}, LiveT S D i → σ (D.canon i) = σ i ∧ (∀ s a, typeCodeOf S i = some s →
      s.sole = some a → (σ i).arity = a)
  | _, .root q => by
    refine ⟨(canon_value hD hc hs (i := .prog q) trivial).2, fun s a hs' ha => ?_⟩
    obtain ⟨as, he, hl⟩ := GTerm.ctorIs_iff.mp (TypeCode.arity_of_sole ha (hw _ _ hs'))
    rw [he]; simpa [GTerm.arity] using hl
  | .arg t p, h => by
    have harity : ∀ s a, typeCodeOf S (.arg t p) = some s → s.sole = some a →
        (σ (.arg t p)).arity = a := by
      intro s a hs' ha
      obtain ⟨as, he, hl⟩ := GTerm.ctorIs_iff.mp (TypeCode.arity_of_sole ha (hw _ _ hs'))
      rw [he]; simpa [GTerm.arity] using hl
    refine ⟨?_, harity⟩
    cases h with
    | dec hp hd ht =>
      rename_i k a
      obtain ⟨ih, _⟩ := liveT_canon_value hD hc hw hs hp
      have hl : D.lookup (D.canon p) = some (.ctor k a) := hd
      rw [canon_arg_decided hD hl ht]
      have hsc : D.ScopedIn (.arg t (D.canon p)) :=
        ⟨hD.keys _ (lookup_mem hl), _, _, lookup_mem hl, ht⟩
      rw [(canon_value hD hc hs (ScopedIn.reach hD hsc)).2]
      -- the representative's term has the decided arity, and so has the parent's
      have hcd : (σ (D.canon p)).ctorIs k a = true := by
        have := hs _ (lookup_mem hl)
        simpa [Decision.holds] using this
      obtain ⟨as, he, hlen⟩ := GTerm.ctorIs_iff.mp hcd
      have h1 : t < (σ (D.canon p)).arity := by rw [he]; simp [GTerm.arity, hlen, ht]
      have h2 : t < (σ p).arity := by rw [← ih]; exact h1
      rw [field_of_arity hc h1, field_of_arity hc h2]
      simp only [ih]
    | sole hp hd hty ha ht =>
      obtain ⟨ih, ihA⟩ := liveT_canon_value hD hc hw hs hp
      have hl : D.lookup (D.canon p) = none := hd
      rw [(canon_arg_undecided hD hl t).1]
      have h2 : t < (σ p).arity := by rw [ihA _ _ hty ha]; exact ht
      have h1 : t < (σ (D.canon p)).arity := by rw [ih]; exact h2
      rw [field_of_arity hc h1, field_of_arity hc h2]
      simp only [ih]

/-- **The store through X5: opening loses no valuation.** A well-typed coherent valuation that holds
for a branch holds for the branch with a single-constructor ID opened with its one constructor,
and conversely. -/
theorem holds_open_iff {σ : Valuation} {b : Branch} {p : ID} {s : TypeCode} {a : Nat}
    (hty : typeCodeOf S p = some s) (ha : s.sole = some a) :
    b.Holds S σ ↔ (Branch.mk ((p, .ctor 0 a) :: b.map) b.log).Holds S σ := by
  constructor
  · intro h
    refine ⟨h.coherent, h.wellTyped, (sat_cons σ _ _).mpr ⟨?_, h.sat⟩, h.atoms⟩
    exact TypeCode.arity_of_sole ha (h.wellTyped _ _ hty)
  · intro h
    exact ⟨h.coherent, h.wellTyped, ((sat_cons σ _ _).mp h.sat).2, h.atoms⟩

/-- The one constructor of a single-constructor type code fits an ID of that type code. -/
theorem ctorOK_sole {p : ID} {s : TypeCode} {a : Nat} (hty : typeCodeOf S p = some s)
    (ha : s.sole = some a) : CtorOK S p 0 a := by
  unfold CtorOK
  rw [hty]
  cases s with
  | nat => cases ha
  | bool => cases ha
  | prod c d => cases ha; exact ⟨[c, d], rfl, rfl⟩

/-- **Opening one ID (the store through X5, one step).** On a valid branch, opening a reachable,
undecided ID of a single-constructor type code with its one constructor adds the binding at the
representative, keeps the branch valid (well-scoped, compatible, every reference still reachable),
makes each of the ID's fields reachable, and changes no valuation that holds. A projection of an
unopened pair whose own parent path is opened is thereby reduced to S7's case. Opening a chain of
unopened ancestors is this step repeated top-down (not proved here: P6). -/
theorem open_one {b : Branch} (hV : b.Valid S) {p : ID} (hp : b.map.Reach [] p)
    (hd : b.map.decision p = none) {s : TypeCode} {a : Nat} (hty : typeCodeOf S p = some s)
    (ha : s.sole = some a) :
    ∃ D', b.map.addBinds [(p, .ctor 0 a)] = some D' ∧ (Branch.mk D' b.log).Valid S ∧
      (∀ t, t < a → D'.Reach [] (.arg t p)) ∧
      ∀ σ, b.Holds S σ ↔ (Branch.mk D' b.log).Holds S σ := by
  have hl : b.map.lookup (b.map.canon p) = none := hd
  have hadd : b.map.addBinds [(p, .ctor 0 a)] = some ((b.map.canon p, .ctor 0 a) :: b.map) := by
    simp only [addBinds, addBind, hl]
  have hbs : BindsWS' b.map [(p, .ctor 0 a)] := ⟨⟨hp, fun _ h => nomatch h⟩, fun _ _ => trivial⟩
  have hws' := addBinds_wellScoped hV.ws hbs hadd
  have hsub : ∀ e ∈ b.map, e ∈ (b.map.canon p, Decision.ctor 0 a) :: b.map :=
    fun e he => List.mem_cons_of_mem _ he
  have hC' : Compatible S ((b.map.canon p, .ctor 0 a) :: b.map) :=
    addBinds_compatible hV.compat (fun e he => by
      simp only [List.mem_singleton] at he; subst he; exact ctorOK_sole hty ha) hadd
  refine ⟨_, hadd, ⟨hws', hC', fun e he x hx => ?_, hV.keys⟩, fun t ht => ?_, fun σ => ?_⟩
  · obtain ⟨hr, hty'⟩ := hV.refs e he x hx
    exact ⟨Reach.extends hV.ws hws' hsub hr, hty'⟩
  · refine ⟨Reach.extends hV.ws hws' hsub hp, .inl ⟨0, a, ?_, ht⟩⟩
    -- the representative of `p` is unchanged, and now carries the constructor
    let D' : DecisionMap := (b.map.canon p, .ctor 0 a) :: b.map
    have hkey : D'.ScopedIn (b.map.canon p) := hws'.keys _ List.mem_cons_self
    have hlook : D'.lookup (b.map.canon p) = some (.ctor 0 a) := by
      simp [D', DecisionMap.lookup, List.lookup]
    have hfix : D'.canon (b.map.canon p) = b.map.canon p :=
      canon_fix hws' hkey (fun j h => by rw [hlook] at h; cases h)
    have hc : D'.canon p = b.map.canon p := by rw [← canon_extends hws' hsub p, hfix]
    show D'.lookup (D'.canon p) = some (.ctor 0 a)
    rw [hc, hlook]
  · constructor
    · intro h
      refine ⟨h.coherent, h.wellTyped, (addBinds_sat_iff hV.ws hbs hadd h.coherent).mpr
        ⟨h.sat, (sat_cons σ _ _).mpr ⟨?_, fun _ h => by cases h⟩⟩, h.atoms⟩
      exact TypeCode.arity_of_sole ha (h.wellTyped _ _ hty)
    · intro h
      exact ⟨h.coherent, h.wellTyped,
        ((addBinds_sat_iff hV.ws hbs hadd h.coherent).mp h.sat).1, h.atoms⟩

end Live

/-! ## Axioms (pinned) -/

/-- info: 'KicsLean.pinnedModel_spec' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms KicsLean.pinnedModel_spec
/-- info: 'KicsLean.joint_valuation' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms KicsLean.joint_valuation
/-- info: 'KicsLean.joint_of_leaf' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms KicsLean.joint_of_leaf
/-- info: 'KicsLean.liveT_canon_value' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms KicsLean.liveT_canon_value
/-- info: 'KicsLean.LinAtom.refsOK_of_refsOKT' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms KicsLean.LinAtom.refsOK_of_refsOKT
/-- info: 'KicsLean.holds_open_iff' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms KicsLean.holds_open_iff
/-- info: 'KicsLean.open_one' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms KicsLean.open_one

end KicsLean
