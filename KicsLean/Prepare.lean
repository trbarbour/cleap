import KicsLean.Branch
theorem CleapLibraryModule.KicsLean.Prepare.runtime : True := trivial

/-!
# KicsLean.Prepare: one operation that prepares a post (step S9)

doc/TASK-S9.md S9.1 (X1–X4, Z2); doc/DESIGN.md D36, D41, Q27.

A post's atom may refer to a number field of a pair that the map has not opened. Step S8 proved
that opening one such pair keeps a branch valid and loses no valuation (`open_one`, moved here).
`preparePost` is the **one operation** (X1) that admission, the child of a post and the refusal
report all use: it walks each reference's path from the top down (X2), re-reading the current
representative after earlier openings, skips a constructor that is already justified, opens an
undecided sole constructor (`TypeCode.sole`), and rejects an inaccessible parent (a dead field);
then it checks that every reference is a number (a wrong type).

* **X3 (Z2).** `preparePost_spec`: on a valid branch the result is valid with the atom posted, every
  reference is reachable in it (`refsOK`), it extends the map at the front, every valuation that
  held still holds and conversely, and it keeps the roots of the map inside any set of roots that
  contains the references' roots (`RootsIn`, for the derivation's universe, X5).
  `preparePost_of_refsOK`: an atom admitted today is prepared with no opening (X8), so the
  alias-free and the opened-path cases are the special cases. `preparePost_idem`: preparing twice is
  preparing once.
* **X4.** Openings add no branching: a pair has one constructor, so a post has at most one child.
  Their cost is the walk's length, `prepareCost` (one step per ID on each reference's path), and the
  number of openings is the growth of the map; neither is charged to the node count or the branching
  bound (a post is one node, as before).

The roots of an ID (`ID.root`, `RootsIn`, `canon_root`) moved here from `KicsLean.Derive`, and the
single-constructor facts (`TypeCode.sole`, `ctorOK_sole`, `open_one`) from `KicsLean.PairField`.
-/

namespace KicsLean

open DecisionMap

/-- **Why a probe was refused** (R9 of doc/TASK-B1.md). The three reasons are exclusive; each
refused probe has exactly one (`refusalOf`, `refusalOf_clash_iff`, `refusalOf_deadField_iff`,
`refusalOf_wrongType_iff`: Q4). -/
inductive RefusalReason where
  /-- The key is already logged with another payload: two atoms under one key. -/
  | clash
  /-- A reference names a field the decision map does not have and cannot open: an ID under a
  constructor without that field, or under an undecided parent with more than one constructor
  (step S9: an undecided single-constructor parent is opened, `preparePost`). -/
  | deadField
  /-- Every reference is in scope, but one is not a number: an operand of another type. -/
  | wrongType
  deriving DecidableEq, Repr, Inhabited

/-! ## Roots -/

/-- The root path of an ID. -/
def ID.root : ID → Path
  | .prog p => p
  | .arg _ i => i.root

@[simp] theorem ID.root_child (t : Nat) (i : ID) : (i.child t).root = i.root := rfl

/-- Every key and alias target of `D` has its root in `R`. -/
def RootsIn (R : List Path) (D : DecisionMap) : Prop :=
  ∀ e ∈ D, e.1.root ∈ R ∧ ∀ j, e.2 = .alias j → j.root ∈ R

theorem RootsIn.cons {R : List Path} {D : DecisionMap} {i : ID} {d : Decision}
    (hD : RootsIn R D) (hi : i.root ∈ R) (hd : ∀ j, d = .alias j → j.root ∈ R) :
    RootsIn R ((i, d) :: D) := fun e he => by
  rcases List.mem_cons.mp he with rfl | he
  · exact ⟨hi, hd⟩
  · exact hD e he

theorem RootsIn.mono {R R' : List Path} (h : ∀ p ∈ R, p ∈ R') {D : DecisionMap}
    (hD : RootsIn R D) : RootsIn R' D := fun e he =>
  ⟨h _ (hD e he).1, fun j hj => h _ ((hD e he).2 j hj)⟩

theorem lookup_alias_mem : ∀ {D : DecisionMap} {i j : ID}, D.lookup i = some (.alias j) →
    (i, Decision.alias j) ∈ D
  | [], _, _, h => by simp [DecisionMap.lookup, List.lookup] at h
  | (k, d) :: D, i, j, h => by
    simp only [DecisionMap.lookup, List.lookup] at h
    split at h
    · rename_i heq
      have : i = k := by simpa using heq
      subst this; cases h; exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (lookup_alias_mem h)

theorem canonLook_root {R : List Path} {D : DecisionMap} (hD : RootsIn R D) {rec : ID → ID}
    (hrec : ∀ j, j.root ∈ R → (rec j).root ∈ R) {r : ID} (hr : r.root ∈ R) :
    (D.canonLook rec r).root ∈ R := by
  simp only [DecisionMap.canonLook]
  split
  · rename_i j hl
    exact hrec j ((hD _ (lookup_alias_mem hl)).2 j rfl)
  · exact hr

theorem canonStep_root {R : List Path} {D : DecisionMap} (hD : RootsIn R D) {rec : ID → ID}
    (hrec : ∀ j, j.root ∈ R → (rec j).root ∈ R) : ∀ (i : ID), i.root ∈ R →
    (D.canonStep rec i).root ∈ R
  | .prog _, h => canonLook_root hD hrec h
  | .arg t i, h => by
    simp only [DecisionMap.canonStep]
    exact canonLook_root hD hrec (show (ID.arg t (D.canonStep rec i)).root ∈ R from
      canonStep_root hD hrec i h)

theorem canonF_root {R : List Path} {D : DecisionMap} (hD : RootsIn R D) :
    ∀ (f : Nat) (i : ID), i.root ∈ R → (D.canonF f i).root ∈ R
  | 0, _, h => h
  | f + 1, i, h => canonStep_root hD (fun j hj => canonF_root hD f j hj) i h

theorem canon_root {R : List Path} {D : DecisionMap} (hD : RootsIn R D) {i : ID}
    (h : i.root ∈ R) : (D.canon i).root ∈ R := by
  simp only [DecisionMap.canon]
  split
  · exact canonF_root hD _ i h
  · exact h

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

section Open

variable {S : TypingCtx}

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
unopened ancestors is this step repeated top-down (`prepareID_spec`, step S9). -/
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

end Open

/-- A list whose `all` is false has a member that fails (without `Classical.choice`, unlike
`List.all_eq_false`). -/
theorem exists_of_all_false {β : Type} {p : β → Bool} : ∀ {l : List β}, l.all p = false →
    ∃ x ∈ l, p x = false
  | [], h => by simp at h
  | y :: l, h => by
    cases hy : p y with
    | false => exact ⟨y, by simp, hy⟩
    | true =>
      simp only [List.all_cons, hy, Bool.true_and] at h
      obtain ⟨x, hx, hp⟩ := exists_of_all_false h
      exact ⟨x, List.mem_cons_of_mem _ hx, hp⟩

theorem all_false_of_mem {β : Type} {p : β → Bool} {l : List β} {x : β} (hx : x ∈ l)
    (hp : p x = false) : l.all p = false := by
  cases h : l.all p with
  | false => rfl
  | true => simp [List.all_eq_true.mp h x hx] at hp

/-! ## The operation (X1, X2) -/

/-- The result of preparing a post: the opened map, or a refusal with its reason. -/
inductive Prep where
  | ok (D : DecisionMap)
  | refused (r : RefusalReason)
  deriving DecidableEq, Repr

/-- Whether a preparation was refused. -/
def Prep.isRefused : Prep → Bool
  | .ok _ => false
  | .refused _ => true

/-- The reason of a refused preparation. -/
def Prep.reason? : Prep → Option RefusalReason
  | .ok _ => none
  | .refused r => some r

/-- **X2, one reference.** Prepare the path of one ID, top-down: prepare the parent, then read its
decision through the current representative. A constructor with the field: nothing to do. An
undecided parent of a single-constructor type code with the field: open it with its one
constructor, at its representative. Otherwise the field is dead. -/
def prepareID (S : TypingCtx) : ID → DecisionMap → Prep
  | .prog _, D => .ok D
  | .arg t p, D =>
    match prepareID S p D with
    | .refused r => .refused r
    | .ok D₁ =>
      match D₁.decision p with
      | some (.ctor _ a) => if t < a then .ok D₁ else .refused .deadField
      | some (.alias _) => .refused .deadField
      | none =>
        match (typeCodeOf S p).bind TypeCode.sole with
        | some a => if t < a then .ok ((D₁.canon p, .ctor 0 a) :: D₁) else .refused .deadField
        | none => .refused .deadField

/-- **X2, every reference**, in order: a later reference sees the openings of earlier ones, so a
shared ancestor is found decided the second time. -/
def prepareRefs (S : TypingCtx) : List ID → DecisionMap → Prep
  | [], D => .ok D
  | x :: xs, D =>
    match prepareID S x D with
    | .ok D₁ => prepareRefs S xs D₁
    | .refused r => .refused r

/-- **X1. Prepare a post**: open the paths of the atom's references, then check that each is a
number. A dead field is reported before a wrong type, as by today's admission. -/
def preparePost (S : TypingCtx) (D : DecisionMap) (a : LinAtom) : Prep :=
  match prepareRefs S a.refs D with
  | .ok D' => if a.refs.all (fun x => typeCodeOf S x == some .nat) then .ok D' else .refused .wrongType
  | .refused r => .refused r

/-- The length of an ID's path, the ID included: the steps of `prepareID`. -/
def ID.walkLen : ID → Nat
  | .prog _ => 1
  | .arg _ p => p.walkLen + 1

/-- **X4. The walk's cost**: one step per ID on each reference's path. -/
def prepareCost (a : LinAtom) : Nat := (a.refs.map ID.walkLen).sum

/-- **X4. The openings of a prepared post**: how much the map grew. -/
def Prep.openings (D : DecisionMap) : Prep → Nat
  | .ok D' => D'.length - D.length
  | .refused _ => 0

/-! ## The laws (X3, Z2) -/

section Laws

variable {S : TypingCtx}

theorem prepareID_refused_deadField : ∀ {x : ID} {D : DecisionMap} {r : RefusalReason},
    prepareID S x D = .refused r → r = .deadField
  | .prog _, _, _, h => by simp [prepareID] at h
  | .arg t p, D, r, h => by
    simp only [prepareID] at h
    split at h
    · cases h; exact prepareID_refused_deadField (by assumption)
    · split at h
      · split at h
        · cases h
        · cases h; rfl
      · cases h; rfl
      · split at h
        · split at h
          · cases h
          · cases h; rfl
        · cases h; rfl

theorem prepareRefs_refused_deadField : ∀ {xs : List ID} {D : DecisionMap} {r : RefusalReason},
    prepareRefs S xs D = .refused r → r = .deadField
  | [], _, _, h => by simp [prepareRefs] at h
  | x :: xs, D, r, h => by
    simp only [prepareRefs] at h
    split at h
    · exact prepareRefs_refused_deadField h
    · cases h; exact prepareID_refused_deadField (by assumption)

/-- A reachable ID needs no opening. -/
theorem prepareID_of_reach {D : DecisionMap} : ∀ {x : ID}, D.Reach [] x → prepareID S x D = .ok D
  | .prog _, _ => rfl
  | .arg t p, ⟨hp, h⟩ => by
    rcases h with ⟨k, a, hd, ht⟩ | ⟨a, hm, _⟩
    · simp only [prepareID, prepareID_of_reach hp, hd, ht, ite_true]
    · cases hm

theorem prepareRefs_of_reach {D : DecisionMap} : ∀ {xs : List ID}, (∀ x ∈ xs, D.Reach [] x) →
    prepareRefs S xs D = .ok D
  | [], _ => rfl
  | x :: xs, h => by
    simp only [prepareRefs, prepareID_of_reach (h x List.mem_cons_self)]
    exact prepareRefs_of_reach fun y hy => h y (List.mem_cons_of_mem _ hy)

/-- **X8, agreement.** An atom admitted today is prepared with no opening: the map is unchanged. -/
theorem preparePost_of_refsOK {D : DecisionMap} {a : LinAtom} (h : a.refsOK S D = true) :
    preparePost S D a = .ok D := by
  have hs := LinAtom.refsOK_spec h
  have hall : a.refs.all (fun x => typeCodeOf S x == some .nat) = true :=
    List.all_eq_true.mpr fun x hx => by simp [(hs x hx).2]
  simp only [preparePost, prepareRefs_of_reach fun x hx => (hs x hx).1, hall, ite_true]

/-- The laws of one reference's walk, on a valid branch with any log. -/
theorem prepareID_spec {L : AtomLog} : ∀ (x : ID) {D D' : DecisionMap},
    Branch.Valid S ⟨D, L⟩ → prepareID S x D = .ok D' →
    Branch.Valid S ⟨D', L⟩ ∧ D'.Reach [] x ∧ (∃ l, D' = l ++ D) ∧
      (∀ σ, Branch.Holds S σ ⟨D, L⟩ ↔ Branch.Holds S σ ⟨D', L⟩) ∧
      (∀ R, RootsIn R D → x.root ∈ R → RootsIn R D')
  | .prog _, D, D', hV, h => by
    simp only [prepareID, Prep.ok.injEq] at h
    subst h
    exact ⟨hV, trivial, ⟨[], rfl⟩, fun _ => Iff.rfl, fun _ hR _ => hR⟩
  | .arg t p, D, D', hV, h => by
    simp only [prepareID] at h
    split at h
    · cases h
    · rename_i D₁ h₁
      obtain ⟨hV₁, hp₁, ⟨l₁, hl₁⟩, hH₁, hR₁⟩ := prepareID_spec p hV h₁
      split at h
      · rename_i k a hd
        split at h
        · rename_i ht
          cases h
          exact ⟨hV₁, ⟨hp₁, .inl ⟨k, a, hd, ht⟩⟩, ⟨l₁, hl₁⟩, hH₁, hR₁⟩
        · cases h
      · cases h
      · rename_i hd
        split at h
        · rename_i a hs
          split at h
          · rename_i ht
            cases h
            obtain ⟨s, hty, hsa⟩ : ∃ s, typeCodeOf S p = some s ∧ s.sole = some a := by
              cases hty : typeCodeOf S p with
              | none => rw [hty] at hs; cases hs
              | some s => rw [hty] at hs; exact ⟨s, rfl, hs⟩
            obtain ⟨D₂, hadd, hV₂, hf, hH₂⟩ := open_one (b := ⟨D₁, L⟩) hV₁ hp₁ hd hty hsa
            have hl : D₁.lookup (D₁.canon p) = none := hd
            have hadd' : D₁.addBinds [(p, .ctor 0 a)] = some ((D₁.canon p, .ctor 0 a) :: D₁) := by
              simp only [addBinds, addBind, hl]
            rw [hadd'] at hadd
            cases hadd
            refine ⟨hV₂, hf t ht, ⟨(D₁.canon p, .ctor 0 a) :: l₁, by rw [hl₁]; rfl⟩,
              fun σ => (hH₁ σ).trans (hH₂ σ), fun R hR hx => ?_⟩
            have hR' := hR₁ R hR hx
            exact hR'.cons (canon_root hR' hx) (fun _ h => by cases h)
          · cases h
        · cases h

/-- The laws of the walk over every reference. -/
theorem prepareRefs_spec {L : AtomLog} : ∀ (xs : List ID) {D D' : DecisionMap},
    Branch.Valid S ⟨D, L⟩ → prepareRefs S xs D = .ok D' →
    Branch.Valid S ⟨D', L⟩ ∧ (∀ x ∈ xs, D'.Reach [] x) ∧ (∃ l, D' = l ++ D) ∧
      (∀ σ, Branch.Holds S σ ⟨D, L⟩ ↔ Branch.Holds S σ ⟨D', L⟩) ∧
      (∀ R, RootsIn R D → (∀ x ∈ xs, x.root ∈ R) → RootsIn R D')
  | [], D, D', hV, h => by
    simp only [prepareRefs, Prep.ok.injEq] at h
    subst h
    exact ⟨hV, (fun _ h => nomatch h), ⟨[], rfl⟩, fun _ => Iff.rfl, fun _ hR _ => hR⟩
  | x :: xs, D, D', hV, h => by
    simp only [prepareRefs] at h
    split at h
    · rename_i D₁ h₁
      obtain ⟨hV₁, hx₁, ⟨l₁, hl₁⟩, hH₁, hR₁⟩ := prepareID_spec x hV h₁
      obtain ⟨hV', hxs, ⟨l₂, hl₂⟩, hH', hR'⟩ := prepareRefs_spec xs hV₁ h
      have hsub : ∀ e ∈ D₁, e ∈ D' := fun e he => by rw [hl₂]; exact List.mem_append_right _ he
      refine ⟨hV', fun y hy => ?_, ⟨l₂ ++ l₁, by rw [hl₂, hl₁, List.append_assoc]⟩,
        fun σ => (hH₁ σ).trans (hH' σ), fun R hR hroots => ?_⟩
      · rcases List.mem_cons.mp hy with rfl | hy
        · exact Reach.extends hV₁.ws hV'.ws hsub hx₁
        · exact hxs y hy
      · exact hR' R (hR₁ R hR (hroots x List.mem_cons_self))
          (fun y hy => hroots y (List.mem_cons_of_mem _ hy))
    · cases h

/-- **Z2, the laws of X3.** On a valid branch, a prepared post: the branch with the opened map and
the atom posted is valid; every reference is reachable in the opened map (today's admission
there); the opened map extends the old one at the front; every valuation that held still holds
and conversely; and roots stay inside any set that contains the references' roots. -/
theorem preparePost_spec {b : Branch} (hV : b.Valid S) {g : ID} (hl : b.log.lookup g = none)
    {a : LinAtom} {D' : DecisionMap} (h : preparePost S b.map a = .ok D') :
    Branch.Valid S ⟨D', (g, a) :: b.log⟩ ∧ a.refsOK S D' = true ∧ (∃ l, D' = l ++ b.map) ∧
      (∀ σ, b.Holds S σ ↔ Branch.Holds S σ ⟨D', b.log⟩) ∧
      (∀ R, RootsIn R b.map → (∀ x ∈ a.refs, x.root ∈ R) → RootsIn R D') := by
  simp only [preparePost] at h
  cases h₁ : prepareRefs S a.refs b.map with
  | refused r => rw [h₁] at h; cases h
  | ok D₁ =>
    rw [h₁] at h
    cases hall : a.refs.all (fun x => typeCodeOf S x == some .nat) with
    | false => rw [hall] at h; cases h
    | true =>
      simp only [hall, ite_true, Prep.ok.injEq] at h
      subst h
      obtain ⟨hV', hx, hl', hH, hR⟩ := prepareRefs_spec (L := b.log) a.refs hV h₁
      have hok : a.refsOK S D₁ = true := LinAtom.refsOK_of fun x hx' =>
        ⟨hx x hx', by simpa using List.all_eq_true.mp hall x hx'⟩
      exact ⟨hV'.post hl hok, hok, hl', hH, hR⟩

/-- **Z2, preparing twice is preparing once.** -/
theorem preparePost_idem {b : Branch} (hV : b.Valid S) {a : LinAtom} {D' : DecisionMap}
    (h : preparePost S b.map a = .ok D') : preparePost S D' a = .ok D' := by
  have hV0 : Branch.Valid S ⟨b.map, []⟩ := ⟨hV.ws, hV.compat, (fun _ h => nomatch h), List.nodup_nil⟩
  exact preparePost_of_refsOK (preparePost_spec (b := ⟨b.map, []⟩) (g := .prog []) hV0 rfl h).2.1

theorem preparePost_ok_refs {D D' : DecisionMap} {a : LinAtom} (h : preparePost S D a = .ok D') :
    prepareRefs S a.refs D = .ok D' := by
  simp only [preparePost] at h
  cases h₁ : prepareRefs S a.refs D with
  | refused r => rw [h₁] at h; cases h
  | ok D₁ =>
    rw [h₁] at h
    cases hall : a.refs.all (fun x => typeCodeOf S x == some .nat) with
    | false => simp only [hall, Bool.false_eq_true, ite_false] at h; cases h
    | true => simp only [hall, ite_true, Prep.ok.injEq] at h; rw [h]

theorem preparePost_ok_types {D D' : DecisionMap} {a : LinAtom} (h : preparePost S D a = .ok D') :
    ∀ x ∈ a.refs, typeCodeOf S x = some .nat := by
  simp only [preparePost] at h
  cases h₁ : prepareRefs S a.refs D with
  | refused r => rw [h₁] at h; cases h
  | ok D₁ =>
    rw [h₁] at h
    cases hall : a.refs.all (fun x => typeCodeOf S x == some .nat) with
    | false => simp only [hall, Bool.false_eq_true, ite_false] at h; cases h
    | true => intro x hx; simpa using List.all_eq_true.mp hall x hx

/-- A post is refused by the walk exactly when it is a dead field, and by the type check exactly
when it is a wrong type; it is never refused as a clash. -/
theorem preparePost_refused {D : DecisionMap} {a : LinAtom} {r : RefusalReason}
    (h : preparePost S D a = .refused r) :
    (r = .deadField ∧ (prepareRefs S a.refs D).isRefused = true) ∨
      (r = .wrongType ∧ ∃ D', prepareRefs S a.refs D = .ok D' ∧
        ∃ x ∈ a.refs, typeCodeOf S x ≠ some .nat) := by
  simp only [preparePost] at h
  cases h₁ : prepareRefs S a.refs D with
  | refused r' =>
    rw [h₁] at h; cases h
    exact .inl ⟨prepareRefs_refused_deadField h₁, rfl⟩
  | ok D' =>
    rw [h₁] at h
    cases hall : a.refs.all (fun x => typeCodeOf S x == some .nat) with
    | true => simp [hall] at h
    | false =>
      simp only [hall, Bool.false_eq_true, ite_false, Prep.refused.injEq] at h
      subst h
      refine .inr ⟨rfl, D', rfl, ?_⟩
      obtain ⟨x, hx, hn⟩ := exists_of_all_false hall
      exact ⟨x, hx, by simpa using hn⟩

end Laws


/-! ## Axioms (pinned) -/

/-- info: 'KicsLean.preparePost' does not depend on any axioms -/
#guard_msgs in #print axioms preparePost
/-- info: 'KicsLean.preparePost_spec' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms preparePost_spec
/-- info: 'KicsLean.preparePost_of_refsOK' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms preparePost_of_refsOK
/-- info: 'KicsLean.preparePost_idem' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms preparePost_idem
/-- info: 'KicsLean.preparePost_refused' depends on axioms: [propext] -/
#guard_msgs in #print axioms preparePost_refused
/-- info: 'KicsLean.open_one' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms open_one

end KicsLean
