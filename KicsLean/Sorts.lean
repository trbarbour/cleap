import KicsLean.SortCounterexample
import KicsLean.Invariants
theorem CleapLibraryModule.KicsLean.Sorts.runtime : True := trivial

/-!
# KicsLean.Sorts: type codes, typing contexts and compatible maps (step R2, Z1–Z8)

doc/TASK-R2.md, R2.0 and R2.1; doc/DESIGN.md L14, D28; doc/REVIEW-24-36.md §2.

The runtime decision map is untyped. D28 adds a **proof-level** context: the type code of each live
data root, and which root IDs are branch sites (program choices). The type code of an argument hole
`arg t i` is derived from the type code of `i` by the signature (`typeCodeOf`). A map is **compatible**
with a context (`Compatible`) when its constructor decisions match the signature and its aliases
join IDs of one type code.

* **Z1** the closed signature `TypeCode` (`nat`, `bool`, `prod a b`), its constructors, its field
  type codes, the type-code check on ground terms `matchesTypeCode` and one witness per type code.
* **Z2** `TypingCtx`, `typeCodeOf`, `Compatible`, and a checker `compatibleB` proved sound.
* **Z3** the cross-type map `SortCounterexample.D` of step R1 is well-scoped and **not**
  compatible (`x4`): X1–X3 change status, they are not deleted.
* **Z4** controls: a same-type alias, two independent pair holes, and a pair sharing a component
  with a number are compatible.
* **Z5** `typeCodeOf_canon`: canonicalising keeps the type code. **Z6** `addBind`, `addAliasF` (merging
  included) and `addBinds` preserve compatibility for typed bindings. **Z7** branch maps of a
  typed choice and guard insertion preserve it. **Z8** a merge whose second fields contradict
  fails after its first fields succeeded.

**Field type codes are position-determined (Y1).** `TypeCode.field s t` does not depend on the
constructor, which holds for every type code of this signature (`field_ctors`). It is what makes the
type code of an ID independent of the map: preservation needs no reasoning about how a map grows. A
sum type, whose field type codes depend on the constructor, would need the type code of `arg t i` to read
the decision of `i` (doc/reports/REPORT-R2.md).
-/

namespace KicsLean

/-! ## Z1: the signature -/

/-- The type codes of the closed product signature (D28, Y1). -/
inductive TypeCode where
  | nat
  | bool
  | prod (a b : TypeCode)
  deriving DecidableEq, Repr

namespace TypeCode

/-- The field type codes of each constructor, in constructor order: the order of `N.L`, `Bool.L` and
`Pair.L`. -/
def ctors : TypeCode → List (List TypeCode)
  | nat => [[], [nat]]
  | bool => [[], []]
  | prod a b => [[a, b]]

/-- The type code of field `t`, for every constructor that has one (Y1). -/
def field : TypeCode → Nat → Option TypeCode
  | nat, 0 => some nat
  | prod a _, 0 => some a
  | prod _ b, 1 => some b
  | _, _ => none

/-- **Y1, the law.** A field of a constructor has the type code `field` gives. -/
theorem field_ctors {s : TypeCode} {k : Nat} {fs : List TypeCode} (h : nth s.ctors k = some fs) {t : Nat}
    (ht : t < fs.length) : s.field t = some fs[t] := by
  cases s with
  | nat =>
    match k, h with
    | 0, h => simp [ctors] at h; subst h; simp at ht
    | 1, h => simp [ctors] at h; subst h; match t, ht with | 0, _ => rfl
  | bool =>
    match k, h with
    | 0, h => simp [ctors] at h; subst h; simp at ht
    | 1, h => simp [ctors] at h; subst h; simp at ht
  | prod a b =>
    match k, h with
    | 0, h =>
      simp [ctors] at h; subst h
      match t, ht with
      | 0, _ => rfl
      | 1, _ => rfl

/-- The constructors of a type code have no field beyond what `field` names. -/
theorem field_none {s : TypeCode} {k : Nat} {fs : List TypeCode} (h : nth s.ctors k = some fs) {t : Nat}
    (hf : s.field t = none) : fs.length ≤ t := by
  apply Nat.le_of_not_lt
  intro ht
  rw [field_ctors h ht] at hf
  cases hf

/-- The witness of a type code: constructor 0 everywhere (Q15, Y5). -/
def witness : TypeCode → GTerm
  | nat => .app 0 []
  | bool => .app 0 []
  | prod a b => .app 0 [witness a, witness b]

end TypeCode

/-- `g` is a ground term of type code `s`. -/
def matchesTypeCode : TypeCode → GTerm → Bool
  | .nat, .app 0 [] => true
  | .nat, .app 1 [g] => matchesTypeCode .nat g
  | .bool, .app 0 [] => true
  | .bool, .app 1 [] => true
  | .prod a b, .app 0 [g, h] => matchesTypeCode a g && matchesTypeCode b h
  | _, _ => false

theorem matchesTypeCode_witness : ∀ s : TypeCode, matchesTypeCode s s.witness = true
  | .nat => rfl
  | .bool => rfl
  | .prod a b => by simp [TypeCode.witness, matchesTypeCode, matchesTypeCode_witness a, matchesTypeCode_witness b]

/-- The witness of an optional type code: `app 0 []` where there is no type code. -/
def witnessO : Option TypeCode → GTerm
  | some s => s.witness
  | none => .app 0 []

/-- A term of a type code has one of the type code's constructors, and its arguments have the field
type codes. -/
theorem matchesTypeCode_app {s : TypeCode} {k : Nat} {gs : List GTerm} (h : matchesTypeCode s (.app k gs) = true) :
    ∃ fs, nth s.ctors k = some fs ∧ gs.length = fs.length ∧
      ∀ t (ht : t < gs.length) (hf : t < fs.length), matchesTypeCode fs[t] gs[t] = true := by
  cases s with
  | nat =>
    match k, gs, h with
    | 0, [], _ => exact ⟨[], rfl, rfl, fun _ ht => absurd ht (Nat.not_lt_zero _)⟩
    | 1, [g], h => exact ⟨[.nat], rfl, rfl, fun t ht _ => by
        match t, ht with | 0, _ => exact h⟩
  | bool =>
    match k, gs, h with
    | 0, [], _ => exact ⟨[], rfl, rfl, fun _ ht => absurd ht (Nat.not_lt_zero _)⟩
    | 1, [], _ => exact ⟨[], rfl, rfl, fun _ ht => absurd ht (Nat.not_lt_zero _)⟩
  | prod a b =>
    match k, gs, h with
    | 0, [g, g'], h =>
      simp only [matchesTypeCode, Bool.and_eq_true] at h
      exact ⟨[a, b], rfl, rfl, fun t ht _ => by
        match t, ht with
        | 0, _ => exact h.1
        | 1, _ => exact h.2⟩

/-! ## Z2: contexts and compatibility -/

/-- What a root ID is to the proof (D28): a data root of a type code, or a branch site (the ID of a
program choice, whose decisions select branches and build nothing). -/
inductive Site where
  | data (s : TypeCode)
  | branch
  deriving DecidableEq, Repr

/-- A typing context: what each root path is (D28, Y2). `none` for a path no live root uses. -/
abbrev TypingCtx := Path → Option Site

/-- The type code of an ID: a data root's type code, or the field type code of its parent (Y2). Branch sites
and unused roots have none. Independent of the map. -/
def typeCodeOf (Γ : TypingCtx) : ID → Option TypeCode
  | .prog p => match Γ p with
    | some (.data s) => some s
    | _ => none
  | .arg t i => (typeCodeOf Γ i).bind (·.field t)

/-- An argument hole of a typed ID has the field type code. -/
theorem typeCodeOf_arg (Γ : TypingCtx) (t : Nat) (i : ID) :
    typeCodeOf Γ (.arg t i) = (typeCodeOf Γ i).bind (·.field t) := rfl

/-- `i` is a branch site of `Γ`. -/
def IsBranch (Γ : TypingCtx) : ID → Prop
  | .prog p => Γ p = some .branch
  | .arg _ _ => False

instance (Γ : TypingCtx) : DecidablePred (IsBranch Γ) := fun i =>
  match i with
  | .prog p => inferInstanceAs (Decidable (Γ p = some .branch))
  | .arg _ _ => isFalse id

/-- A constructor decision `ctor k a` fits `i` (Y3): at a data ID of type code `s`, constructor `k`
of `s` has `a` fields; at a branch site, `a = 0`; anywhere else, nothing fits. -/
def CtorOK (Γ : TypingCtx) (i : ID) (k a : Nat) : Prop :=
  match typeCodeOf Γ i with
  | some s => ∃ fs, nth s.ctors k = some fs ∧ fs.length = a
  | none => IsBranch Γ i ∧ a = 0

/-- An alias fits when it joins two data IDs of one type code (Y3). -/
def AliasOK (Γ : TypingCtx) (i j : ID) : Prop :=
  ∃ s, typeCodeOf Γ i = some s ∧ typeCodeOf Γ j = some s

/-- A decision fits its ID. -/
def DecisionOK (Γ : TypingCtx) (i : ID) : Decision → Prop
  | .ctor k a => CtorOK Γ i k a
  | .alias j => AliasOK Γ i j

/-- **Z2. Compatibility of a context and a map (D28, Y3).** Every entry fits its ID. -/
def Compatible (Γ : TypingCtx) (D : List (ID × Decision)) : Prop :=
  ∀ e ∈ D, DecisionOK Γ e.1 e.2

/-! ### The checker -/

/-- `CtorOK`, as a function. -/
def ctorOKB (Γ : TypingCtx) (i : ID) (k a : Nat) : Bool :=
  match typeCodeOf Γ i with
  | some s => match nth s.ctors k with
    | some fs => fs.length == a
    | none => false
  | none => decide (IsBranch Γ i) && a == 0

/-- `DecisionOK`, as a function. -/
def decisionOKB (Γ : TypingCtx) (i : ID) : Decision → Bool
  | .ctor k a => ctorOKB Γ i k a
  | .alias j => match typeCodeOf Γ i with
    | some s => typeCodeOf Γ j == some s
    | none => false

/-- Decide `Compatible`. -/
def compatibleB (Γ : TypingCtx) (D : List (ID × Decision)) : Bool :=
  D.all fun e => decisionOKB Γ e.1 e.2

theorem decisionOKB_iff (Γ : TypingCtx) (i : ID) (d : Decision) :
    decisionOKB Γ i d = true ↔ DecisionOK Γ i d := by
  cases d with
  | ctor k a =>
    simp only [decisionOKB, ctorOKB, DecisionOK, CtorOK]
    split
    · rename_i s _
      split
      · rename_i fs hfs
        simp only [beq_iff_eq]
        constructor
        · intro h; exact ⟨fs, hfs, h⟩
        · rintro ⟨fs', h1, h2⟩; rw [hfs] at h1; cases h1; exact h2
      · rename_i hfs
        simp only [Bool.false_eq_true, false_iff]
        rintro ⟨fs', h1, _⟩; rw [hfs] at h1; cases h1
    · simp [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq]
  | alias j =>
    simp only [decisionOKB, DecisionOK, AliasOK]
    split
    · rename_i s hs
      simp only [beq_iff_eq]
      constructor
      · intro h; exact ⟨s, hs, h⟩
      · rintro ⟨s', h1, h2⟩; rw [hs] at h1; cases h1; exact h2
    · rename_i hs
      simp only [Bool.false_eq_true, false_iff]
      rintro ⟨s', h1, _⟩; rw [hs] at h1; cases h1

/-- **Z2. The checker is sound and complete.** -/
theorem compatibleB_iff (Γ : TypingCtx) (D : List (ID × Decision)) :
    compatibleB Γ D = true ↔ Compatible Γ D := by
  simp only [compatibleB, List.all_eq_true, Compatible, decisionOKB_iff]

theorem compatibleB_sound {Γ : TypingCtx} {D : List (ID × Decision)} (h : compatibleB Γ D = true) :
    Compatible Γ D := (compatibleB_iff Γ D).mp h

theorem Compatible.nil (Γ : TypingCtx) : Compatible Γ [] := fun _ h => by cases h

theorem Compatible.cons {Γ : TypingCtx} {D : List (ID × Decision)} {e : ID × Decision}
    (he : DecisionOK Γ e.1 e.2) (hD : Compatible Γ D) : Compatible Γ (e :: D) := by
  intro e' h
  rcases List.mem_cons.mp h with rfl | h
  · exact he
  · exact hD e' h

theorem Compatible.append {Γ : TypingCtx} {D E : List (ID × Decision)} (hE : Compatible Γ E)
    (hD : Compatible Γ D) : Compatible Γ (E ++ D) := by
  intro e h
  rcases List.mem_append.mp h with h | h
  · exact hE e h
  · exact hD e h

/-! ## Z5: canonicalising keeps the type code -/

section Canon

variable {Γ : TypingCtx} {D : DecisionMap}

open DecisionMap

/-- **Z5.** On a compatible map, every canonicalisation, at any fuel, keeps the type code. Only the
alias entries are used: they join IDs of one type code. -/
theorem typeCodeOf_canonF (hC : Compatible Γ D) : ∀ (f : Nat) (i : ID),
    typeCodeOf Γ (D.canonF f i) = typeCodeOf Γ i := by
  have look : ∀ (rec : ID → ID), (∀ x j, (x, Decision.alias j) ∈ D →
      typeCodeOf Γ (rec j) = typeCodeOf Γ j) → ∀ r, typeCodeOf Γ (D.canonLook rec r) = typeCodeOf Γ r := by
    intro rec hrec r
    unfold canonLook
    split
    · rename_i j hj
      have hm := lookup_mem hj
      obtain ⟨s, h1, h2⟩ := (hC _ hm : AliasOK Γ r j)
      rw [hrec _ _ hm, h1, h2]
    · rfl
  intro f
  induction f with
  | zero => intro i; rfl
  | succ f ih =>
    intro i
    show typeCodeOf Γ (D.canonStep (D.canonF f) i) = typeCodeOf Γ i
    have hl := look (D.canonF f) (fun _ j _ => ih j)
    induction i with
    | prog p => exact hl _
    | arg t i ih' =>
      simp only [canonStep]
      rw [hl, typeCodeOf_arg, typeCodeOf_arg, ih']

/-- **Z5.** `typeCodeOf (canon i) = typeCodeOf i` on a compatible map. -/
theorem typeCodeOf_canon (hC : Compatible Γ D) (i : ID) : typeCodeOf Γ (D.canon i) = typeCodeOf Γ i := by
  rw [canon_eq]; exact typeCodeOf_canonF hC _ i

/-- A branch site is its own canonical ID: it carries no alias. -/
theorem isBranch_canon (hC : Compatible Γ D) {i : ID} (hi : IsBranch Γ i) : D.canon i = i := by
  have hsi : typeCodeOf Γ i = none := by
    match i, hi with
    | .prog p, hi => simp [typeCodeOf, show Γ p = some .branch from hi]
  have look : ∀ (rec : ID → ID) r, typeCodeOf Γ r = none → D.canonLook rec r = r := by
    intro rec r hr
    unfold canonLook
    split
    · rename_i j hj
      obtain ⟨s, h1, _⟩ := (hC _ (lookup_mem hj) : AliasOK Γ r j)
      rw [hr] at h1; cases h1
    · rfl
  rw [canon_eq]
  match i, hi with
  | .prog p, _ => exact look _ _ hsi

/-- `CtorOK` transfers along canonicalisation. -/
theorem ctorOK_canon (hC : Compatible Γ D) {i : ID} {k a : Nat} (h : CtorOK Γ i k a) :
    CtorOK Γ (D.canon i) k a := by
  unfold CtorOK at h ⊢
  rw [typeCodeOf_canon hC]
  split at h
  · exact h
  · rename_i hn
    refine ⟨?_, h.2⟩
    rw [isBranch_canon hC h.1]; exact h.1

/-- `AliasOK` transfers along canonicalisation of both sides. -/
theorem aliasOK_canon (hC : Compatible Γ D) {i j : ID} (h : AliasOK Γ i j) :
    AliasOK Γ (D.canon i) (D.canon j) := by
  obtain ⟨s, h1, h2⟩ := h
  exact ⟨s, by rw [typeCodeOf_canon hC, h1], by rw [typeCodeOf_canon hC, h2]⟩

end Canon

/-! ## Z6: binding, aliasing and merging preserve compatibility -/

section Preserve

variable {Γ : TypingCtx}

open DecisionMap

/-- A typed binding: one that would be a compatible entry (Y4). -/
abbrev BindOK (Γ : TypingCtx) (b : ID × Decision) : Prop := DecisionOK Γ b.1 b.2

/-- Aliasing argument holes pairwise preserves compatibility, if each recursive call does on
argument holes of one type code. -/
theorem aliasArgs_compatible {rec : DecisionMap → ID → ID → Option DecisionMap} {ci cj : ID}
    (hrec : ∀ D D' t, Compatible Γ D →
      AliasOK Γ (ci.child t) (cj.child t) → rec D (ci.child t) (cj.child t) = some D' →
      Compatible Γ D') :
    ∀ (ts : List Nat) (D D' : DecisionMap), (∀ t ∈ ts, AliasOK Γ (ci.child t) (cj.child t)) →
      Compatible Γ D → aliasArgs rec ci cj ts D = some D' → Compatible Γ D'
  | [], D, D', _, hD, h => by simp [aliasArgs] at h; subst h; exact hD
  | t :: ts, D, D', hts, hD, h => by
    simp only [aliasArgs] at h
    split at h
    · rename_i D₁ h₁
      exact aliasArgs_compatible hrec ts D₁ D' (fun t' ht' => hts t' (List.mem_cons_of_mem _ ht'))
        (hrec D D₁ t hD (hts t List.mem_cons_self) h₁) h
    · cases h

/-- **Z6, aliasing.** `addAliasF` on two IDs of one type code preserves compatibility, at every
fuel: the occurs-check branches add an alias between canonical IDs of that type code, and the merge
branch recurses on argument holes, which have one field type code on both sides. -/
theorem addAliasF_compatible : ∀ (f : Nat) (D D' : DecisionMap) (i j : ID),
    Compatible Γ D → AliasOK Γ i j → addAliasF f D i j = some D' → Compatible Γ D'
  | 0, _, _, _, _, _, _, h => by simp [addAliasF] at h
  | f + 1, D, D', i, j, hD, hij, h => by
    have hc := aliasOK_canon hD hij
    simp only [addAliasF] at h
    split at h
    · cases h; exact hD
    · split at h
      · split at h
        · cases h
        · cases h; exact hD.cons hc
      · split at h
        · cases h
        · cases h
          obtain ⟨s, h1, h2⟩ := hc
          exact hD.cons ⟨s, h2, h1⟩
      · rename_i k a k' a' hk hk'
        split at h
        · rename_i heq
          obtain ⟨s, h1, h2⟩ := hc
          have hok : CtorOK Γ (D.canon i) k a := hD _ (lookup_mem hk)
          unfold CtorOK at hok
          rw [h1] at hok
          obtain ⟨fs, hfs, hlen⟩ := hok
          refine aliasArgs_compatible (fun D₀ D₁ t hD₀ ht h₁ =>
            addAliasF_compatible f D₀ D₁ _ _ hD₀ ht h₁) _ D D' ?_ hD h
          intro t ht
          have ht : t < a := List.mem_range.mp ht
          have hf := TypeCode.field_ctors hfs (t := t) (by omega)
          exact ⟨fs[t], by simp [ID.child, typeCodeOf_arg, h1, hf],
            by simp [ID.child, typeCodeOf_arg, h2, hf]⟩
        · cases h
      · cases h

/-- **Z6, one binding.** `addBind` with a typed binding preserves compatibility. -/
theorem addBind_compatible {D D' : DecisionMap} {b : ID × Decision} (hD : Compatible Γ D)
    (hb : BindOK Γ b) (h : D.addBind b = some D') : Compatible Γ D' := by
  obtain ⟨i, d⟩ := b
  cases d with
  | ctor k a =>
    simp only [addBind] at h
    split at h
    · cases h; exact hD.cons (ctorOK_canon hD hb)
    · split at h
      · cases h; exact hD
      · cases h
    · cases h
  | alias j => exact addAliasF_compatible _ D D' i j hD hb h

/-- **Z6.** `addBinds` with typed bindings preserves compatibility. -/
theorem addBinds_compatible : ∀ {D D' : DecisionMap} {bs : Binds}, Compatible Γ D →
    (∀ b ∈ bs, BindOK Γ b) → D.addBinds bs = some D' → Compatible Γ D'
  | D, D', [], hD, _, h => by simp [addBinds] at h; subst h; exact hD
  | D, D', b :: bs, hD, hbs, h => by
    simp only [addBinds] at h
    split at h
    · rename_i D₁ h₁
      exact addBinds_compatible (addBind_compatible hD (hbs b List.mem_cons_self) h₁)
        (fun b' hb' => hbs b' (List.mem_cons_of_mem _ hb')) h
    · cases h

/-! ## Z7: branch selection and guard insertion -/

/-- A typed choice (Y4): every branch's constructor decision fits the choice's ID. Narrowing a
data ID offers exactly its type code's constructors; a program choice at a branch site has arities
0. -/
def ChoiceOK (Γ : TypingCtx) (i : ID) (ars : List Nat) : Prop :=
  ∀ k a, nth ars k = some a → CtorOK Γ i k a

/-- **Z7.** The branch maps of a typed choice at its canonical ID are compatible. -/
theorem branchMaps_compatible {D : DecisionMap} (hD : Compatible Γ D) {c : ID} :
    ∀ (ars : List Nat) (k₀ : Nat), (∀ k a, nth ars k = some a → CtorOK Γ c (k₀ + k) a) →
      ∀ D' ∈ branchMaps c D k₀ ars, Compatible Γ D'
  | [], _, _, _, h => by simp [branchMaps] at h
  | a :: ars, k₀, hok, D', h => by
    simp only [branchMaps, List.mem_cons] at h
    rcases h with rfl | h
    · exact hD.cons (show CtorOK Γ c k₀ a by simpa using hok 0 a rfl)
    · exact branchMaps_compatible hD ars (k₀ + 1)
        (fun k a' h' => by rw [show k₀ + 1 + k = k₀ + (k + 1) by omega]; exact hok (k + 1) a' h')
        D' h

/-- A typed constraint: its bindings are typed. -/
def ConstraintOK (Γ : TypingCtx) : Constraint → Prop
  | .bind bs => ∀ b ∈ bs, BindOK Γ b
  | .atom _ => True

/-- **Z7, guard insertion.** The map a typed guard extends a compatible map to is compatible. -/
theorem checkConstraint_compatible {D D' : DecisionMap} {c : Constraint} {j : ID}
    (hD : Compatible Γ D) (hc : ConstraintOK Γ c) (h : checkConstraint D c = .missing j D') :
    Compatible Γ D' := by
  cases c with
  | bind bs =>
    simp only [checkConstraint] at h
    split at h
    · cases h
    · rename_i D₁ h₁
      split at h
      · cases h
      · split at h
        · cases h; exact addBinds_compatible hD hc h₁
        · cases h
  | atom _ => simp [checkConstraint] at h

/-- What a probe asks of the search, in a typed term (Y4): a `need` is a typed choice at its
canonical ID, an `assume` extends to a compatible map. -/
def ProbeOK {α : Type} (Γ : TypingCtx) : Probe α → Prop
  | .need c ars => ChoiceOK Γ c ars
  | .assume _ D' => Compatible Γ D'
  | _ => True

/-- **Z7.** The children of a node whose probe is `ProbeOK` are compatible. -/
theorem children_compatible {α : Type} {D : DecisionMap} (hD : Compatible Γ D) {p : Probe α}
    (hp : ProbeOK Γ p) : ∀ D' ∈ children D p, Compatible Γ D' := by
  cases p with
  | need c ars =>
    exact branchMaps_compatible hD ars 0 (fun k a h => by simpa using hp k a h)
  | assume j D₁ =>
    intro D' h
    simp only [children, List.mem_singleton] at h
    subst h; exact hp
  | _ => intro D' h; simp [children] at h

theorem ProbeOK.map {α β : Type} {Γ : TypingCtx} {f : α → β} {p : Probe α} (h : ProbeOK Γ p) :
    ProbeOK Γ (p.map f) := by
  cases p <;> exact h

theorem ProbeOK.seq2 {α β γ : Type} {Γ : TypingCtx} {f : α → β → γ} {p : Probe α} {q : Probe β}
    (hp : ProbeOK Γ p) (hq : ProbeOK Γ q) : ProbeOK Γ (Probe.seq2 f p q) := by
  cases p with
  | value v => exact ProbeOK.map hq
  | _ => exact hp

/-- A typed choice transfers to the canonical ID. -/
theorem choiceOK_canon {D : DecisionMap} (hC : Compatible Γ D) {i : ID} {ars : List Nat}
    (h : ChoiceOK Γ i ars) : ChoiceOK Γ (D.canon i) ars :=
  fun k a hk => ctorOK_canon hC (h k a hk)

end Preserve

/-! ## Z3, Z4: the counterexample changes status; controls -/

namespace SortCounterexample

/-- The context of the counterexample: `i` (path `[0]`) a number, `j` (path `[1]`) a pair of
numbers. -/
def Γx : TypingCtx := fun p =>
  if p = [0] then some (.data .nat)
  else if p = [1] then some (.data (.prod .nat .nat)) else none

/-- **Z3.** X1–X3 change status: the map `D = [(i, alias j)]` is well-scoped (X1) and *not*
compatible with `Γx`, so the instance theorem over compatible states (Z12, Z13) does not apply
to it. -/
theorem x4 : D.WellScoped ∧ ¬ Compatible Γx D :=
  ⟨x1.1, fun h => by
    have := (compatibleB_iff Γx D).mpr h
    exact absurd this (by decide)⟩

/-- **Z4, same-type control.** With both roots numbers the same alias is compatible. -/
def Γnn : TypingCtx := fun p => if p = [0] ∨ p = [1] then some (.data .nat) else none

theorem z4_sameTypeCode : D.WellScoped ∧ Compatible Γnn D :=
  ⟨x1.1, compatibleB_sound (by decide)⟩

/-- **Z4, independent pair holes.** Two pairs of numbers `p`, `q`, each decided to a pair with
open fields, and an unrelated number. -/
def Γpq : TypingCtx := fun p =>
  if p = [0] ∨ p = [1] then some (.data (.prod .nat .nat))
  else if p = [2] then some (.data .nat) else none

def Dpq : DecisionMap := [(.prog [1], .ctor 0 2), (.prog [0], .ctor 0 2)]

theorem z4_independent : Dpq.WellScoped ∧ Compatible Γpq Dpq :=
  ⟨DecisionMap.wellScoped_sound (by decide), compatibleB_sound (by decide)⟩

/-- **Z4, a shared component.** The first field of the pair `p` is aliased to the number `x`
(path `[2]`): one component shared with a number. -/
def Dshare : DecisionMap := [(.arg 0 (.prog [0]), .alias (.prog [2])), (.prog [0], .ctor 0 2)]

theorem z4_shared : Dshare.WellScoped ∧ Compatible Γpq Dshare :=
  ⟨DecisionMap.wellScoped_sound (by decide), compatibleB_sound (by decide)⟩

/-- The same shared map with the *pair* aliased to the number is not compatible. -/
theorem z4_shared_wrong :
    ¬ Compatible Γpq [(.prog [0], .alias (.prog [2]))] := fun h =>
  absurd ((compatibleB_iff _ _).mpr h) (by decide)

/-! ### Z8: a contradiction in the second field of a merge -/

/-- `p = (x₀, 0)` and `q = (x₁, succ _)`: the first fields are open, the second fields
contradict. -/
def Dmerge : DecisionMap :=
  [(.arg 1 (.prog [1]), .ctor 1 1), (.prog [1], .ctor 0 2),
   (.arg 1 (.prog [0]), .ctor 0 0), (.prog [0], .ctor 0 2)]

theorem z8_compatible : Dmerge.WellScoped ∧ Compatible Γpq Dmerge :=
  ⟨DecisionMap.wellScoped_sound (by decide), compatibleB_sound (by decide)⟩

/-- **Z8.** Aliasing the first fields alone succeeds; aliasing the pairs fails, because the
merge reaches the second fields after the first fields succeeded. -/
theorem z8 :
    (Dmerge.addBind (.arg 0 (.prog [0]), .alias (.arg 0 (.prog [1])))).isSome = true ∧
    Dmerge.addBind (.prog [0], .alias (.prog [1])) = none := by
  decide +kernel

/-- The merge of two pairs with agreeing second fields succeeds and stays compatible. -/
def Dagree : DecisionMap :=
  [(.arg 1 (.prog [1]), .ctor 0 0), (.prog [1], .ctor 0 2),
   (.arg 1 (.prog [0]), .ctor 0 0), (.prog [0], .ctor 0 2)]

theorem z8_agree : ∃ D', Dagree.addBind (.prog [0], .alias (.prog [1])) = some D' ∧
    compatibleB Γpq D' = true := by
  refine ⟨_, rfl, ?_⟩
  decide +kernel

end SortCounterexample

/-- info: 'KicsLean.TypeCode.field_ctors' depends on axioms: [propext] -/
#guard_msgs in #print axioms TypeCode.field_ctors

/-- info: 'KicsLean.compatibleB_iff' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms compatibleB_iff

/-- info: 'KicsLean.typeCodeOf_canon' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms typeCodeOf_canon

/-- info: 'KicsLean.addAliasF_compatible' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms addAliasF_compatible

/-- info: 'KicsLean.addBinds_compatible' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms addBinds_compatible

/-- info: 'KicsLean.children_compatible' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms children_compatible

/-- info: 'KicsLean.SortCounterexample.x4' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SortCounterexample.x4

/-- info: 'KicsLean.SortCounterexample.z8' does not depend on any axioms -/
#guard_msgs in #print axioms SortCounterexample.z8

end KicsLean
