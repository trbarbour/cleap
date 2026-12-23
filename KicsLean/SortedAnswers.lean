import KicsLean.AtomGuard
import KicsLean.Equality
import KicsLean.Answers
theorem CleapLibraryModule.KicsLean.SortedAnswers.runtime : True := trivial

/-!
# KicsLean.SortedAnswers: well-typed and raw answers agree on typed programs (steps N2a, N2c)

doc/REVIEW-63-79.md §1, doc/reports/REPORT-N2.md. The public meaning of a typed query,
`answers S P v` (`KicsLean.Answers`), ranges over valuations that are **coherent and well-typed** by
the query's context. This module relates it to the raw relation `answersRaw`:

* `answersA` is the well-typed existential at the joint meaning (`answersA_iff_with`, `Iff.rfl`).
* **Conservation.** For a context whose data roots are numbers or Booleans (`FlatCtx`), the
  *repair* `repairV S σ` of a coherent valuation is coherent and well-typed (`coherent_repairV`,
  `wellTypedValuation_repairV`), and every typed reference term keeps its binding value under it
  (`N.L.sem_repair`, `Bool.L.sem_repair`). So a typed program has the same answers under the
  two relations (`answers_iff_raw`). The repair keeps a legal constructor head and repairs
  its fields; a malformed head becomes the type code's witness. It is one function of (type code, tree),
  so an alias between two IDs of one type code survives it. A generated type conserves by
  transport (`Transport.conserves`).
* Without atom guards the well-typed and joint relations agree (`N.L.answers_iff_answersA`).

Products are outside `FlatCtx`: a malformed pair head forces the witness, whose children
disagree with the independently repaired child IDs (REPORT-N2, open).
-/

namespace KicsLean

/-! ## The relations

`answersWith`, `answers` and `answers.raw` are in `KicsLean.Answers`. -/

/-- The joint relation is the well-typed existential at the search's joint meaning, where the
search agrees with the joint meaning (`LawfulJoint`; `answersA_iff_with` gives it at
`JointSem.semA` by definition, step B1). -/
theorem answersA_iff_branch {α β : Type} [NonDet α] [Normalize α] [Semantics α β] [Simulates α β] [TermTyping α β] [BranchTerm α β] [JointSem α β] [LawfulJoint α β]
    (S : TypingCtx) (P : Program α) (v : β) :
    answersA S P v ↔ answersWith BranchTerm.semA S P v :=
  answersWith_congr fun _ σ => (LawfulJoint.semA_eq σ _).symm

/-- **Q3 for every lifted type**: without atom guards the binding and joint readings give the
same answers (step B1, R5). -/
theorem answers_iff_answersA_of_noAtom {α β : Type} [NonDet α] [Normalize α] [Semantics α β]
    [Simulates α β] [TermTyping α β] [BranchTerm α β] [JointSem α β]
    [LawfulJoint α β] {S : TypingCtx} {P : Program α}
    (h : ∀ n, BranchTerm.NoAtom (P n Supply.root)) (v : β) : answers S P v ↔ answersA S P v :=
  answers_iff_answersA_of fun n σ =>
    (LawfulJoint.semA_eq σ _).symm.trans (BranchTerm.noAtom_semA σ (h n))

/-! ## Contexts of numbers and Booleans -/

/-- No data root of `S` is a product: every typed ID is a number or a Boolean. -/
def FlatCtx (S : TypingCtx) : Prop := ∀ (p : Path) (a b : TypeCode), S p ≠ some (.data (.prod a b))

/-- A type code that is a number or a Boolean. -/
def TypeCode.Flat (s : TypeCode) : Prop := s = .nat ∨ s = .bool

theorem typeCodeOf_flat {S : TypingCtx} (hF : FlatCtx S) :
    ∀ {i : ID} {s : TypeCode}, typeCodeOf S i = some s → s.Flat
  | .prog p, s, h => by
    have hd : S p = some (.data s) := by
      revert h; simp only [typeCodeOf]; split
      · intro h; cases h; assumption
      · intro h; cases h
    cases s with
    | nat => exact .inl rfl
    | bool => exact .inr rfl
    | prod a b => exact absurd hd (hF p a b)
  | .arg t i, s, h => by
    rw [typeCodeOf_arg] at h
    cases hi : typeCodeOf S i with
    | none => rw [hi] at h; cases h
    | some s0 =>
      rw [hi] at h
      rcases typeCodeOf_flat hF hi with rfl | rfl
      · cases t with
        | zero => cases h; exact .inl rfl
        | succ t => cases h
      · cases h

/-! ## The repair -/

/-- Repair a tree at type code `nat`: legal heads kept, fields repaired, anything else zero. -/
def repairNat : GTerm → GTerm
  | .app 0 [] => .app 0 []
  | .app 1 [g] => .app 1 [repairNat g]
  | .app 0 (_ :: _) => .app 0 []
  | .app 1 [] => .app 0 []
  | .app 1 (_ :: _ :: _) => .app 0 []
  | .app (_ + 2) _ => .app 0 []

/-- Repair a tree at type code `bool`: legal heads kept, anything else `false`. -/
def repairBool : GTerm → GTerm
  | .app 0 [] => .app 0 []
  | .app 1 [] => .app 1 []
  | .app 0 (_ :: _) => .app 0 []
  | .app 1 (_ :: _) => .app 0 []
  | .app (_ + 2) _ => .app 0 []

/-- Repair a tree at a type code. A product becomes its witness (outside `FlatCtx`). -/
def TypeCode.repair : TypeCode → GTerm → GTerm
  | .nat => repairNat
  | .bool => repairBool
  | .prod a b => fun _ => (TypeCode.prod a b).witness

/-- **The repaired valuation**: each typed ID repaired at its type code, the others unchanged. -/
def repairV (S : TypingCtx) (σ : Valuation) : Valuation := fun i =>
  match typeCodeOf S i with
  | some s => s.repair (σ i)
  | none => σ i

theorem repairV_some {S : TypingCtx} {σ : Valuation} {i : ID} {s : TypeCode} (h : typeCodeOf S i = some s) :
    repairV S σ i = s.repair (σ i) := by
  show (match typeCodeOf S i with
    | some s => s.repair (σ i)
    | none => σ i) = _
  rw [h]

theorem repairV_none {S : TypingCtx} {σ : Valuation} {i : ID} (h : typeCodeOf S i = none) :
    repairV S σ i = σ i := by
  show (match typeCodeOf S i with
    | some s => s.repair (σ i)
    | none => σ i) = _
  rw [h]

/-- A repaired number is zero, or the successor of a repaired field. -/
theorem repairNat_cases : ∀ g : GTerm,
    repairNat g = .app 0 [] ∨ ∃ g', g = .app 1 [g'] ∧ repairNat g = .app 1 [repairNat g']
  | .app 0 [] => .inl rfl
  | .app 1 [g] => .inr ⟨g, rfl, rfl⟩
  | .app 0 (_ :: _) => .inl rfl
  | .app 1 [] => .inl rfl
  | .app 1 (_ :: _ :: _) => .inl rfl
  | .app (_ + 2) _ => .inl rfl

theorem repairBool_arity : ∀ g : GTerm, (repairBool g).arity = 0
  | .app 0 [] => rfl
  | .app 1 [] => rfl
  | .app 0 (_ :: _) => rfl
  | .app 1 (_ :: _) => rfl
  | .app (_ + 2) _ => rfl

theorem matchesTypeCode_repairNat : ∀ g : GTerm, matchesTypeCode .nat (repairNat g) = true
  | .app 0 [] => rfl
  | .app 1 [g] => matchesTypeCode_repairNat g
  | .app 0 (_ :: _) => rfl
  | .app 1 [] => rfl
  | .app 1 (_ :: _ :: _) => rfl
  | .app (_ + 2) _ => rfl

theorem matchesTypeCode_repairBool : ∀ g : GTerm, matchesTypeCode .bool (repairBool g) = true
  | .app 0 [] => rfl
  | .app 1 [] => rfl
  | .app 0 (_ :: _) => rfl
  | .app 1 (_ :: _) => rfl
  | .app (_ + 2) _ => rfl

/-- **The repair is well-typed.** -/
theorem wellTypedValuation_repairV {S : TypingCtx} (hF : FlatCtx S) (σ : Valuation) : WellTypedValuation S (repairV S σ) := by
  intro i s h
  rw [repairV_some h]
  rcases typeCodeOf_flat hF h with rfl | rfl
  · exact matchesTypeCode_repairNat _
  · exact matchesTypeCode_repairBool _

/-- **The repair is coherent.** A number's successor head keeps its field, which coherence of
`σ` makes the child ID, repaired at the field's type code; IDs with no type code have children with none. -/
theorem coherent_repairV {S : TypingCtx} (hF : FlatCtx S) {σ : Valuation} (hσ : Coherent σ) :
    Coherent (repairV S σ) := by
  intro i t ht
  cases hs : typeCodeOf S i with
  | none =>
    have hc : typeCodeOf S (.arg t i) = none := by rw [typeCodeOf_arg, hs]; rfl
    have ht' : t < (σ i).arity := by rw [repairV_none hs] at ht; exact ht
    simp only [repairV_none hs, repairV_none hc]
    exact hσ i t ht'
  | some s =>
    rcases typeCodeOf_flat hF hs with rfl | rfl
    · rcases repairNat_cases (σ i) with e | ⟨g, hg, e⟩
      · simp only [repairV_some hs, TypeCode.repair, e, GTerm.arity_app] at ht
        exact absurd ht (by simp)
      · have ht0 : t = 0 := by
          rw [repairV_some hs] at ht
          simp only [TypeCode.repair, e, GTerm.arity_app, List.length_singleton] at ht
          omega
        subst ht0
        have hc : typeCodeOf S (.arg 0 i) = some .nat := by rw [typeCodeOf_arg, hs]; rfl
        have hchild : σ (.arg 0 i) = g := by
          have := hσ i 0 (by rw [hg]; exact Nat.zero_lt_one)
          simp only [hg] at this
          exact this.symm
        rw [repairV_some hc, hchild]
        simp only [repairV_some hs, TypeCode.repair, e]
        rfl
    · rw [repairV_some hs] at ht
      simp only [TypeCode.repair, repairBool_arity] at ht
      exact absurd ht (Nat.not_lt_zero _)

/-! ## What the repair keeps -/

/-- A decodable number is its own repair. -/
theorem repairNat_of_decode : ∀ {g : GTerm} {v : Nat}, N.L.decode g = some v → repairNat g = g
  | .app 0 [], _, _ => rfl
  | .app 1 [g], v, h => by
    show GTerm.app 1 [repairNat g] = _
    cases hg : N.L.decode g with
    | none =>
      have h' : (N.L.decode g).map (· + 1) = some v := h
      rw [hg] at h'; cases h'
    | some w => rw [repairNat_of_decode hg]
  | .app 0 (_ :: _), _, h => nomatch h
  | .app 1 [], _, h => nomatch h
  | .app 1 (_ :: _ :: _), _, h => nomatch h
  | .app (_ + 2) _, _, h => nomatch h

/-- A decodable Boolean is its own repair. -/
theorem repairBool_of_decode : ∀ {g : GTerm} {v : Bool}, Bool.L.decode g = some v → repairBool g = g
  | .app 0 [], _, _ => rfl
  | .app 1 [], _, _ => rfl
  | .app 0 (_ :: _), _, h => nomatch h
  | .app 1 (_ :: _), _, h => nomatch h
  | .app (_ + 2) _, _, h => nomatch h

/-- A legal constructor head survives the repair at a flat type code. -/
theorem repair_ctorIs {s : TypeCode} (hs : s.Flat) {k a : Nat}
    (hok : ∃ fs, nth s.ctors k = some fs ∧ fs.length = a) {g : GTerm} (h : g.ctorIs k a = true) :
    (s.repair g).ctorIs k a = true := by
  obtain ⟨as, rfl, rfl⟩ := GTerm.ctorIs_iff.mp h
  obtain ⟨fs, hfs, hlen⟩ := hok
  rcases hs with rfl | rfl
  · match k, as, hfs, hlen with
    | 0, [], _, _ => rfl
    | 1, [_], _, _ => rfl
  · match k, as, hfs, hlen with
    | 0, [], _, _ => rfl
    | 1, [], _, _ => rfl

/-- A constructor test that fits its ID survives the repair. -/
theorem ctorIs_repairV {S : TypingCtx} (hF : FlatCtx S) {σ : Valuation} {i : ID} {k a : Nat}
    (hok : CtorOK S i k a) (h : (σ i).ctorIs k a = true) : (repairV S σ i).ctorIs k a = true := by
  unfold CtorOK at hok
  cases hs : typeCodeOf S i with
  | none => rw [repairV_none hs]; exact h
  | some s =>
    rw [hs] at hok
    rw [repairV_some hs]
    exact repair_ctorIs (typeCodeOf_flat hF hs) hok h

/-- A choice that fits its ID chooses the same branch under the repair. -/
theorem choose_repairV {S : TypingCtx} (hF : FlatCtx S) {σ : Valuation} {i : ID} {ars : List Nat}
    (hok : ChoiceOK S i ars) {k : Nat} (h : choose σ i ars = some k) :
    choose (repairV S σ) i ars = some k := by
  unfold choose at h ⊢
  by_cases hc : nth ars (σ i).index = some (σ i).arity
  · rw [ite_eq_left hc] at h
    cases h
    have hct : (σ i).ctorIs (σ i).index (σ i).arity = true := by
      simp [GTerm.ctorIs]
    have h' := ctorIs_repairV hF (hok _ _ hc) hct
    obtain ⟨as, he, hlen⟩ := GTerm.ctorIs_iff.mp h'
    rw [he]
    simp only [GTerm.index_app, GTerm.arity_app, hlen]
    rw [ite_eq_left hc]
  · rw [ite_eq_right hc] at h; cases h

/-- A binding that fits its IDs holds under the repair when it holds. -/
theorem holds_repairV {S : TypingCtx} (hF : FlatCtx S) {σ : Valuation} {i : ID} {d : Decision}
    (hok : DecisionOK S i d) (h : d.holds σ i = true) : d.holds (repairV S σ) i = true := by
  cases d with
  | ctor k a => exact ctorIs_repairV hF hok h
  | alias j =>
    obtain ⟨s, hi, hj⟩ := hok
    have e : σ i = σ j := of_decide_eq_true h
    show decide (repairV S σ i = repairV S σ j) = true
    rw [repairV_some hi, repairV_some hj, e]
    exact decide_eq_true rfl

theorem satB_repairV {S : TypingCtx} (hF : FlatCtx S) {σ : Valuation} :
    ∀ {bs : List (ID × Decision)}, (∀ b ∈ bs, BindOK S b) → satB σ bs = true →
      satB (repairV S σ) bs = true
  | [], _, _ => rfl
  | b :: bs, hok, h => by
    have h' : b.2.holds σ b.1 = true ∧ satB σ bs = true := by
      simpa [satB] using h
    have hb := holds_repairV hF (hok b (List.mem_cons_self ..)) h'.1
    have ht := satB_repairV hF (fun b' hb' => hok b' (List.mem_cons_of_mem b hb')) h'.2
    simp only [satB, List.all_cons, Bool.and_eq_true]
    exact ⟨hb, ht⟩

/-- A typed guard that lets a value through under `σ` lets it through under the repair. -/
theorem gate_repairV {β : Type} {S : TypingCtx} (hF : FlatCtx S) {σ : Valuation} {c : Constraint}
    (hc : ConstraintOK S c) {s s' : Sem β} {v : β} (hs : s = .value v → s' = .value v)
    (h : c.gate σ s = .value v) : c.gate (repairV S σ) s' = .value v := by
  cases c with
  | bind bs =>
    simp only [Constraint.gate] at h ⊢
    by_cases hb : (Constraint.bind bs).holds σ = true
    · rw [ite_eq_left hb] at h
      have hb' : (Constraint.bind bs).holds (repairV S σ) = true := satB_repairV hF hc hb
      rw [ite_eq_left hb']
      exact hs h
    · rw [ite_eq_right hb] at h; cases h
  | atom _ => cases h

/-! ## Conservation for the reference types -/

/-- **Conservation for `N.L`.** A typed term keeps its binding value under the repair. -/
theorem N.L.sem_repair {S : TypingCtx} (hF : FlatCtx S) (σ : Valuation) :
    ∀ {t : N.L}, N.L.Typed S t → ∀ {v : Nat}, N.L.sem σ t = .value v →
      N.L.sem (repairV S σ) t = .value v
  | _, .zero, _, h => h
  | _, .succ hx, v, h => by
    show Sem.map (· + 1) (N.L.sem (repairV S σ) _) = _
    change Sem.map (· + 1) (N.L.sem σ _) = _ at h
    cases hs : N.L.sem σ _ with
    | value u => rw [hs] at h; rw [N.L.sem_repair hF σ hx hs]; exact h
    | fail => rw [hs] at h; cases h
    | cut => rw [hs] at h; cases h
  | .choice i ars alts, .choice hok ha, v, h => by
    rw [N.L.sem.eq_3] at h ⊢
    cases hc : choose σ i ars with
    | none => rw [hc] at h; cases h
    | some k =>
      rw [hc] at h
      rw [choose_repairV hF hok hc]
      exact N.L.sem_repair hF σ (ha k) h
  | _, .fail, _, h => by cases h
  | .hole i, .hole hs, v, h => by
    show Sem.ofOption (N.L.decode (repairV S σ i)) = _
    change Sem.ofOption (N.L.decode (σ i)) = _ at h
    cases hd : N.L.decode (σ i) with
    | none => rw [hd] at h; cases h
    | some w =>
      rw [repairV_some hs]
      show Sem.ofOption (N.L.decode (repairNat (σ i))) = _
      rw [repairNat_of_decode hd, hd]
      rw [hd] at h; exact h
  | .guard g c x, .guard hc hx, v, h => by
    change c.gate σ (N.L.sem σ x) = _ at h
    exact gate_repairV hF hc (N.L.sem_repair hF σ hx) h
  | _, .cut, _, h => by cases h

/-- **Conservation for `Bool.L`.** -/
theorem Bool.L.sem_repair {S : TypingCtx} (hF : FlatCtx S) (σ : Valuation) :
    ∀ {t : Bool.L}, Bool.L.Typed S t → ∀ {v : Bool}, Bool.L.sem σ t = .value v →
      Bool.L.sem (repairV S σ) t = .value v
  | _, .false, _, h => h
  | _, .true, _, h => h
  | .choice i ars alts, .choice hok ha, v, h => by
    rw [Bool.L.sem.eq_3] at h ⊢
    cases hc : choose σ i ars with
    | none => rw [hc] at h; cases h
    | some k =>
      rw [hc] at h
      rw [choose_repairV hF hok hc]
      exact Bool.L.sem_repair hF σ (ha k) h
  | _, .fail, _, h => by cases h
  | .hole i, .hole hs, v, h => by
    show Sem.ofOption (Bool.L.decode (repairV S σ i)) = _
    change Sem.ofOption (Bool.L.decode (σ i)) = _ at h
    cases hd : Bool.L.decode (σ i) with
    | none => rw [hd] at h; cases h
    | some w =>
      rw [repairV_some hs]
      show Sem.ofOption (Bool.L.decode (repairBool (σ i))) = _
      rw [repairBool_of_decode hd, hd]
      rw [hd] at h; exact h
  | .guard g c x, .guard hc hx, v, h => by
    change c.gate σ (Bool.L.sem σ x) = _ at h
    exact gate_repairV hF hc (Bool.L.sem_repair hF σ hx) h
  | _, .cut, _, h => by cases h

/-! ## The generic statement -/

/-- **Conservation** for a typed family: a typed term keeps its binding value under the repair
of a coherent valuation, for a context of numbers and Booleans. -/
class Conserves (α : Type) (β : outParam Type) [NonDet α] [Normalize α] [Semantics α β]
    [TermTyping α β] : Prop where
  sem_repair : ∀ {S : TypingCtx} {σ : Valuation} {t : α} {v : β}, FlatCtx S →
    TermTyping.Typed S t → Semantics.sem σ t = .value v → Semantics.sem (repairV S σ) t = .value v

instance : Conserves N.L Nat := ⟨fun hF ht h => N.L.sem_repair hF _ ht h⟩

instance : Conserves Bool.L Bool := ⟨fun hF ht h => Bool.L.sem_repair hF _ ht h⟩

/-- **`Conserves` by transport** (a generated type, through its isomorphism with a reference
type that conserves). The well-typed relation reads the image, so the reference's repair serves. -/
theorem Transport.conserves {α ρ β β' : Type} [NonDet α] [NonDet ρ] [Normalize ρ] [Semantics ρ β']
    [TermTyping ρ β'] [Conserves ρ β'] (I : RefIso α ρ) (V : ValIso β β')
    (H : RefHom α ρ I.toRefMaps) :
    @Conserves α β _ (Transport.normalize I.toRefMaps) (Transport.semantics I.toRefMaps V.fwd)
      (Transport.termTyping I V H) :=
  @Conserves.mk α β _ (Transport.normalize I.toRefMaps) (Transport.semantics I.toRefMaps V.fwd)
    (Transport.termTyping I V H) (fun {S σ t v} hF ht h => by
      show (Semantics.sem (repairV S σ) (I.toRef t)).map V.fwd = .value v
      have h' : (Semantics.sem σ (I.toRef t)).map V.fwd = .value v := h
      cases hs : Semantics.sem σ (I.toRef t) with
      | value w =>
        rw [hs] at h'
        rw [Conserves.sem_repair (α := ρ) hF (show TermTyping.Typed S (I.toRef t) from ht) hs]
        exact h'
      | _ => rw [hs] at h'; cases h')

section Generic

variable {α β : Type} [NonDet α] [Normalize α] [Semantics α β] [TermTyping α β] [Conserves α β]

/-- **Conservation, per fuel.** A coherent success of a typed run has a coherent well-typed success
for the same value at the same fuel. -/
theorem wellTyped_success {S : TypingCtx} (hF : FlatCtx S) {t : α} (ht : TermTyping.Typed S t)
    {σ : Valuation} (hσ : Coherent σ) {v : β} (h : Semantics.sem σ t = .value v) :
    ∃ σ', Coherent σ' ∧ WellTypedValuation S σ' ∧ Semantics.sem σ' t = .value v :=
  ⟨repairV S σ, coherent_repairV hF hσ, wellTypedValuation_repairV hF σ, Conserves.sem_repair hF ht h⟩

/-- **N2 conservation.** For a program typed at every fuel under a context of numbers and
Booleans, the well-typed and the raw binding relations agree. -/
theorem answers_iff_raw {S : TypingCtx} (hF : FlatCtx S) {P : Program α}
    (hT : ∀ n, TermTyping.Typed S (P n Supply.root)) (v : β) :
    answers S P v ↔ answersRaw P v := by
  constructor
  · exact answers.raw
  · rintro ⟨n, σ, hσ, h⟩
    obtain ⟨σ', hc, hs, h'⟩ := wellTyped_success hF (hT n) hσ h
    exact ⟨n, σ', hc, hs, h'⟩

end Generic

/-! ## Agreement with the joint relation on atom-free programs -/

/-- Without atom guards the binding and joint meanings coincide (`N.L.noAtom_semA`), so the
well-typed relation is the joint one. -/
theorem N.L.answers_iff_answersA {S : TypingCtx} {P : Program N.L}
    (h : ∀ n, N.L.NoAtom (P n Supply.root)) (v : Nat) : answers S P v ↔ answersA S P v := by
  constructor
  · rintro ⟨n, σ, hc, hs, hv⟩
    exact ⟨n, σ, hc, hs, (N.L.noAtom_semA σ (h n)).trans hv⟩
  · rintro ⟨n, σ, hc, hs, hv⟩
    exact ⟨n, σ, hc, hs, (N.L.noAtom_semA σ (h n)).symm.trans hv⟩

/-- `N.L.answers_iff_answersA` for Booleans. -/
theorem Bool.L.answers_iff_answersA {S : TypingCtx} {P : Program Bool.L}
    (h : ∀ n, Bool.L.NoAtom (P n Supply.root)) (v : Bool) :
    answers S P v ↔ answersA S P v := by
  constructor
  · rintro ⟨n, σ, hc, hs, hv⟩
    exact ⟨n, σ, hc, hs, (Bool.L.noAtom_semA σ (h n)).trans hv⟩
  · rintro ⟨n, σ, hc, hs, hv⟩
    exact ⟨n, σ, hc, hs, (Bool.L.noAtom_semA σ (h n)).symm.trans hv⟩

/-! ## Root assignments -/

/-- A valuation built from root assignments is well-typed when every data root gets a term of its
type code (contexts of numbers and Booleans). -/
theorem wellTyped_ofRoots {S : TypingCtx} (hF : FlatCtx S) {r : Path → GTerm}
    (hr : ∀ p s, S p = some (.data s) → matchesTypeCode s (r p) = true) :
    WellTypedValuation S (Valuation.ofRoots r) := by
  intro i
  induction i with
  | prog p =>
    intro s h
    have hd : S p = some (.data s) := by
      revert h; simp only [typeCodeOf]; split
      · intro h; cases h; assumption
      · intro h; cases h
    exact hr p s hd
  | arg t i ih =>
    intro s h
    rw [typeCodeOf_arg] at h
    cases hi : typeCodeOf S i with
    | none => rw [hi] at h; cases h
    | some s0 =>
      rw [hi] at h
      have hp := ih s0 hi
      rcases typeCodeOf_flat hF hi with rfl | rfl
      · cases t with
        | succ t => cases h
        | zero =>
          cases h
          show matchesTypeCode .nat (nthD (Valuation.ofRoots r i).args 0 (.app 0 [])) = true
          revert hp
          generalize Valuation.ofRoots r i = g
          intro hp
          match g, hp with
          | .app 0 [], _ => rfl
          | .app 1 [g], hp => exact hp
      · cases h

/-! ## Axiom pins -/

/-- info: 'KicsLean.wellTypedValuation_repairV' does not depend on any axioms -/
#guard_msgs in #print axioms wellTypedValuation_repairV
/-- info: 'KicsLean.coherent_repairV' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms coherent_repairV
/-- info: 'KicsLean.choose_repairV' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms choose_repairV
/-- info: 'KicsLean.gate_repairV' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms gate_repairV
/-- info: 'KicsLean.N.L.sem_repair' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms N.L.sem_repair
/-- info: 'KicsLean.Bool.L.sem_repair' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Bool.L.sem_repair
/-- info: 'KicsLean.wellTyped_success' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms wellTyped_success
/-- info: 'KicsLean.answers_iff_raw' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms answers_iff_raw
/-- info: 'KicsLean.wellTyped_ofRoots' does not depend on any axioms -/
#guard_msgs in #print axioms wellTyped_ofRoots
/-- info: 'KicsLean.answersA_iff_branch' does not depend on any axioms -/
#guard_msgs in #print axioms answersA_iff_branch
/-- info: 'KicsLean.answers_iff_answersA_of_noAtom' does not depend on any axioms -/
#guard_msgs in #print axioms answers_iff_answersA_of_noAtom
/-- info: 'KicsLean.N.L.answers_iff_answersA' depends on axioms: [propext] -/
#guard_msgs in #print axioms N.L.answers_iff_answersA
/-- info: 'KicsLean.Bool.L.answers_iff_answersA' depends on axioms: [propext] -/
#guard_msgs in #print axioms Bool.L.answers_iff_answersA
/-- info: 'KicsLean.Transport.conserves' depends on axioms: [propext] -/
#guard_msgs in #print axioms Transport.conserves

end KicsLean
