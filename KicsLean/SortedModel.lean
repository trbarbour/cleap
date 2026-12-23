import KicsLean.Sorts
import KicsLean.Unification
theorem CleapLibraryModule.KicsLean.SortedModel.runtime : True := trivial

/-!
# KicsLean.SortedModel: one joint, type-correct model of a compatible map (step R2, Z9–Z10)

doc/TASK-R2.md, R2.2; doc/DESIGN.md L14, L17, D28, D30, Q17.

**Z9.** `smodel Γ D` is the valuation of `DecisionMap.model` (U3) with one change: a canonical
class that the map leaves undecided gets the **witness of its type code** (Y5), not `app 0 []`.
Every ID of the class reads the same term, since the model depends on an ID only through its
canonical ID. For a compatible well-scoped map it is coherent, satisfies the map, and gives
every ID that has a type code a ground term of that type code (`smodel_spec`). This is the model that
the cross-type map of step R1 lacks: there, one canonical class would need a number and a pair.

**Z10 (Q17).** Two representations of the typed ground values of this signature: the indexed
family `IVal s`, and the raw image `{g : GTerm // matchesTypeCode s g}`. Both are given with encoding,
decoding and the round trips on the image. The comparison is in doc/reports/REPORT-R2.md §2.
-/

namespace KicsLean

open DecisionMap

/-! ## Z9: the well-typed model -/

/-- The term of `i` under `D`, with fuel: the decided constructor of its canonical class with
argument terms built the same way, or the witness of the class's type code where nothing is decided
(Y5). -/
def sbuild (Γ : TypingCtx) (D : DecisionMap) : Nat → ID → GTerm
  | 0, i => witnessO (typeCodeOf Γ (D.canon i))
  | f + 1, i => match D.lookup (D.canon i) with
    | some (.ctor k a) => .app k ((List.range a).map fun t => sbuild Γ D f (.arg t (D.canon i)))
    | _ => witnessO (typeCodeOf Γ (D.canon i))

/-- **Z9.** The well-typed model of a map. -/
def smodel (Γ : TypingCtx) (D : DecisionMap) : Valuation := sbuild Γ D (D.length + 1)

section Model

variable {Γ : TypingCtx} {D : DecisionMap}

theorem sbuild_canon {f : Nat} {x y : ID} (h : D.canon x = D.canon y) :
    sbuild Γ D f x = sbuild Γ D f y := by
  cases f <;> simp [sbuild, h]

theorem sbuild_stable (hD : D.WellScoped) {r : ID → Nat} (hr : IsRank D r)
    (hb : ∀ i, r i ≤ D.length) :
    ∀ n i, r (D.canon i) < n → ∀ f, n ≤ f → sbuild Γ D f i = sbuild Γ D n i
  | 0, _, h, _, _ => absurd h (Nat.not_lt_zero _)
  | n + 1, i, hn, f, hf => by
    obtain ⟨f', rfl⟩ : ∃ f', f = f' + 1 := ⟨f - 1, by omega⟩
    simp only [sbuild]
    split
    · rename_i k a hl
      congr 1
      apply List.map_congr_left
      intro t ht
      have ht : t < a := List.mem_range.mp ht
      have hs : D.ScopedIn (.arg t (D.canon i)) :=
        ⟨hD.keys _ (lookup_mem hl), k, a, lookup_mem hl, ht⟩
      have h1 := (canon_scoped hD hr hb hs).2.2
      have h2 := hr.2 _ _ _ (lookup_mem hl) t ht
      exact sbuild_stable hD hr hb n _ (by omega) f' (by omega)
    · rfl

/-- The witness of a type code is coherent with the field type codes. -/
theorem witness_args (s : TypeCode) {t : Nat} (ht : t < s.witness.arity) :
    s.witness.args[t] = witnessO (s.field t) := by
  cases s with
  | nat => simp [TypeCode.witness] at ht
  | bool => simp [TypeCode.witness] at ht
  | prod a b =>
    match t, ht with
    | 0, _ => rfl
    | 1, _ => rfl

/-- Below an undecided canonical ID nothing is decided, so its argument holes are their own
canonical IDs. -/
theorem canon_arg_undecided (hD : D.WellScoped) {i : ID} (hl : D.lookup (D.canon i) = none)
    (t : Nat) : D.canon (.arg t i) = .arg t (D.canon i) ∧
      D.lookup (.arg t (D.canon i)) = none := by
  have hn : D.lookup (.arg t (D.canon i)) = none := by
    cases h : D.lookup (.arg t (D.canon i)) with
    | none => rfl
    | some d =>
      exact absurd (hD.keys _ (lookup_mem h)) (ScopedIn.not_arg_of_undecided hD hl)
  refine ⟨?_, hn⟩
  rw [canon_arg]
  simp [canonLook, hn]

/-- **Z9.** The well-typed model of a well-scoped map is coherent and satisfies the map: neither
needs compatibility, which only well-typedness (`sbuild_wellTyped`) uses. -/
theorem smodel_coherent_sat (hD : D.WellScoped) :
    Coherent (smodel Γ D) ∧ (smodel Γ D ⊨ D) := by
  obtain ⟨r₀, hr₀⟩ := hD.acyclic
  obtain ⟨r, hr, hb⟩ := exists_bounded_rank hr₀
  refine ⟨?_, ?_⟩
  · intro i t ht
    simp only [smodel] at ht ⊢
    rcases hl : D.lookup (D.canon i) with _ | ⟨k, a⟩ | j
    · -- An undecided class: its witness, whose fields are the witnesses of the field type codes.
      have e1 : sbuild Γ D (D.length + 1) i = witnessO (typeCodeOf Γ (D.canon i)) := by
        simp only [sbuild, hl]
      obtain ⟨hca, hna⟩ := canon_arg_undecided hD hl t
      have e2 : sbuild Γ D (D.length + 1) (.arg t i) =
          witnessO (typeCodeOf Γ (.arg t (D.canon i))) := by
        simp only [sbuild, hca, hna]
      rw [e2, typeCodeOf_arg]
      have ht' : t < (witnessO (typeCodeOf Γ (D.canon i))).arity := by rw [← e1]; exact ht
      apply Option.some.inj
      rw [← List.getElem?_eq_getElem, e1]
      revert ht'
      cases typeCodeOf Γ (D.canon i) with
      | none => intro ht'; simp [witnessO] at ht'
      | some s =>
        intro ht'
        rw [List.getElem?_eq_getElem ht']
        exact congrArg some (witness_args s ht')
    · have e1 : sbuild Γ D (D.length + 1) i = .app k ((List.range a).map
          fun t => sbuild Γ D D.length (.arg t (D.canon i))) := by simp only [sbuild, hl]
      simp only [e1, GTerm.arity_app, List.length_map, List.length_range] at ht
      simp only [e1, GTerm.args_app, List.getElem_map, List.getElem_range]
      have ht' : t < a := ht
      have hs : D.ScopedIn (.arg t (D.canon i)) :=
        ⟨hD.keys _ (lookup_mem hl), k, a, lookup_mem hl, ht'⟩
      have h1 := (canon_scoped hD hr hb hs).2.2
      have h2 := hr.2 _ _ _ (lookup_mem hl) t ht'
      have h3 := hb (D.canon i)
      rw [sbuild_canon (canon_arg_decided hD hl ht')]
      exact (sbuild_stable hD hr hb D.length _ (by omega) (D.length + 1) (by omega)).symm
    · exact absurd hl (lookup_canon_ne_alias hD i j)
  · intro e he
    obtain ⟨x, d⟩ := e
    cases d with
    | alias y =>
      simp only [Decision.holds, decide_eq_true_eq, smodel]
      exact sbuild_canon (canon_alias hD he)
    | ctor k a =>
      have hfix := canon_fix hD (hD.keys _ he) (by simp [lookup_of_mem hD.nodup he])
      simp only [Decision.holds, smodel, sbuild, hfix, lookup_of_mem hD.nodup he]
      simp [GTerm.ctorIs, GTerm.index, GTerm.arity, GTerm.args]

/-- A term built from a constructor of a type code and arguments of the field type codes has the type code. -/
theorem matchesTypeCode_of_app {s : TypeCode} {k : Nat} {fs : List TypeCode} {gs : List GTerm}
    (hfs : nth s.ctors k = some fs) (hlen : gs.length = fs.length)
    (hargs : ∀ t (ht : t < gs.length) (hf : t < fs.length), matchesTypeCode fs[t] gs[t] = true) :
    matchesTypeCode s (.app k gs) = true := by
  cases s with
  | nat =>
    match k, hfs with
    | 0, hfs =>
      simp [TypeCode.ctors] at hfs; subst hfs
      match gs, hlen with | [], _ => rfl
    | 1, hfs =>
      simp [TypeCode.ctors] at hfs; subst hfs
      match gs, hlen with
      | [g], _ => simpa [matchesTypeCode] using hargs 0 (by simp) (by simp)
  | bool =>
    match k, hfs with
    | 0, hfs =>
      simp [TypeCode.ctors] at hfs; subst hfs
      match gs, hlen with | [], _ => rfl
    | 1, hfs =>
      simp [TypeCode.ctors] at hfs; subst hfs
      match gs, hlen with | [], _ => rfl
  | prod a b =>
    match k, hfs with
    | 0, hfs =>
      simp [TypeCode.ctors] at hfs; subst hfs
      match gs, hlen with
      | [g, g'], _ =>
        simp only [matchesTypeCode, Bool.and_eq_true]
        exact ⟨hargs 0 (by simp) (by simp), hargs 1 (by simp) (by simp)⟩

/-- `σ` gives every ID that has a type code a ground term of that type code. -/
def WellTypedValuation (Γ : TypingCtx) (σ : Valuation) : Prop :=
  ∀ i s, typeCodeOf Γ i = some s → matchesTypeCode s (σ i) = true

/-- The well-typed build gives every typed ID a term of its type code, at every fuel above the rank. -/
theorem sbuild_wellTyped (hD : D.WellScoped) (hC : Compatible Γ D) {r : ID → Nat}
    (hr : IsRank D r) (hb : ∀ i, r i ≤ D.length) :
    ∀ n i s, r (D.canon i) < n → typeCodeOf Γ i = some s → matchesTypeCode s (sbuild Γ D n i) = true
  | 0, _, _, h, _ => absurd h (Nat.not_lt_zero _)
  | n + 1, i, s, hn, hs => by
    have hsc : typeCodeOf Γ (D.canon i) = some s := by rw [typeCodeOf_canon hC]; exact hs
    simp only [sbuild]
    split
    · rename_i k a hl
      have hok : CtorOK Γ (D.canon i) k a := hC _ (lookup_mem hl)
      unfold CtorOK at hok
      rw [hsc] at hok
      obtain ⟨fs, hfs, hlen⟩ := hok
      refine matchesTypeCode_of_app hfs (by simp [hlen]) ?_
      intro t ht hf
      simp only [List.getElem_map, List.getElem_range]
      have ht' : t < a := by omega
      have hs' : D.ScopedIn (.arg t (D.canon i)) :=
        ⟨hD.keys _ (lookup_mem hl), k, a, lookup_mem hl, ht'⟩
      have h1 := (canon_scoped hD hr hb hs').2.2
      have h2 := hr.2 _ _ _ (lookup_mem hl) t ht'
      refine sbuild_wellTyped hD hC hr hb n _ fs[t] (by omega) ?_
      rw [typeCodeOf_arg, hsc]
      simpa using TypeCode.field_ctors hfs hf
    · rw [hsc]; exact matchesTypeCode_witness s

/-- **Z9. One joint, type-correct model (D28).** For a compatible well-scoped map, `smodel` is
coherent, satisfies the map, and gives every ID with a type code a ground term of that type code. -/
theorem smodel_spec (hD : D.WellScoped) (hC : Compatible Γ D) :
    Coherent (smodel Γ D) ∧ (smodel Γ D ⊨ D) ∧ WellTypedValuation Γ (smodel Γ D) := by
  obtain ⟨r₀, hr₀⟩ := hD.acyclic
  obtain ⟨r, hr, hb⟩ := exists_bounded_rank hr₀
  refine ⟨(smodel_coherent_sat hD).1, (smodel_coherent_sat hD).2, ?_⟩
  intro i s hs
  exact sbuild_wellTyped hD hC hr hb (D.length + 1) i s (by have := hb (D.canon i); omega) hs

/-- Two occurrences of one canonical class read one term: the model depends on an ID only
through its canonical ID. -/
theorem smodel_canon {x y : ID} (h : D.canon x = D.canon y) : smodel Γ D x = smodel Γ D y :=
  sbuild_canon h

end Model

/-! ## Decoding well-typed terms -/

theorem N.L.decode_of_matchesTypeCode : ∀ {g : GTerm}, matchesTypeCode .nat g = Bool.true → ∃ v, N.L.decode g = some v
  | .app 0 [], _ => ⟨0, rfl⟩
  | .app 1 [g], h => by
    obtain ⟨v, hv⟩ := N.L.decode_of_matchesTypeCode (g := g) h
    exact ⟨v + 1, by simp [N.L.decode, hv]⟩

theorem Bool.L.decode_of_matchesTypeCode : ∀ {g : GTerm}, matchesTypeCode .bool g = Bool.true →
    ∃ v, Bool.L.decode g = some v
  | .app 0 [], _ => ⟨_, rfl⟩
  | .app 1 [], _ => ⟨_, rfl⟩

/-! ## Z10 (Q17): indexed values against the raw image -/

/-- The indexed representation: ground values indexed by type code. -/
inductive IVal : TypeCode → Type where
  | zero : IVal .nat
  | succ : IVal .nat → IVal .nat
  | false : IVal .bool
  | true : IVal .bool
  | mk {a b : TypeCode} : IVal a → IVal b → IVal (.prod a b)

namespace IVal

/-- Encode into the raw syntax. -/
def encode : {s : TypeCode} → IVal s → GTerm
  | _, zero => .app 0 []
  | _, succ v => .app 1 [encode v]
  | _, false => .app 0 []
  | _, true => .app 1 []
  | _, mk a b => .app 0 [encode a, encode b]

/-- Decode the raw syntax at a type code; `none` outside the type code's image. -/
def decode : (s : TypeCode) → GTerm → Option (IVal s)
  | .nat, .app 0 [] => some zero
  | .nat, .app 1 [g] => (decode .nat g).map succ
  | .bool, .app 0 [] => some false
  | .bool, .app 1 [] => some true
  | .prod a b, .app 0 [g, h] => do pure (mk (← decode a g) (← decode b h))
  | _, _ => none

/-- **Closure.** Encoding lands in the image. -/
theorem matchesTypeCode_encode : ∀ {s : TypeCode} (v : IVal s), matchesTypeCode s v.encode = Bool.true
  | _, zero => rfl
  | _, succ v => matchesTypeCode_encode (s := .nat) v
  | _, false => rfl
  | _, true => rfl
  | _, mk a b => by simp [encode, matchesTypeCode, matchesTypeCode_encode a, matchesTypeCode_encode b]

/-- **Round trip on the indexed side.** -/
theorem decode_encode : ∀ {s : TypeCode} (v : IVal s), decode s v.encode = some v
  | _, zero => rfl
  | _, succ v => by simp [encode, decode, decode_encode v]
  | _, false => rfl
  | _, true => rfl
  | _, mk a b => by simp [encode, decode, decode_encode a, decode_encode b]

/-- **Successful decoding on the image, and the round trip on the raw side.** -/
theorem encode_decode : ∀ (s : TypeCode) (g : GTerm), matchesTypeCode s g = Bool.true →
    ∃ v, decode s g = some v ∧ v.encode = g
  | .nat, .app 0 [], _ => ⟨zero, rfl, rfl⟩
  | .nat, .app 1 [g], h => by
    obtain ⟨v, hv, he⟩ := encode_decode .nat g h
    exact ⟨succ v, by simp [decode, hv], by simp [encode, he]⟩
  | .bool, .app 0 [], _ => ⟨false, rfl, rfl⟩
  | .bool, .app 1 [], _ => ⟨true, rfl, rfl⟩
  | .prod a b, .app 0 [g, g'], h => by
    simp only [matchesTypeCode, Bool.and_eq_true] at h
    obtain ⟨v, hv, he⟩ := encode_decode a g h.1
    obtain ⟨v', hv', he'⟩ := encode_decode b g' h.2
    exact ⟨mk v v', by simp [decode, hv, hv'], by simp [encode, he, he']⟩

/-- A successful decode is an encoding. -/
theorem decode_spec : ∀ (s : TypeCode) (g : GTerm) (v : IVal s), decode s g = some v → g = v.encode
  | .nat, .app 0 [], v, h => by simp [decode] at h; subst h; rfl
  | .nat, .app 1 [g], v, h => by
    simp only [decode, Option.map_eq_some_iff] at h
    obtain ⟨w, hw, rfl⟩ := h
    simp [encode, decode_spec .nat g w hw]
  | .bool, .app 0 [], v, h => by simp [decode] at h; subst h; rfl
  | .bool, .app 1 [], v, h => by simp [decode] at h; subst h; rfl
  | .prod a b, .app 0 [g, g'], v, h => by
    simp only [decode, Option.bind_eq_bind, Option.pure_def, Option.bind_eq_some_iff,
      Option.some.injEq] at h
    obtain ⟨w, hw, w', hw', rfl⟩ := h
    simp [encode, decode_spec a g w hw, decode_spec b g' w' hw']

/-- Off the image, decoding fails. -/
theorem decode_none (s : TypeCode) (g : GTerm) (h : matchesTypeCode s g = Bool.false) : decode s g = none := by
  cases hd : decode s g with
  | none => rfl
  | some v =>
    rw [decode_spec s g v hd, matchesTypeCode_encode] at h
    cases h

end IVal

/-- The raw representation: the image of a type code. -/
abbrev RVal (s : TypeCode) := {g : GTerm // matchesTypeCode s g = Bool.true}

/-- The two representations are equivalent: the indexed value of a raw one, and back. -/
def RVal.toI {s : TypeCode} (g : RVal s) : IVal s :=
  match h : IVal.decode s g.1 with
  | some v => v
  | none => absurd h (by
      obtain ⟨v, hv, _⟩ := IVal.encode_decode s g.1 g.2
      rw [hv]; simp)

def IVal.toR {s : TypeCode} (v : IVal s) : RVal s := ⟨v.encode, IVal.matchesTypeCode_encode v⟩

theorem IVal.toR_toI {s : TypeCode} (v : IVal s) : v.toR.toI = v := by
  unfold RVal.toI
  split
  · rename_i w h; rw [show v.toR.1 = v.encode from rfl, IVal.decode_encode] at h; cases h; rfl
  · rename_i h; rw [show v.toR.1 = v.encode from rfl, IVal.decode_encode] at h; cases h

theorem RVal.toI_toR {s : TypeCode} (g : RVal s) : g.toI.toR = g := by
  obtain ⟨v, hv, he⟩ := IVal.encode_decode s g.1 g.2
  apply Subtype.ext
  unfold RVal.toI
  split
  · rename_i w h; rw [hv] at h; cases h; exact he
  · rename_i h; rw [hv] at h; cases h

/-- info: 'KicsLean.smodel_spec' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms smodel_spec

/-- info: 'KicsLean.IVal.encode_decode' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms IVal.encode_decode

/-- info: 'KicsLean.RVal.toI_toR' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms RVal.toI_toR

end KicsLean
