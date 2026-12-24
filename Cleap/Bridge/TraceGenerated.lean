import Cleap.Bridge.TraceReader
import Cleap.Std.Bool
import Cleap.Std.Prod
library_module bridge

/-!
# Cleap.Bridge.TraceGenerated: the count of a generated program, from a source's traces (step REP1.2)

doc/TASK-REP1.md REP1.2; doc/DESIGN.md D24, D33, Q22. Step C6 counts the answers of its own translation,
in the runtime's types `Pair.L` and `KicsLean.Bool.L`. A generated program is written with the product's
owner and the derived bits, whose probes are other functions. This module carries the count over to such
a program, given one fact about it:

* `Follows o t e lvl`: at every map that the search of `t` reaches, the probe of `t` and the probe of
  the reference translation of `e` ask for the same identity with the same alternatives, or both fail,
  or both are cut, or both give the same value. It speaks of the real `Normalize` instances and of
  no trace.

From it, for the answers of `t` itself (`Derives`, which is `HasDerivation` with the two bits read):

* `generatedReading`: the answers of `v` are the traces of `v`, one to one, by reading `t`'s own
  decisions in the order in which they were made;
* `toReference_eq_compare`, `any_route`: a map to the reference that keeps the trace is the one there is,
  and it keeps the decisions;
* `generated_places`: each decision is at the place of the source's event;
* `count_generated`, `length_generated`, `generated_ground`: the counts of an actual round.

**What a client supplies** is `Follows`. The lemmas for pairs, choices and literals (`InStep.pair`,
`InStep.choice2`, `InStep.lit`) hold at every map; the clients are in `Cleap/Tests/GeneratedTrace.lean`.
The term `e` is given by hand: that it is the program that was written isn't shown here.
-/

namespace Cleap.Trace

open KicsLean

/-! ## Two probes that ask the same -/

/-- **The outcomes of two probes in step**: the same demand, the same end, or values related by `R`. -/
inductive InStep {α β : Type} (R : α → β → Prop) : Probe α → Probe β → Prop
  | value {x : α} {y : β} (h : R x y) : InStep R (.value x) (.value y)
  | fail : InStep R .fail .fail
  | cut : InStep R .cut .cut
  | need (i : ID) (ars : List Nat) : InStep R (.need i ars) (.need i ars)
  | assume (i : ID) (D : DecisionMap) : InStep R (.assume i D) (.assume i D)

namespace InStep

variable {α β : Type} {R : α → β → Prop}

theorem children {D : DecisionMap} {p : Probe α} {q : Probe β} (h : InStep R p q) :
    KicsLean.children D p = KicsLean.children D q := by cases h <;> rfl

theorem of_value {p : Probe α} {q : Probe β} (h : InStep R p q) {x : α} (hp : p = .value x) :
    ∃ y, q = .value y ∧ R x y := by
  cases h with
  | value h => cases hp; exact ⟨_, rfl, h⟩
  | _ => cases hp

theorem to_value {p : Probe α} {q : Probe β} (h : InStep R p q) {y : β} (hq : q = .value y) :
    ∃ x, p = .value x ∧ R x y := by
  cases h with
  | value h => cases hq; exact ⟨_, rfl, h⟩
  | _ => cases hq

end InStep

section Tree

variable {α β : Type} [Normalize α] [Normalize β] {R : α → β → Prop} {t : α} {t' : β}

theorem flatMap_congr_mem {γ δ : Type} {f g : γ → List δ} : ∀ {l : List γ}, (∀ x ∈ l, f x = g x) →
    l.flatMap f = l.flatMap g
  | [], _ => rfl
  | x :: l, h => by
    rw [List.flatMap_cons, List.flatMap_cons, h x List.mem_cons_self,
      flatMap_congr_mem fun y hy => h y (List.mem_cons_of_mem _ hy)]

/-- Two programs in step at every map that the search of the first reaches. -/
def StepsWith (R : α → β → Prop) (t : α) (t' : β) : Prop :=
  ∀ d, ∀ D ∈ levels t d, InStep R (Normalize.probe D t) (Normalize.probe D t')

/-- **Their search trees have the same nodes.** -/
theorem StepsWith.levels (h : StepsWith R t t') : ∀ d, KicsLean.levels t d = KicsLean.levels t' d
  | 0 => rfl
  | d + 1 => (flatMap_congr_mem fun D hD => (h d D hD).children).trans
    (congrArg (List.flatMap (kids t')) (StepsWith.levels h d))

/-- **An answer of the first is one of the second**, with the same decisions. -/
theorem StepsWith.derivation (h : StepsWith R t t') {x : α} {D : DecisionMap}
    (hx : HasDerivation t ⟨x, D⟩) : ∃ y, R x y ∧ HasDerivation t' ⟨y, D⟩ := by
  obtain ⟨d, hD, hp⟩ := hx
  obtain ⟨y, hq, hR⟩ := (h d D hD).of_value hp
  exact ⟨y, hR, d, h.levels d ▸ hD, hq⟩

/-- **And no answer of the second is lost.** -/
theorem StepsWith.derivation_back (h : StepsWith R t t') {y : β} {D : DecisionMap}
    (hy : HasDerivation t' ⟨y, D⟩) : ∃ x, R x y ∧ HasDerivation t ⟨x, D⟩ := by
  obtain ⟨d, hD, hq⟩ := hy
  have hD : D ∈ KicsLean.levels t d := h.levels d ▸ hD
  obtain ⟨x, hp, hR⟩ := (h d D hD).to_value hq
  exact ⟨x, hR, d, hD, hp⟩

end Tree

/-! ## Finished values of a generated type -/

/-- **How values are written and read in the lifted type `α`.** Data, passed by name. -/
structure Outputs (α : Type) (a : Ty) where
  lit : Val a → α
  read : α → Option (Val a)
  read_lit : ∀ v, read (lit v) = some v

namespace Outputs

/-- The derived bits. -/
def bit : Outputs _root_.Bool.L .bit where
  lit := fun
    | false => .false
    | true => .true
  read := fun
    | .false => some false
    | .true => some true
    | _ => none
  read_lit := fun
    | false => rfl
    | true => rfl

/-- The product's owner, over two such types. -/
def pair {α β : Type} {a b : Ty} (o : Outputs α a) (o' : Outputs β b) :
    Outputs (Prod.L α β) (.pair a b) where
  lit v := .mk (o.lit v.1) (o'.lit v.2)
  read := fun
    | .mk x y => match o.read x, o'.read y with
      | some v, some w => some (v, w)
      | _, _ => none
    | _ => none
  read_lit v := by dsimp only; rw [o.read_lit, o'.read_lit]; rfl

/-- **The two readers agree with the owners' semantics**: under every valuation a written value means the
value. -/
theorem sem_bit (σ : Valuation) (v : Bool) : Semantics.sem σ (bit.lit v) = .value v := by
  cases v <;> rfl

theorem sem_pair_bits (σ : Valuation) (v : Bool × Bool) :
    Semantics.sem σ ((pair bit bit).lit v) = .value v := by
  obtain ⟨v, w⟩ := v
  cases v <;> cases w <;> rfl

end Outputs

/-- The same finished value, in the generated type and in the reference's. -/
def SameValue {α : Type} {a : Ty} (o : Outputs α a) (x : α) (y : L a) : Prop :=
  ∃ v, x = o.lit v ∧ y = emb a v

/-- **What a client proves of its program** `t`: it asks what the reference translation of `e` asks. -/
def Follows {α : Type} [Normalize α] {a : Ty} (o : Outputs α a) (t : α) (e : Tm [] a) (lvl : Nat) : Prop :=
  StepsWith (SameValue o) t (target e lvl)

/-! ### In step, by the shape of the program, at every map -/

namespace InStep

variable {D : DecisionMap}

/-- A literal bit. -/
theorem lit (b : Bool) :
    InStep (SameValue .bit) (Normalize.probe D (Outputs.bit.lit b)) (Normalize.probe D (kics.lit b : L .bit)) := by
  cases b
  · exact .value ⟨false, rfl, rfl⟩
  · exact .value ⟨true, rfl, rfl⟩

theorem probe_choice (i : ID) (ars : List Nat) (alts : Nat → KicsLean.Bool.L) :
    KicsLean.Bool.L.probe D (.choice i ars alts) =
      match D.lookup (D.canon i) with
      | none => .need (D.canon i) ars
      | some d => match d.pick ars with
        | some k => KicsLean.Bool.L.probe D (alts k)
        | none => .fail := by rw [KicsLean.Bool.L.probe]; rfl

/-- A choice between two bits, whatever relates their values. -/
theorem choice_bits {R : _root_.Bool.L → KicsLean.Bool.L → Prop} (i : ID) {f : Nat → _root_.Bool.L}
    {g : Nat → KicsLean.Bool.L}
    (h : ∀ k, InStep R (Normalize.probe D (f k)) (KicsLean.Bool.L.probe D (g k))) :
    InStep R (Normalize.probe D (_root_.Bool.L.choice i [0, 0] f))
      (KicsLean.Bool.L.probe D (.choice i [0, 0] g)) := by
  show InStep R ((KicsLean.Bool.L.probe D (.choice i [0, 0] _)).map _) _
  rw [probe_choice, probe_choice]
  cases D.lookup (D.canon i) with
  | none => exact .need _ _
  | some d =>
    dsimp only
    cases d.pick [0, 0] with
    | none => exact .fail
    | some k => exact h k

/-- **A choice between two bits**, as the generator writes it and as the reference does. -/
theorem choice2 (i : ID) {x y : Unit → _root_.Bool.L} {x' y' : Unit → L .bit}
    (hx : InStep (SameValue .bit) (Normalize.probe D (x ())) (Normalize.probe D (x' ())))
    (hy : InStep (SameValue .bit) (Normalize.probe D (y ())) (Normalize.probe D (y' ()))) :
    InStep (SameValue .bit) (Normalize.probe D (Cleap.choice2 i x y))
      (Normalize.probe D (kics.choice2 (a := .bit) i x' y')) :=
  choice_bits i fun
    | 0 => hx
    | 1 => hy
    | _ + 2 => .fail

/-- **A pair**: the product owner's probe against the reference pair's. The second component is asked at
the same map, and only when the first is finished. -/
theorem pair {α β : Type} [NonDet α] [Normalize α] [NonDet β] [Normalize β] {a b : Ty}
    {o : Outputs α a} {o' : Outputs β b} {x : α} {y : β} {x' : L a} {y' : L b}
    (hx : InStep (SameValue o) (Normalize.probe D x) (Normalize.probe D x'))
    (hy : InStep (SameValue o') (Normalize.probe D y) (Normalize.probe D y')) :
    InStep (SameValue (o.pair o')) (Normalize.probe D (Prod.L.mk x y))
      (Normalize.probe D (kics.pair x' y')) := by
  show InStep _ (Prod.L.probe D (.mk x y))
    (Probe.seq2 Pair.L.mk (Normalize.probe D x') (Normalize.probe D y'))
  rw [Cleap.Std.ProdStep.probe_mk]
  generalize Normalize.probe D x = p at hx
  generalize Normalize.probe D y = q at hy
  generalize Normalize.probe D x' = p' at hx
  generalize Normalize.probe D y' = q' at hy
  cases hx with
  | value h =>
    obtain ⟨v, rfl, rfl⟩ := h
    cases hy with
    | value h =>
      obtain ⟨w, rfl, rfl⟩ := h
      exact .value ⟨(v, w), rfl, rfl⟩
    | fail => exact .fail
    | cut => exact .cut
    | need => exact .need _ _
    | assume => exact .assume _ _
  | fail => exact .fail
  | cut => exact .cut
  | need => exact .need _ _
  | assume => exact .assume _ _

end InStep

/-! ## The answers of the generated program, read as traces -/

section Client

variable {α : Type} [Normalize α] {a : Ty}

/-- **An answer of `t` with the value `v`**: a derivation, for `t`'s own probe, whose value reads as `v`.
No source and no reference occurs here. -/
def Derives (o : Outputs α a) (t : α) (v : Val a) (x : Answer α) : Prop :=
  HasDerivation t x ∧ o.read x.value = some v

variable {o : Outputs α a} {t : α} {e : Tm [] a} {lvl : Nat}

/-- **Every answer is finished**: its value is one of the source's values, written out. -/
theorem Follows.finished (h : Follows o t e lvl) {x : Answer α} (hx : HasDerivation t x) :
    ∃ v, x.value = o.lit v ∧ DerivationOf (target e lvl) v ⟨emb a v, x.map⟩ := by
  obtain ⟨y, ⟨v, hv, rfl⟩, hy⟩ := StepsWith.derivation h hx
  exact ⟨v, hv, hy, read_emb a v⟩

theorem Follows.to_reference (h : Follows o t e lvl) {v : Val a} {x : Answer α} (hx : Derives o t v x) :
    x.value = o.lit v ∧ DerivationOf (target e lvl) v ⟨emb a v, x.map⟩ := by
  obtain ⟨w, hw, hd⟩ := h.finished hx.1
  have := hx.2
  rw [hw, o.read_lit] at this
  cases this
  exact ⟨hw, hd⟩

theorem Follows.of_reference (h : Follows o t e lvl) {v : Val a} {y : Answer (L a)}
    (hy : DerivationOf (target e lvl) v y) : Derives o t v ⟨o.lit v, y.map⟩ := by
  obtain ⟨x, ⟨w, rfl, hw⟩, hx⟩ := StepsWith.derivation_back h hy.1
  have := hy.2
  rw [hw, read_emb] at this
  cases this
  exact ⟨hx, o.read_lit _⟩

/-- **The answers of `v` are the traces of `v`.** An answer is read by its own decisions, oldest first;
the reference is used to show that this is a trace, and to build. -/
def generatedReading (h : Follows o t e lvl) (v : Val a) :
    Reading { x : Answer α // Derives o t v x } { ks // Valid e v ks } where
  read x := ⟨altsOf x.1.map, (altsOf_spec (h.to_reference x.2).2).1⟩
  build ks := ⟨⟨o.lit v, (derivationAt e lvl v ks.1).map⟩, h.of_reference (derivationAt_spec ks.2 lvl).1⟩
  read_build ks := Subtype.ext (derivationAt_spec ks.2 lvl).2
  build_read x := by
    obtain ⟨hv, hd⟩ := h.to_reference x.2
    refine Subtype.ext ?_
    show (⟨o.lit v, (derivationAt e lvl v (altsOf x.1.map)).map⟩ : Answer α) = x.1
    rw [(altsOf_spec hd).2, ← hv]

/-! ### The comparison with the reference -/

/-- The direct route to the reference: write the value in the other type and keep the decisions. -/
def toReference (h : Follows o t e lvl) (v : Val a) (x : { x : Answer α // Derives o t v x }) :
    { y : Answer (L a) // DerivationOf (target e lvl) v y } :=
  ⟨⟨emb a v, x.1.map⟩, (h.to_reference x.2).2⟩

/-- **It is the comparison through the traces**, since it keeps them. -/
theorem toReference_eq_compare (h : Follows o t e lvl) (v : Val a)
    (x : { x : Answer α // Derives o t v x }) :
    toReference h v x = (generatedReading h v).compare (traceReading e lvl v) x :=
  (generatedReading h v).compare_unique (traceReading e lvl v) (fun _ => rfl) x

/-- **Any other route that keeps the trace is this one**, so it keeps every decision, identities
included. -/
theorem any_route (h : Follows o t e lvl) (v : Val a)
    {g : { x : Answer α // Derives o t v x } → { y : Answer (L a) // DerivationOf (target e lvl) v y }}
    (hg : ∀ x, altsOf (g x).1.map = altsOf x.1.map) (x : { x : Answer α // Derives o t v x }) :
    g x = toReference h v x ∧ (g x).1.map = x.1.map := by
  have : g x = toReference h v x :=
    (traceReading e lvl v).agree (f := g) (g := toReference h v) (fun x => Subtype.ext (hg x)) x
  exact ⟨this, by rw [this]; rfl⟩

/-- **The places.** The source's events are the decisions of the generated answer, in order, each at the
place that the source gives to its identity. The map has the newest decision first. -/
theorem generated_places (h : Follows o t e lvl) {v : Val a} {x : Answer α} (hx : Derives o t v x) :
    (events e (altsOf x.map)).map eventView = (x.map.map (decisionView (placeOf e))).reverse := by
  obtain ⟨hV, he⟩ := altsOf_spec (h.to_reference hx).2
  have := events_places hV lvl
  rwa [he] at this

/-! ### The counts of a round -/

theorem enumerates_generated (h : Follows o t e lvl) (v : Val a) {l : List (List Bool)} (hl : l.Nodup)
    (hm : ∀ ks, ks ∈ l ↔ Valid e v ks) :
    Enumerates (Derives o t v) (l.map fun ks => ⟨o.lit v, (derivationAt e lvl v ks).map⟩) := by
  have hr := enumerates_traces e lvl v hl hm
  constructor
  · have := hr.distinct
    rw [List.map_map] at this ⊢
    exact this
  · intro x
    rw [List.mem_map]
    constructor
    · rintro ⟨ks, hk, rfl⟩
      exact h.of_reference (derivationAt_spec ((hm ks).mp hk) lvl).1
    · intro hx
      have r := (generatedReading h v).build_read ⟨x, hx⟩
      exact ⟨altsOf x.map, (hm _).mpr ((generatedReading h v).read ⟨x, hx⟩).2, congrArg Subtype.val r⟩

/-- The values of a list of answers, in order; an answer that isn't finished has none. -/
def valuesOf (o : Outputs α a) (xs : List (Answer α)) : List (Val a) := xs.filterMap fun x => o.read x.value

omit [Normalize α] in
theorem count_valuesOf (o : Outputs α a) (v : Val a) : ∀ xs : List (Answer α),
    (valuesOf o xs).count v = (xs.filter fun x => decide (o.read x.value = some v)).length
  | [] => rfl
  | x :: xs => by
    have ih := count_valuesOf o v xs
    unfold valuesOf at ih ⊢
    rw [List.filterMap_cons, List.filter_cons]
    cases hx : o.read x.value with
    | none =>
      dsimp only
      rw [ih, ite_eq_right (by simp only [reduceCtorEq, decide_false, Bool.false_eq_true, not_false_eq_true])]
    | some w =>
      dsimp only
      rcases Decidable.em (w = v) with rfl | hw
      · rw [List.count_cons_self, ih, ite_eq_left (decide_eq_true rfl), List.length_cons]
      · rw [List.count_cons_of_ne hw, ih,
          ite_eq_right (fun hc => hw (Option.some.inj (of_decide_eq_true hc)))]

section Round

variable {P : Program α} {n budget d : Nat}

/-- **Every answer of a round is finished**, at any budget. -/
theorem generated_ground (h : Follows o (P n Supply.root) e lvl) :
    ∀ x ∈ (searchAt P n budget).answers, (o.read x.value).isSome = true := fun x hx => by
  obtain ⟨v, hv, _⟩ := h.finished (searchAt_derives P n budget x hx)
  rw [hv, o.read_lit]
  rfl

/-- **The count of a generated program**: in a round whose node budget sufficed, `v` occurs as often as
the source has traces of `v`. -/
theorem count_generated [OpenSteps α] (h : Follows o (P n Supply.root) e lvl)
    (hb : (searchAt P n budget).flags.budgetCut = false) {v : Val a} {k : Nat}
    (hk : howMany e d v = some k) : (valuesOf o (searchAt P n budget).answers).count v = k := by
  unfold howMany at hk
  split at hk
  · rename_i l hl
    cases hk
    have hs := (searchAt_enumerates P n budget hb).filter fun x => decide (o.read x.value = some v)
    have hs : Enumerates (Derives o (P n Supply.root) v) _ :=
      ⟨hs.distinct, fun x => (hs.mem_iff x).trans (and_congr_right fun _ => decide_eq_true_iff)⟩
    rw [count_valuesOf, hs.length_eq (enumerates_generated h v (tracesOf_nodup hl v) (tracesOf_mem hl v)),
      List.length_map]
  · cases hk

/-- **All answers**: as many as there are traces. -/
theorem length_generated [OpenSteps α] (h : Follows o (P n Supply.root) e lvl)
    (hb : (searchAt P n budget).flags.budgetCut = false) {l : List (Traced a)} (hl : traces e d = some l) :
    (searchAt P n budget).answers.length = l.length := by
  have hE : Enumerates (HasDerivation (P n Supply.root))
      (l.map fun x => ⟨o.lit x.2, (derivationAt e lvl x.2 x.1).map⟩) := by
    constructor
    · rw [List.map_map]
      refine List.pairwise_map.mpr (List.Pairwise.imp_of_mem ?_ (List.pairwise_map.mp (traces_nodup hl)))
      intro x y hx hy hne heq
      apply hne
      rw [← (derivationAt_spec ((traces_mem hl x).mp hx) lvl).2,
        ← (derivationAt_spec ((traces_mem hl y).mp hy) lvl).2]
      exact congrArg altsOf heq
    · intro x
      rw [List.mem_map]
      constructor
      · rintro ⟨y, hy, rfl⟩
        exact (h.of_reference (derivationAt_spec ((traces_mem hl y).mp hy) lvl).1).1
      · intro hx
        obtain ⟨v, hv, _⟩ := h.finished hx
        have hD : Derives o (P n Supply.root) v x := ⟨hx, by rw [hv, o.read_lit]⟩
        exact ⟨(_, v), (traces_mem hl (_, v)).mpr ((generatedReading h v).read ⟨x, hD⟩).2,
          congrArg Subtype.val ((generatedReading h v).build_read ⟨x, hD⟩)⟩
  exact ((searchAt_enumerates P n budget hb).length_eq hE).trans (List.length_map _)

end Round

end Client

/-! ## Axioms (pinned) -/

/-- info: 'Cleap.Trace.generatedReading' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms generatedReading
/-- info: 'Cleap.Trace.any_route' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms any_route
/-- info: 'Cleap.Trace.generated_places' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms generated_places
/-- info: 'Cleap.Trace.count_generated' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms count_generated
/-- info: 'Cleap.Trace.InStep.pair' does not depend on any axioms -/
#guard_msgs in #print axioms InStep.pair

end Cleap.Trace
