import Cleap.Bridge.TraceSim
library_module bridge

/-!
# Cleap.Bridge.TraceCount: a count is the number of ways to choose (steps C6.3, C6.4)

doc/TASK-C6.md K8, C6.4; doc/DESIGN.md D24, D33, Q22. For the language of
`Cleap/Source/Trace.lean` and its translation (`Cleap/Bridge/TraceTranslation.lean`):

* **The correspondence** (`toDerivation`, `toTrace`): the traces of a program for the value `v` and the
  derivations of `v` of its translation are the same, one to one, by two functions that are inverse
  to each other. The events of the trace are the decisions of the derivation, in order, each at its
  place (`events_places`).
* **The count** (`count_traces`): in the ground answers of an exhaustive search, `v` occurs as often as
  it has traces. With `traces`, which lists them, a count is read off the source alone
  (`count_tracesOf`).

Whole programs are the case of `eval_sim` with the empty environment.
-/

namespace Cleap.Trace

open KicsLean

/-! ## Whole programs -/

/-- No cell is busy. -/
abbrev Idle : Nat → Prop := fun _ => False

theorem observe_sim {P : ID → Option Nat} {lvl : Nat} {ks₀ : List Bool} {f : Nat} : ∀ {a : Ty}
    {w : Whnf} {y : Head a} {W : World} {st : State} {D : DecisionMap} {ks : List Bool},
    HeadR W f a w y → Inv P lvl ks₀ Idle W st D ks →
    Same P (fun v st' v' D' ks' => v = v' ∧ ∃ l, Inv P lvl ks₀ Idle (W ++ l) st' D' ks')
      (observe f a w st) (below a y D ks)
  | .bit, w, b, W, st, D, ks, hw, hI => by
    cases (show w = .lit b from hw)
    exact ⟨rfl, [], by rw [List.append_nil]; exact hI⟩
  | .pair a b, _, (x, y), W, st, D, ks, ⟨p, q, rfl, ⟨r, R, hr, hp⟩, ⟨r', R', hr', hq⟩⟩, hI => by
    have hB : ∀ {W : World} {r : Nat}, Busy Idle W r := fun _ h => h.elim
    show Same P _ ((force f p st).bind _) (((walk a x D ks).bind (below a)).bind _)
    rw [Walk.bind_assoc]
    refine Same.bind (force_sim (eval_sim f) hp (Nat.le_of_lt hr) hB hI) ?_
    rintro w st₁ u D₁ ks₁ ⟨l₁, hI₁, _, hw, _⟩
    refine Same.bind (observe_sim (hw.weaken (Nat.le_of_lt hr)) hI₁) ?_
    rintro v st₂ _ D₂ ks₂ ⟨rfl, l₂, hI₂⟩
    show Same P _ ((force f q st₂).bind _) (((walk b y D₂ ks₂).bind (below b)).bind _)
    rw [Walk.bind_assoc]
    refine Same.bind (force_sim (eval_sim f) (world_append (world_append hq _) _) (Nat.le_of_lt hr')
      hB hI₂) ?_
    rintro w st₃ u' D₃ ks₃ ⟨l₃, hI₃, _, hw', _⟩
    refine Same.bind (observe_sim (hw'.weaken (Nat.le_of_lt hr')) hI₃) ?_
    rintro v' st₄ _ D₄ ks₄ ⟨rfl, l₄, hI₄⟩
    refine ⟨rfl, l₁ ++ (l₂ ++ (l₃ ++ l₄)), ?_⟩
    simpa only [List.append_assoc] using hI₄

variable {a : Ty}

theorem placeOf_placed (e : Tm [] a) : Placed (placeOf e) e .nil Supply.root 0 := fun k _ _ q => by
  show (match (q ++ [k]).reverse with
    | [] => none
    | k :: rest => e.place .nil 0 k rest) = _
  rw [List.reverse_append]
  rfl

/-- The program `e` at the level `lvl`, as the search gets it. -/
abbrev target (e : Tm [] a) (lvl : Nat) : L a := program kics e lvl Supply.root

/-- **The run of a program and the reading of its translation**: the same value, the same
alternatives left, and the same events; or both wait for an alternative at the same place. -/
theorem run_sim (e : Tm [] a) (lvl : Nat) (ks : List Bool) :
    Same (placeOf e)
      (fun v st v' D ks' => v = v' ∧ ∃ W, Inv (placeOf e) lvl ks Idle W st D ks')
      (run e ks) (whole a (target e lvl) [] ks) := by
  have hI : Inv (placeOf e) lvl ks Idle [] (State.start ks) [] ks :=
    ⟨rfl, rfl, rfl, rfl, List.nodup_nil, fun _ _ h => (nomatch h), fun _ _ _ h => (nomatch h)⟩
  refine Same.bind (eval_sim _ e (Nat.le_refl _) .nil (placeOf_placed e) (fun _ h => h.elim) hI
    ⟨fun _ _ => rfl, fun _ _ _ h => (nomatch h)⟩) ?_
  rintro w st y D ks' ⟨l, hI', _, hw, _⟩
  exact (observe_sim hw hI').imp fun _ _ _ _ _ ⟨h, l', h'⟩ => ⟨h, _, h'⟩

/-- **A run has no error.** -/
theorem run_not_stuck (e : Tm [] a) (ks : List Bool) : run e ks ≠ .stuck := fun h => by
  have := run_sim e 0 ks
  rw [h] at this
  exact this

theorem target_not_bad (e : Tm [] a) (lvl : Nat) (ks : List Bool) :
    whole a (target e lvl) [] ks ≠ .bad := (run_sim e lvl ks).not_bad

/-- A list of alternatives is a trace of `v` when the translation's reading uses it up with `v`. -/
theorem valid_iff (e : Tm [] a) (lvl : Nat) (v : Val a) (ks : List Bool) :
    Valid e v ks ↔ ∃ D, whole a (target e lvl) [] ks = .ok v D [] := by
  have h := run_sim e lvl ks
  constructor
  · rintro ⟨s, hs, hi⟩
    rw [hs] at h
    cases hw : whole a (target e lvl) [] ks with
    | ok v' D ks' =>
      rw [hw] at h
      obtain ⟨rfl, W, hI⟩ := h
      exact ⟨D, by rw [← hI.input, hi]⟩
    | need i => rw [hw] at h; exact h.elim
    | bad => rw [hw] at h; exact h.elim
  · rintro ⟨D, hw⟩
    rw [hw] at h
    cases hs : run e ks with
    | ok v' s =>
      rw [hs] at h
      obtain ⟨rfl, W, hI⟩ := h
      exact ⟨s, hs, hI.input⟩
    | need i => rw [hs] at h; exact h.elim
    | stuck => rw [hs] at h; exact h.elim

/-- What a reading leaves in the map is what it used up, with the places. -/
theorem whole_map {e : Tm [] a} {lvl : Nat} {v : Val a} {ks : List Bool} {D : DecisionMap}
    (h : whole a (target e lvl) [] ks = .ok v D []) :
    altsOf D = ks ∧ (events e ks).map eventView = (D.map (decisionView (placeOf e))).reverse := by
  have hs := run_sim e lvl ks
  rw [h] at hs
  cases hr : run e ks with
  | ok v' s =>
    rw [hr] at hs
    obtain ⟨rfl, W, hI⟩ := hs
    refine ⟨((List.append_nil _).symm.trans hI.used.symm), ?_⟩
    rw [events, hr]
    dsimp only
    rw [List.map_reverse, hI.log]
  | need i => rw [hr] at hs; exact hs.elim
  | stuck => rw [hr] at hs; exact hs.elim

/-! ## The correspondence (K8) -/

/-- The map that a reading leaves. -/
def Walk.map {α : Type} : Walk α → DecisionMap
  | .ok _ D _ => D
  | .need _ => []
  | .bad => []

/-- **From a trace to a derivation**, as data: read the translation with the trace's alternatives. -/
def derivationAt (e : Tm [] a) (lvl : Nat) (v : Val a) (ks : List Bool) : Answer (L a) :=
  ⟨emb a v, (whole a (target e lvl) [] ks).map⟩

theorem derivationOf_iff (e : Tm [] a) (lvl : Nat) (v : Val a) (t : Answer (L a)) :
    DerivationOf (target e lvl) v t ↔
      t.value = emb a v ∧ whole a (target e lvl) [] (altsOf t.map) = .ok v t.map [] := by
  unfold DerivationOf
  rw [derivation_iff (target_not_bad e lvl)]
  constructor
  · rintro ⟨⟨w, hw, h⟩, hr⟩
    rw [hw, read_emb] at hr
    cases hr
    exact ⟨hw, h⟩
  · rintro ⟨hw, h⟩
    exact ⟨⟨v, hw, h⟩, by rw [hw, read_emb]⟩

theorem derivationAt_spec {e : Tm [] a} {v : Val a} {ks : List Bool} (h : Valid e v ks) (lvl : Nat) :
    DerivationOf (target e lvl) v (derivationAt e lvl v ks) ∧
      altsOf (derivationAt e lvl v ks).map = ks := by
  obtain ⟨D, hD⟩ := (valid_iff e lvl v ks).mp h
  have hm : (derivationAt e lvl v ks).map = D := by rw [derivationAt, hD]; rfl
  have ha := (whole_map hD).1
  refine ⟨(derivationOf_iff e lvl v _).mpr ⟨rfl, ?_⟩, by rw [hm, ha]⟩
  rw [hm, ha, hD]

theorem altsOf_spec {e : Tm [] a} {lvl : Nat} {v : Val a} {t : Answer (L a)}
    (h : DerivationOf (target e lvl) v t) :
    Valid e v (altsOf t.map) ∧ derivationAt e lvl v (altsOf t.map) = t := by
  obtain ⟨hv, hw⟩ := (derivationOf_iff e lvl v t).mp h
  refine ⟨(valid_iff e lvl v _).mpr ⟨_, hw⟩, ?_⟩
  rw [derivationAt, hw, ← hv]
  rfl

/-- **The trace's derivation.** -/
def toDerivation (e : Tm [] a) (lvl : Nat) (v : Val a) (ks : { ks // Valid e v ks }) :
    { t : Answer (L a) // DerivationOf (target e lvl) v t } :=
  ⟨derivationAt e lvl v ks.1, (derivationAt_spec ks.2 lvl).1⟩

/-- **The derivation's trace**: its alternatives, in order. -/
def toTrace (e : Tm [] a) (lvl : Nat) (v : Val a)
    (t : { t : Answer (L a) // DerivationOf (target e lvl) v t }) : { ks // Valid e v ks } :=
  ⟨altsOf t.1.map, (altsOf_spec t.2).1⟩

/-- **One to one**, from the source. -/
theorem toTrace_toDerivation (e : Tm [] a) (lvl : Nat) (v : Val a) (ks : { ks // Valid e v ks }) :
    toTrace e lvl v (toDerivation e lvl v ks) = ks := Subtype.ext (derivationAt_spec ks.2 lvl).2

/-- **One to one**, from the target. -/
theorem toDerivation_toTrace (e : Tm [] a) (lvl : Nat) (v : Val a)
    (t : { t : Answer (L a) // DerivationOf (target e lvl) v t }) :
    toDerivation e lvl v (toTrace e lvl v t) = t := Subtype.ext (altsOf_spec t.2).2

/-- **The places are kept**: the events of a trace are the decisions of its derivation, in order, with
the place in the source that `placeOf` gives to each identity. -/
theorem events_places {e : Tm [] a} {v : Val a} {ks : List Bool} (h : Valid e v ks) (lvl : Nat) :
    (events e ks).map eventView =
      ((derivationAt e lvl v ks).map.map (decisionView (placeOf e))).reverse := by
  obtain ⟨D, hD⟩ := (valid_iff e lvl v ks).mp h
  rw [show (derivationAt e lvl v ks).map = D by rw [derivationAt, hD]; rfl]
  exact (whole_map hD).2

/-- **Different events, different identities**: no identity is decided twice in a derivation, so its
decisions are as many as the events. -/
theorem derivationAt_distinct {e : Tm [] a} {v : Val a} {ks : List Bool} (h : Valid e v ks)
    (lvl : Nat) : ((derivationAt e lvl v ks).map.map Prod.fst).Nodup :=
  (derivationAt_spec h lvl).1.1.nodup

/-! ## The count (C6.4) -/

/-- The derivations of the traces in a list that has each trace of `v` once. -/
theorem enumerates_traces (e : Tm [] a) (lvl : Nat) (v : Val a) {l : List (List Bool)}
    (hl : l.Nodup) (hm : ∀ ks, ks ∈ l ↔ Valid e v ks) :
    Enumerates (DerivationOf (target e lvl) v) (l.map (derivationAt e lvl v)) := by
  constructor
  · rw [List.map_map]
    refine List.pairwise_map.mpr (List.Pairwise.imp_of_mem ?_ hl)
    intro ks ks' h h' hne heq
    apply hne
    rw [← (derivationAt_spec ((hm ks).mp h) lvl).2, ← (derivationAt_spec ((hm ks').mp h') lvl).2]
    exact congrArg altsOf heq
  · intro t
    rw [List.mem_map]
    constructor
    · rintro ⟨ks, h, rfl⟩
      exact (derivationAt_spec ((hm ks).mp h) lvl).1
    · intro h
      obtain ⟨hv, ht⟩ := altsOf_spec h
      exact ⟨_, (hm _).mpr hv, ht⟩

/-- **C6.4. A count is the number of ways to choose.** In the ground answers of an exhaustive search of
the translated program, the value `v` occurs as often as the program has traces of `v`. -/
theorem count_traces (e : Tm [] a) {k budget : Nat} {vs : List (Val a)}
    (h : groundAnswers (refining e) k budget = some vs) (v : Val a) {l : List (List Bool)}
    (hl : l.Nodup) (hm : ∀ ks, ks ∈ l ↔ Valid e v ks) : vs.count v = l.length :=
  (groundAnswers_count_derivations (refining e) (Nat.le_refl k) h v
    (enumerates_traces e k v hl hm)).trans (List.length_map _)

/-- **The count from the source alone**: from the list of traces that the evaluator makes. -/
theorem count_tracesOf (e : Tm [] a) {k budget d : Nat} {vs : List (Val a)} {l : List (Traced a)}
    (h : groundAnswers (refining e) k budget = some vs) (hl : traces e d = some l) (v : Val a) :
    vs.count v = (tracesOf v l).length :=
  count_traces e h v (tracesOf_nodup hl v) (tracesOf_mem hl v)

/-- How many traces of `v` a program has; `none` when one is longer than `d`. -/
def howMany (e : Tm [] a) (d : Nat) (v : Val a) : Option Nat :=
  match traces e d with
  | some l => some (tracesOf v l).length
  | none => none

/-- A count as a number that the source gives. -/
theorem count_howMany {e : Tm [] a} {k budget d n : Nat} {vs : List (Val a)}
    (h : groundAnswers (refining e) k budget = some vs) {v : Val a} (hn : howMany e d v = some n) :
    vs.count v = n := by
  unfold howMany at hn
  split at hn
  · rename_i l hl
    exact (count_tracesOf e h hl v).trans (Option.some.inj hn)
  · cases hn

/-- **All answers**: as many as there are traces. -/
theorem length_traces (e : Tm [] a) {k budget d : Nat} {vs : List (Val a)} {l : List (Traced a)}
    (h : groundAnswers (refining e) k budget = some vs) (hl : traces e d = some l) :
    vs.length = l.length := by
  have hE : Enumerates (HasDerivation (target e k)) (l.map fun x => derivationAt e k x.2 x.1) := by
    constructor
    · rw [List.map_map]
      refine List.pairwise_map.mpr (List.Pairwise.imp_of_mem ?_ (List.pairwise_map.mp (traces_nodup hl)))
      intro x y hx hy hne heq
      apply hne
      rw [← (derivationAt_spec ((traces_mem hl x).mp hx) k).2,
        ← (derivationAt_spec ((traces_mem hl y).mp hy) k).2]
      exact congrArg altsOf heq
    · intro t
      rw [List.mem_map]
      constructor
      · rintro ⟨x, hx, rfl⟩
        exact (derivationAt_spec ((traces_mem hl x).mp hx) k).1.1
      · intro ht
        obtain ⟨v, hv, _⟩ := (derivation_iff (target_not_bad e k) t).mp ht
        obtain ⟨hV, he⟩ := altsOf_spec (v := v) ⟨ht, by rw [hv, read_emb]⟩
        exact ⟨(_, v), (traces_mem hl (_, v)).mpr hV, he⟩
  exact (groundAnswers_length_derivations (refining e) (Nat.le_refl k) h hE).trans (List.length_map _)

/-! ## Axioms (pinned) -/

/-- info: 'Cleap.Trace.derivationAt' does not depend on any axioms -/
#guard_msgs in #print axioms derivationAt
/-- info: 'Cleap.Trace.altsOf' does not depend on any axioms -/
#guard_msgs in #print axioms altsOf
/-- info: 'Cleap.Trace.eval_sim' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms eval_sim
/-- info: 'Cleap.Trace.toDerivation_toTrace' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms toDerivation_toTrace
/-- info: 'Cleap.Trace.count_tracesOf' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms count_tracesOf

end Cleap.Trace
