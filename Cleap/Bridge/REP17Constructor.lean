import Cleap.Bridge.REP6Match
import Cleap.Bridge.REP9Basis
library_module bridge

/-!
# Cleap.Bridge.REP17Constructor: a generated `match` that uses neither field (step REP17)

doc/TASK-LEAN-PARALLEL-501.md, REP17; doc/DESIGN.md D24, D33, Q22. For `match e with | (_, _) => false` the generator
writes a function that still takes the pair apart. This module says what such a program observes, and that it is the
constructor test `STm.seen` of step REP9.

* **At one map**: `seen_step`. The program and the reference's constructor test are in step at `D` if the two pairs
  expose their constructors in step there. The fields are in no relation. `seen_step_iff`: for a known pair this premise
  is exact.
* **At the maps of a search**: `SeenFollows t e n`, the counterpart of `Follows` for this one observer. It isn't
  `Follows` for a term: no term of step C6 is the constructor test (`seen_not_definable`).
* **Along a list of alternatives**: `trail` runs a lifted program through its own probe, one map after another, and
  `report P` names its decisions by a table `P` that the caller supplies. `Covers P e n` says that the table is right for
  the choices that the constructor meets, and says nothing of the others.
* **The bridge** (`SeenFollows.report_eq`): the report is the outcome of REP9's program `seen e`: value, events with their
  places, alternatives left, or the place where it waits. `covers_iff`: the premise on the table is exact.
* **`seen_iff`**: two generated programs have equal reports iff the two sources agree in the constructor test. That is one
  of the five tests of `five_iff`; `five_with_report` puts it there. The other four aren't treated here.
-/

namespace Cleap.Trace.Constructor

open KicsLean
open Cleap.Trace.Demand Cleap.Trace.Obs Cleap.Trace.Seen

/-- **The five equations of a `match` that returns `false` and uses neither field**, for a known pair. -/
abbrev Tests {α β : Type} [NonDet α] [NonDet β] (m : Prod.L α β → _root_.Bool.L) : Prop := Reads (fun _ _ => .false) m

/-- The reference translation of a pair, with its type written out. -/
abbrev refPair {a b : Ty} (e : Tm [] (.pair a b)) (n : Nat) : Pair.L (L a) (L b) := target e n

/-- The reference's constructor test on the translation of `e`. -/
abbrev seenTarget {a b : Ty} (e : Tm [] (.pair a b)) (n : Nat) : L .bit := seenRef (refPair e n)

/-- The same as a program, for a round. -/
def seenProgram {a b : Ty} (e : Tm [] (.pair a b)) : Program (L .bit) :=
  fun lvl s => seenRef (show Pair.L (L a) (L b) from program kics e lvl s)

/-! ## At one map -/

section Step

variable {α β α' β' : Type} [NonDet α] [NonDet β] [NonDet α'] [NonDet β'] {D : DecisionMap}

/-- The constructors are exposed in step at `D`. Nothing is said of the fields. -/
abbrev Shown (D : DecisionMap) (p : Prod.L α β) (p' : Pair.L α' β') : Prop := Exposes D (fun _ _ => True) p p'

/-- **What the test asks is what the constructor asks**, and its value is `false`. -/
theorem Tests.obs_eq {m : Prod.L α β → _root_.Bool.L} (hm : Tests m) (D : DecisionMap) {p : Prod.L α β}
    (hp : Known p) : Normalize.probe D (m p) = andThen (expose D p) fun _ => .value .false :=
  Reads.obs_eq hm follow_bit D p (.inl hp)

/-- **One map.** -/
theorem seen_step {m : Prod.L α β → _root_.Bool.L} (hm : Tests m) {p : Prod.L α β} {p' : Pair.L α' β'}
    (hp : Known p) (hp' : KnownRef p') (h : Shown D p p') :
    InStep (SameValue .bit) (Normalize.probe D (m p)) (KicsLean.Bool.L.probe D (seenRef p')) :=
  Exposes.consumer hm reads_seenRef follow_bit follow_refBit (.inl hp) hp'
    (h.imp fun _ _ _ => .value ⟨false, rfl, rfl⟩)

/-- **The premise is exact**: this observer sees no less than whether the constructors go together. -/
theorem seen_step_iff {m : Prod.L α β → _root_.Bool.L} (hm : Tests m) {p : Prod.L α β} {p' : Pair.L α' β'}
    (hp : Known p) (hp' : KnownRef p') :
    InStep (SameValue .bit) (Normalize.probe D (m p)) (KicsLean.Bool.L.probe D (seenRef p')) ↔ Shown D p p' := by
  refine ⟨fun h => ?_, seen_step hm hp hp'⟩
  rw [hm.obs_eq D hp, reads_seenRef.obs_eq follow_refBit D p' hp'] at h
  unfold Shown Exposes
  generalize expose D p = a at h
  generalize exposeRef D p' = b at h
  cases a <;> cases b <;>
    first
    | exact .value trivial
    | (cases h <;> first | exact .fail | exact .cut | exact .need _ _ | exact .assume _ _)

end Step

/-! ## At the maps of a search -/

section Search

variable {a b : Ty} {α β : Type} [NonDet α] [NonDet β] {t : _root_.Bool.L} {e : Tm [] (.pair a b)} {n : Nat}

/-- **The lifted program `t` does what the constructor test of `e` does**, at every map that its search reaches. -/
def SeenFollows (t : _root_.Bool.L) (e : Tm [] (.pair a b)) (n : Nat) : Prop :=
  StepsWith (SameValue .bit) t (seenTarget e n)

/-- The translation of a term is a known pair. -/
theorem target_known (e : Tm [] (.pair a b)) (n : Nat) : KnownRef (refPair e n) :=
  AlikePair.knownRef (tr_alike n e .nil Supply.root 0)

/-- **From exposure at each map.** The five equations of the function, a known pair, and constructors in step. -/
theorem seenFollows_of_shown {m : Prod.L α β → _root_.Bool.L} (hm : Tests m) {p : Prod.L α β} (hp : Known p)
    (h : ∀ D, Shown D p (refPair e n)) : SeenFollows (m p) e n :=
  fun _ D _ => seen_step hm hp (target_known e n) (h D)

/-- **From the shape of the pair**: the generated pair is alike to the translation of `e`. -/
theorem seenFollows_of_alike {m : Prod.L (Own.L a) (Own.L b) → _root_.Bool.L} (hm : Tests m) {p : Own.L (.pair a b)}
    (h : Alike (.pair a b) p (target e n)) : SeenFollows (m p) e n :=
  seenFollows_of_shown hm (AlikePair.known h) fun D => (AlikePair.exposes D h).imp fun _ _ _ => trivial

/-- **The form a claim about a generated query has**: the function that the generator wrote, on the translation of `e`.
The equation is meant to hold by computation, with the function on both sides. -/
theorem seenFollows_of_eq {m : Prod.L (Own.L a) (Own.L b) → _root_.Bool.L} (hm : Tests m)
    (h : t = m (program owners e n Supply.root)) : SeenFollows t e n :=
  h ▸ seenFollows_of_alike hm (tr_alike n e .nil Supply.root 0)

/-- **The level isn't seen on a known pair**: the round at `n` is the round at `n'`, for functions that satisfy the five
equations at every level. -/
theorem round_level {m : Nat → Prod.L α β → _root_.Bool.L} (hm : ∀ n, Tests (m n)) {p : Prod.L α β} (hp : Known p)
    {P : Program _root_.Bool.L} (hP : ∀ n, P n Supply.root = m n p) (n n' budget : Nat) :
    searchAt P n budget = searchAt P n' budget :=
  search_level (fun D => by rw [hP, hP]; exact (hm n).same (hm n') follow_bit D hp) budget

/-- **The same rounds** at every node budget: answers in order with their decisions, flags, nodes. -/
theorem SeenFollows.sameRun {P : Program _root_.Bool.L} (h : SeenFollows (P n Supply.root) e n) (budget : Nat) :
    SameRun (SameValue .bit) (searchAt P n budget)
      (searchAt (seenProgram e) n budget) := search_sameRun (P' := seenProgram e) (n' := n) h budget

end Search

/-! ## Along a list of alternatives -/

/-- **A lifted program, run by its own probe**: at each map it is asked what it wants. At a choice between two
alternatives the next one of the list is taken and written down. -/
def trail {α : Type} (obs : DecisionMap → Probe α) : List Bool → DecisionMap → Walk α
  | [], D => match obs D with
    | .value v => .ok v D []
    | .need i ars => if isTwo ars then .need i else .bad
    | _ => .bad
  | k :: ks, D => match obs D with
    | .value v => .ok v D (k :: ks)
    | .need i ars => if isTwo ars then trail obs ks ((i, dec k) :: D) else .bad
    | _ => .bad

/-- **The trail and the reading of step C6** are the same, where the reading has no error. -/
theorem trail_of_tells {α β : Type} {e : β → α} {obs : DecisionMap → Probe α} {o : DecisionMap → List Bool → Walk β}
    (h : ∀ D, TwoMap D → Tells D e (obs D) o) : ∀ (ks : List Bool) {D : DecisionMap}, TwoMap D → o D ks ≠ .bad →
      trail obs ks D = mapWalk e (o D ks)
  | ks, D, hD, hb => by
    rcases h D hD with h' | ⟨v, hv, h'⟩ | ⟨i, hi, _, h₀, h₁⟩
    · exact (hb (h' ks)).elim
    · rw [h' D (Ext.refl D)]
      cases ks <;> (unfold trail; rw [hv]; rfl)
    · cases ks with
      | nil => rw [h₀]; unfold trail; rw [hi]; rfl
      | cons k ks =>
        rw [h₁] at hb ⊢
        rw [← trail_of_tells h ks (hD.cons i k) hb, trail, hi]
        rfl

/-- Two programs in step have trails that go together: equal decisions and alternatives left, values related by `R`. -/
theorem trail_steps {α β : Type} [Normalize α] [Normalize β] {R : α → β → Prop} {t : α} {t' : β}
    (h : StepsWith R t t') : ∀ (ks : List Bool) {D : DecisionMap}, Reached t D →
      Like Eq (fun v D v' E => R v v' ∧ D = E) (trail (Normalize.probe · t) ks D) (trail (Normalize.probe · t') ks D) ∨
        trail (Normalize.probe · t') ks D = .bad
  | ks, D, hD => by
    have hp : InStep R (Normalize.probe D t) (Normalize.probe D t') := let ⟨d, hd⟩ := hD; h d D hd
    have hc : ∀ E, E ∈ children D (Normalize.probe D t) → Reached t E := fun E => hD.child
    cases ks with
    | nil =>
      unfold trail
      revert hp
      generalize Normalize.probe D t = p
      generalize Normalize.probe D t' = q
      rintro (hv | _ | _ | ⟨i, ars⟩ | _)
      · exact .inl ⟨rfl, hv, rfl⟩
      · exact .inr rfl
      · exact .inr rfl
      · dsimp only
        cases isTwo ars
        · exact .inr rfl
        · exact .inl rfl
      · exact .inr rfl
    | cons k ks =>
      unfold trail
      revert hp hc
      generalize Normalize.probe D t = p
      generalize Normalize.probe D t' = q
      rintro (hv | _ | _ | ⟨i, ars⟩ | _) hc
      · exact .inl ⟨rfl, hv, rfl⟩
      · exact .inr rfl
      · exact .inr rfl
      · dsimp only
        cases ha : isTwo ars
        · exact .inr rfl
        · refine trail_steps h ks (hc _ ?_)
          cases isTwo_eq ha
          cases k
          · exact List.mem_cons_self
          · exact List.mem_cons_of_mem _ List.mem_cons_self
      · exact .inr rfl

/-! ### The table of places -/

/-- The events that a table reads from decisions, oldest first; `none` if it has no place for one of them. -/
def named (P : ID → Option Nat) : DecisionMap → Option (List Event)
  | [] => some []
  | d :: D => match P d.1, named P D with
    | some i, some l => some (l ++ [⟨i, altOf d.2⟩])
    | _, _ => none

/-- **The report**: what was observed, in the words of the source. `none` says that the table lacks a place, or that the
program did something that no source program of the language does. -/
def report (P : ID → Option Nat) : Walk _root_.Bool.L → Option (Out (Val .bit))
  | .ok v D ks => match Outputs.bit.read v, named P D with
    | some v, some l => some (.ok v l ks)
    | _, _ => none
  | .need i => (P i).map .need
  | .bad => none

/-- What the program `t` shows with the alternatives `ks`. -/
abbrev reported (P : ID → Option Nat) (t : _root_.Bool.L) (ks : List Bool) : Option (Out (Val .bit)) :=
  report P (trail (Normalize.probe · t) ks [])

/-- The two tables have the same place, and there is one. -/
def SamePlace (P Q : ID → Option Nat) (i : ID) : Prop := P i = Q i ∧ (Q i).isSome

theorem named_of_log {P : ID → Option Nat} : ∀ {l : List Event} {D : DecisionMap},
    l.map eventView = D.map (decisionView P) → named P D = some l.reverse
  | [], [], _ => rfl
  | [], _ :: _, h => nomatch h
  | _ :: _, [], h => nomatch h
  | x :: l, d :: D, h => by
    obtain ⟨h₀, h⟩ := List.cons.inj h
    have h₁ : some x.site = P d.1 := congrArg Prod.fst h₀
    have h₂ : x.alt = altOf d.2 := congrArg Prod.snd h₀
    rw [named, named_of_log h, ← h₁, ← h₂, List.reverse_cons]

theorem named_iff {P Q : ID → Option Nat} : ∀ {D : DecisionMap}, (named Q D).isSome →
    (named P D = named Q D ↔ ∀ d ∈ D, SamePlace P Q d.1)
  | [], _ => ⟨fun _ _ h => (List.not_mem_nil h).elim, fun _ => rfl⟩
  | d :: D, h => by
    unfold named at h ⊢
    cases hq : Q d.1 with
    | none => rw [hq] at h; cases h
    | some i => cases hl : named Q D with
      | none => rw [hq, hl] at h; cases h
      | some l =>
        have ih := named_iff (P := P) (Q := Q) (D := D) (by rw [hl]; rfl)
        rw [hl] at ih
        constructor
        · intro h e he
          cases hp : P d.1 with
          | none => rw [hp] at h; cases h
          | some j => cases hm : named P D with
            | none => rw [hp, hm] at h; cases h
            | some m =>
              rw [hp, hm] at h
              have h : m ++ [⟨j, altOf d.2⟩] = l ++ [⟨i, altOf d.2⟩] := Option.some.inj h
              obtain ⟨hm', h⟩ := List.append_inj' h rfl
              cases h
              cases hm'
              rcases List.mem_cons.mp he with rfl | he
              · exact ⟨hp.trans hq.symm, by rw [hq]; rfl⟩
              · exact ih.mp hm e he
        · intro h
          have h₀ : P d.1 = some i := (h d List.mem_cons_self).1.trans hq
          rw [h₀, ih.mpr fun e he => h e (List.mem_cons_of_mem _ he)]

/-! ## The bridge -/

section Bridge

variable {a b : Ty}

/-- The choices that a reading meets have the places of the table `Q`. -/
def CoversWalk {α : Type} (P Q : ID → Option Nat) : Walk α → Prop
  | .ok _ D _ => ∀ d ∈ D, SamePlace P Q d.1
  | .need i => SamePlace P Q i
  | .bad => True

/-- **The table `P` is right for the constructor of `e`**: for the choices that a run to the constructor decides or waits
at. A choice inside a field may be missing from it, or wrong. -/
def Covers (P : ID → Option Nat) (e : Tm [] (.pair a b)) (n : Nat) : Prop :=
  ∀ ks, CoversWalk P (placeOf e) (walkPair (refPair e n) [] ks)

/-- The reference's constructor test reads the pair to its constructor. -/
theorem walk_seenRef {α β : Type} : ∀ (p : Pair.L α β) (D : DecisionMap) (ks : List Bool), walkPair p D ks ≠ .bad →
    walkBit (seenRef p) D ks = mapWalk (fun _ => false) (walkPair p D ks)
  | .mk _ _, _, _, _ => rfl
  | .choice _ _ alts, _, _, h => (atChoice_congr h fun k => walk_seenRef (alts k)).trans (atChoice_bind ..).symm
  | .fail, _, _, h => (h rfl).elim
  | .hole _, _, _, h => (h rfl).elim
  | .guard _ _ _, _, _, h => (h rfl).elim
  | .cut, _, _, h => (h rfl).elim

/-- What an outcome of the source says of a reading of the pair's constructor. -/
def Shows (P : ID → Option Nat) {α : Type} : Out (Val .bit) → Walk α → Prop
  | .ok v l r, .ok _ D ks => v = false ∧ r = ks ∧ l.reverse.map eventView = D.map (decisionView P)
  | .need s, .need i => P i = some s
  | _, _ => False

/-- **REP9's constructor test and the lifted pair**: the run of `seen e` is the reading of `e`'s translation to its
constructor, at every level. Straight from step C6's simulation, without the marked program. -/
theorem seen_run (e : Tm [] (.pair a b)) (n : Nat) (ks : List Bool) :
    Shows (placeOf e) (soutcome (srun (.seen (up e)) ks)) (walkPair (refPair e n) [] ks) := by
  have hI : Inv (placeOf e) n ks Idle [] (State.start ks) [] ks :=
    ⟨rfl, rfl, rfl, rfl, List.nodup_nil, fun _ _ h => (nomatch h), fun _ _ _ h => (nomatch h)⟩
  have hs := eval_sim _ e (Nat.le_refl _) .nil (placeOf_placed e) (fun _ h => h.elim) hI
    ⟨fun _ _ => rfl, fun _ _ _ h => (nomatch h)⟩
  have hc : e.cost .nil ≤ (up e).cost .nil + 1 := Nat.le_succ_of_le (cost_up e fun x => nomatch x)
  have hu := eval_up hc e .nil (.start ks)
  have he : srun (.seen (up e)) ks = ((seval ((up e).cost .nil + 1) (up e) .nil (.start ks)).bind fun w s => match w with
      | .pair _ _ => .ok (.lit false) s
      | .lit _ => .stuck).bind (sobserve (2 + (up e).cost .nil) .bit) := by
    unfold srun srunAt
    rw [show (STm.seen (up e)).cost .nil = (up e).cost .nil + 1 + 1 from Nat.add_comm 2 _,
      show 2 + (up e).cost .nil = (up e).cost .nil + 1 + 1 from Nat.add_comm 2 _]
    rfl
  rw [he]
  change Same _ _ _ (walkPair (refPair e n) [] ks) at hs
  revert hs hu
  generalize walkPair (refPair e n) [] ks = w
  change Keeps _ (seval _ (up e) .nil (.start ks)) → _
  generalize seval _ (up e) .nil (.start ks) = r'
  generalize eval _ e .nil (State.start ks) = r
  intro hu hs
  cases r with
  | stuck => cases w <;> exact hs.elim
  | need i =>
    rw [hu nofun]
    cases w with
    | need j => exact hs
    | ok => exact hs.elim
    | bad => exact hs.elim
  | ok v s =>
    rw [hu nofun]
    cases w with
    | need j => exact hs.elim
    | bad => exact hs.elim
    | ok y D ks' =>
      obtain ⟨l, hI', _, hw, _⟩ := hs
      cases v with
      | lit b => obtain ⟨_, _, hw, _⟩ := hw; cases hw
      | pair p q => exact ⟨rfl, hI'.input, by rw [upState, List.reverse_reverse]; exact hI'.log⟩

theorem walk_not_bad (e : Tm [] (.pair a b)) (n : Nat) (ks : List Bool) :
    walkPair (refPair e n) [] ks ≠ .bad := fun h => by
  have := seen_run e n ks
  rw [h] at this
  exact absurd this (shows_bad _)
where
  shows_bad {P : ID → Option Nat} {α : Type} : ∀ o, ¬ Shows P o (.bad : Walk α)
    | .ok _ _ _, h => h
    | .need _, h => h
    | .stuck, h => h

variable {t : _root_.Bool.L} {e : Tm [] (.pair a b)} {n : Nat} {P : ID → Option Nat}

theorem like_test {α : Type} {x : Walk _root_.Bool.L} {y : Walk (L .bit)} {z : Walk Bool}
    {w : Walk α}
    (h : Like Eq (fun v D v' E => SameValue .bit v v' ∧ D = E) x y ∨ y = .bad) (hb : w ≠ .bad)
    (hz : z = mapWalk (fun _ => false) w) (hy : z ≠ .bad → y = mapWalk (emb .bit) z) :
    Like Eq (fun v D _ E => v = .false ∧ D = E) x w := by
  have hy := hy (by rw [hz]; revert hb; cases w <;> first | exact fun h _ => h rfl | nofun)
  subst hz
  subst hy
  cases w with
  | bad => exact (hb rfl).elim
  | need i => cases x <;> first | exact h.resolve_right nofun | exact (h.resolve_right nofun).elim
  | ok y D ks =>
    cases x with
    | ok v E js =>
      obtain ⟨hk, ⟨b, hv, hb⟩, hD⟩ := h.resolve_right nofun
      cases b with
      | false => exact ⟨hk, hv, hD⟩
      | true => cases hb
    | need i => exact (h.resolve_right nofun).elim
    | bad => exact (h.resolve_right nofun).elim

/-- **The trail of a program that follows the test** decides what the constructor of the reference's pair decides, waits
where it waits, and leaves the same alternatives. Its value is `false`. -/
theorem SeenFollows.trail_like (h : SeenFollows t e n) (ks : List Bool) : Like Eq (fun v D _ E => v = .false ∧ D = E)
    (trail (Normalize.probe · t) ks []) (walkPair (refPair e n) [] ks) := by
  have hb := walk_not_bad e n ks
  have hw := walk_seenRef _ [] ks hb
  exact like_test (trail_steps h ks ⟨0, List.mem_cons_self⟩) hb hw fun hz =>
    trail_of_tells (o := walkBit (seenTarget e n)) (fun D hD => bit_tells hD.noAlias _) ks
      (fun _ h => (List.not_mem_nil h).elim) hz

/-- **The premise on the table is exact.** Against the table of the source's own places: the reports are the outcomes of
REP9's test at every list if and only if `P` covers the constructor of `e`. -/
theorem SeenFollows.report_iff (h : SeenFollows t e n) :
    (∀ ks, reported P t ks = some (soutcome (srun (.seen (up e)) ks))) ↔ Covers P e n := by
  refine forall_congr' fun ks => ?_
  have hl := h.trail_like ks
  have hs := seen_run e n ks
  unfold reported
  revert hl hs
  generalize trail (Normalize.probe · t) ks [] = x
  generalize walkPair (refPair e n) [] ks = w
  generalize soutcome (srun (.seen (up e)) ks) = o
  intro hl hs
  cases w with
  | bad => cases o <;> exact hs.elim
  | need i =>
    cases o with
    | ok => exact hs.elim
    | stuck => exact hs.elim
    | need s =>
      cases x with
      | ok => exact hl.elim
      | bad => exact hl.elim
      | need j =>
        cases (show j = i from hl)
        have hs : placeOf e i = some s := hs
        show (P i).map _ = _ ↔ P i = placeOf e i ∧ _
        rw [hs]
        cases P i with
        | none => exact ⟨nofun, fun h => nomatch h.1⟩
        | some s' => exact ⟨fun h => by cases h; exact ⟨rfl, rfl⟩, fun h => by cases h.1; rfl⟩
  | ok y D ks' =>
    cases o with
    | need => exact hs.elim
    | stuck => exact hs.elim
    | ok v l r =>
      obtain ⟨rfl, rfl, hlog⟩ := hs
      cases x with
      | need => exact hl.elim
      | bad => exact hl.elim
      | ok u E js =>
        obtain ⟨rfl, rfl, rfl⟩ := hl
        have hn : named (placeOf e) E = some l := by rw [named_of_log hlog, List.reverse_reverse]
        show report P (.ok _ E _) = _ ↔ ∀ d ∈ E, SamePlace P (placeOf e) d.1
        rw [← named_iff (P := P) (Q := placeOf e) (D := E) (by rw [hn]; rfl), hn]
        show (match some false, named P E with | some v, some l => some (Out.ok v l js) | _, _ => none) = _ ↔ _
        cases named P E with
        | none => exact ⟨nofun, nofun⟩
        | some m => exact ⟨fun h => by cases h; rfl, fun h => by cases h; rfl⟩

/-- **The bridge to REP9.** A generated program that follows the constructor test of `e`, with a table that covers it,
reports the outcome of `seen e`, at every list of alternatives. -/
theorem SeenFollows.report_eq (h : SeenFollows t e n) (hP : Covers P e n) (ks : List Bool) :
    reported P t ks = some (soutcome (srun (.seen (up e)) ks)) := h.report_iff.mpr hP ks

/-- A table that is right for all choices of `e` covers its constructor. -/
theorem covers_of_placed (hP : ∀ i s, placeOf e i = some s → P i = some s) : Covers P e n := fun ks => by
  have hs := seen_run e n ks
  revert hs
  generalize walkPair (refPair e n) [] ks = w
  generalize soutcome (srun (.seen (up e)) ks) = o
  intro hs
  have one : ∀ {i s}, placeOf e i = some s → SamePlace P (placeOf e) i := fun h => ⟨(hP _ _ h).trans h.symm, by rw [h]; rfl⟩
  cases w with
  | bad => trivial
  | need i => cases o with
    | need s => exact one hs
    | ok => exact hs.elim
    | stuck => exact hs.elim
  | ok y D ks' => cases o with
    | need => exact hs.elim
    | stuck => exact hs.elim
    | ok v l r =>
      intro d hd
      have : decisionView (placeOf e) d ∈ l.reverse.map eventView := by
        rw [hs.2.2]; exact List.mem_map.mpr ⟨d, hd, rfl⟩
      obtain ⟨x, _, hx⟩ := List.mem_map.mp this
      exact one (congrArg Prod.fst hx).symm

/-- **One observer, two generated programs.** Each follows the constructor test of its own source and has its own table,
level and function. Their reports are equal iff the sources agree in REP9's constructor test. -/
theorem seen_iff {a' b' : Ty} {t' : _root_.Bool.L} {e' : Tm [] (.pair a' b')} {n' : Nat} {P' : ID → Option Nat}
    (h : SeenFollows t e n) (hP : Covers P e n) (h' : SeenFollows t' e' n') (hP' : Covers P' e' n') :
    (∀ ks, reported P t ks = reported P' t' ks) ↔ SAgree (.seen (up e)) (.seen (up e')) := by
  refine forall_congr' fun ks => ?_
  rw [h.report_eq hP, h'.report_eq hP']
  exact ⟨Option.some.inj, congrArg _⟩

/-- **Its place among the five tests of step REP9.** The constructor test is read off two generated programs. The other
four are still premises about the sources. -/
theorem five_with_report {e e' : Tm [] Two} {t' : _root_.Bool.L} {n' : Nat} {P' : ID → Option Nat}
    (h : SeenFollows t e n) (hP : Covers P e n) (h' : SeenFollows t' e' n') (hP' : Covers P' e' n') :
    (SAgree (up e) (up e') ∧ SAgree (.fst (up e)) (.fst (up e')) ∧ SAgree (.snd (up e)) (.snd (up e')) ∧
      (∀ ks, reported P t ks = reported P' t' ks) ∧ SAgree (.letS (up e) sbackward) (.letS (up e') sbackward)) ↔
    (∀ {b : Ty} (c : STm [.shared Two] b), SAgree (.letS (up e) c) (.letS (up e') c)) ∧
    (∀ {b : Ty} (c : STm [.code Two] b), SAgree (.letN (up e) c) (.letN (up e') c)) := by
  rw [seen_iff h hP h' hP']
  exact five_iff

end Bridge

/-! ## Axioms (pinned) -/

/-- info: 'Cleap.Trace.Constructor.seen_step_iff' depends on axioms: [Quot.sound] -/
#guard_msgs in #print axioms seen_step_iff
/-- info: 'Cleap.Trace.Constructor.SeenFollows.sameRun' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SeenFollows.sameRun
/-- info: 'Cleap.Trace.Constructor.SeenFollows.report_iff' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SeenFollows.report_iff
/-- info: 'Cleap.Trace.Constructor.seen_iff' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms seen_iff
/-- info: 'Cleap.Trace.Constructor.five_with_report' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms five_with_report

end Cleap.Trace.Constructor
