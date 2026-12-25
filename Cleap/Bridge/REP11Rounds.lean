import Cleap.Bridge.REP11See
import Cleap.Bridge.TraceValues
library_module bridge

/-!
# Cleap.Bridge.REP11Rounds: what a round shows of a generated query (step REP11)

doc/TASK-LEAN-AFTER-476.md, REP11.4; doc/DESIGN.md D24, D33, Q22. `see` asks a program at any list of alternatives. A
client gets **rounds**: the answers of a search with a node budget, and its flags.

* **`complete_iff_sees`**: two *complete* rounds have the same answers, as values with the decisions that lead to
  them, if and only if the programs are seen the same. So the requests and the unused alternatives can be computed
  from the finished answers.
* **`sees_equal_budget`**: programs seen the same have the same round at **every** budget, cut or not: the answers in
  one order, the flags and the number of nodes. The converse fails for a cut round (`Cleap/Tests/REP11Queries.lean`).

Both need of each program that every request its search reaches is a choice between two alternatives, and that every
value can be read (`Plain`). A program that follows a term has this at the maps that its own search reaches
(`Follows.plain`). For the first, each such map of one of the two must also lead to an answer
(`Follows.finishes`).
-/

namespace Cleap.Trace.See

open KicsLean
open Cleap.Trace.Obs

section Plain

variable {α β : Type} [Normalize α] {a : Ty} {o : Outputs α a} {P : ID → β} {t : α}

/-- **At every map that the search reaches** there is a value that can be read, or a request for one of two
alternatives. -/
def Plain (o : Outputs α a) (t : α) : Prop := ∀ d, ∀ D ∈ levels t d,
  (∃ v x, Normalize.probe D t = .value x ∧ o.read x = some v) ∨ ∃ i, Normalize.probe D t = .need i [0, 0]

/-- Every map that the search reaches leads to a value. -/
def Finishes (o : Outputs α a) (t : α) : Prop := ∀ d, ∀ D ∈ levels t d,
  ∃ ks v l, see o (id : ID → ID) t ks D = .ok (some v) l []

theorem Follows.plain {e : Tm [] a} {lvl : Nat} (h : Follows o t e lvl) : Plain o t := fun _ _ hD =>
  (Follows.probe_cases h hD).imp (fun ⟨v, x, hx, hr, _⟩ => ⟨v, x, hx, hr⟩) fun ⟨i, hi, _⟩ => ⟨i, hi⟩

theorem lookup_mem {i : ID} {d : Decision} : ∀ {D : DecisionMap}, D.lookup i = some d → (i, d) ∈ D
  | [], h => nomatch h
  | (j, d') :: D, h => by
    rcases Decidable.em (i = j) with rfl | hij
    · rw [Grows.lookup_cons_self] at h
      cases h
      exact List.mem_cons_self
    · rw [lookup_cons_ne' hij] at h
      exact List.mem_cons_of_mem _ (lookup_mem h)

/-- A program that follows a term ends from everywhere, since the term's runs do. -/
theorem Follows.finishes {e : Tm [] a} {lvl : Nat} (h : Follows o t e lvl) : Finishes o t := fun d D hD => by
  obtain ⟨hT, hw⟩ := levels_whole (target_not_bad e lvl) d (StepsWith.levels h d ▸ hD)
  let σ : Oracle := fun i => match D.lookup i with
    | some d => altOf d
    | none => false
  have hσ : Agrees σ D := fun i d hi => by
    obtain ⟨k, hk⟩ := hT _ (lookup_mem hi)
    show d = dec (match D.lookup i with
      | some d => altOf d
      | none => false)
    rw [hi]
    show d = dec (altOf d)
    rw [show d = dec k from hk, altOf_dec]
  obtain ⟨ks, v, D', hr, _⟩ := whole_reaches (σ := σ) (target e lvl) D hσ fun ks hb =>
    target_not_bad e lvl _ ((hw ks).trans hb)
  have hr := hr []
  rw [List.append_nil] at hr
  exact ⟨ks, v, logBy id D', by rw [Follows.see_whole h id ks hD, hr]; rfl⟩

/-! ## The list of alternatives and the log -/

theorem logBy_cons (P : ID → β) (i : ID) (k : Bool) (D : DecisionMap) :
    logBy P ((i, dec k) :: D) = logBy P D ++ [(P i, k)] := by
  unfold logBy
  rw [List.map_cons, List.reverse_cons]
  show _ ++ [(P i, altOf (dec k))] = _
  rw [altOf_dec]

/-- The view of identities changes the log and nothing else. -/
def Seen.map {γ : Type} (f : β → γ) : Seen β a → Seen γ a
  | .ok v l r => .ok v (l.map fun d => (f d.1, d.2)) r
  | .need i => .need (f i)
  | .stuck => .stuck

theorem logBy_map {γ : Type} (f : β → γ) (P : ID → β) (D : DecisionMap) :
    logBy (fun i => f (P i)) D = (logBy P D).map fun d => (f d.1, d.2) := by
  unfold logBy
  rw [← List.map_reverse, ← List.map_reverse, List.map_map]
  rfl

theorem see_map {γ : Type} (f : β → γ) : ∀ (ks : List Bool) (D : DecisionMap),
    see o (fun i => f (P i)) t ks D = Seen.map f (see o P t ks D)
  | [], D => by
    unfold see
    cases Normalize.probe D t <;> first | rfl | (show Seen.ok _ _ _ = Seen.ok _ _ _; rw [logBy_map])
  | k :: ks, D => by
    unfold see
    cases Normalize.probe D t with
    | need i ars => exact see_map f ks _
    | value x => show Seen.ok _ _ _ = Seen.ok _ _ _; rw [logBy_map]
    | _ => rfl

/-- So an end is an end through any view. -/
theorem Finishes.view (h : Finishes o t) (P : ID → β) {d : Nat} {D : DecisionMap} (hD : D ∈ levels t d) :
    ∃ ks v l, see o P t ks D = .ok (some v) l [] := by
  obtain ⟨ks, v, l, hs⟩ := h d D hD
  exact ⟨ks, v, l.map fun d => (P d.1, d.2), by rw [show P = fun i => P (id i) from rfl, see_map, hs]; rfl⟩

/-- What follows an ended reading is left. -/
theorem see_more {v : Option (Val a)} {l : List (β × Bool)} (more : List Bool) : ∀ {ks : List Bool} {D : DecisionMap}
    {r : List Bool}, see o P t ks D = .ok v l r → see o P t (ks ++ more) D = .ok v l (r ++ more)
  | [], D, r, h => by
    cases hp : Normalize.probe D t with
    | value x => rw [see_value hp] at h ⊢; cases h; rfl
    | need i ars => rw [see_nil hp] at h; cases h
    | _ => simp only [see, hp] at h; cases h
  | k :: ks, D, r, h => by
    cases hp : Normalize.probe D t with
    | value x => rw [see_value hp] at h ⊢; cases h; rfl
    | need i ars => rw [see_cons hp] at h; rw [List.cons_append, see_cons hp]; exact see_more more h
    | _ => simp only [see, hp] at h; cases h

/-- **What an ended reading used is in its log**: the log goes on from the map's, and its alternatives are the ones
used. The reading of those alone ends with none left. -/
theorem see_used {v : Option (Val a)} {l : List (β × Bool)} : ∀ {ks : List Bool} {D : DecisionMap} {r : List Bool},
    see o P t ks D = .ok v l r → ∃ u, ks = u.map Prod.snd ++ r ∧ l = logBy P D ++ u ∧
      see o P t (u.map Prod.snd) D = .ok v l []
  | ks, D, r, h => by
    cases hp : Normalize.probe D t with
    | value x =>
      rw [see_value hp] at h
      cases h
      exact ⟨[], rfl, (List.append_nil _).symm, see_value hp _⟩
    | need i ars =>
      cases ks with
      | nil => rw [see_nil hp] at h; cases h
      | cons k ks =>
        rw [see_cons hp] at h
        obtain ⟨u, rfl, hl, hu⟩ := see_used h
        refine ⟨(P i, k) :: u, rfl, ?_, (see_cons hp _ _).trans hu⟩
        rw [hl, logBy_cons, List.append_assoc]
        rfl
    | _ => cases ks <;> (simp only [see, hp] at h; cases h)

/-- **A waiting reading** stands at a map that the search reaches, with one decision more for each alternative used. -/
theorem see_waits (hS : Plain o t) {p : β} : ∀ {ks : List Bool} {d : Nat} {D : DecisionMap}, D ∈ levels t d →
    see o P t ks D = .need p → ∃ d' E i, E ∈ levels t d' ∧ Normalize.probe E t = .need i [0, 0] ∧ P i = p ∧
      E.length = D.length + ks.length ∧ ∀ more, see o P t (ks ++ more) D = see o P t more E
  | ks, d, D, hD, h => by
    rcases hS d D hD with ⟨v, x, hx, _⟩ | ⟨i, hi⟩
    · rw [see_value hx] at h; cases h
    · cases ks with
      | nil =>
        rw [see_nil hi] at h
        exact ⟨d, D, i, hD, hi, Seen.need.inj h, rfl, fun _ => rfl⟩
      | cons k ks =>
        rw [see_cons hi] at h
        obtain ⟨d', E, j, hE, hj, hp, hn, hm⟩ := see_waits hS (mem_child hD hi k) h
        exact ⟨d', E, j, hE, hj, hp, by rw [hn, List.length_cons, List.length_cons]; omega,
          fun more => by rw [List.cons_append, see_cons hi, hm]⟩

/-- A reading of a plain program ends with a value, or waits. -/
theorem see_cases (hS : Plain o t) : ∀ (ks : List Bool) {d : Nat} {D : DecisionMap}, D ∈ levels t d →
    (∃ v l r, see o P t ks D = .ok (some v) l r) ∨ ∃ p, see o P t ks D = .need p
  | ks, d, D, hD => by
    rcases hS d D hD with ⟨v, x, hx, hr⟩ | ⟨i, hi⟩
    · exact .inl ⟨v, _, ks, by rw [see_value hx, hr]⟩
    · cases ks with
      | nil => exact .inr ⟨P i, see_nil hi⟩
      | cons k ks => rw [see_cons hi]; exact see_cases hS ks (mem_child hD hi k)

end Plain

/-! ## The finished answers decide the rest -/

section Answers

variable {α α' β : Type} [Normalize α] [Normalize α'] {a : Ty}

/-- **A finished answer, seen**: a value with the decisions that lead to it, and no alternative left over. -/
def Shows (o : Outputs α a) (P : ID → β) (t : α) (x : Val a × List (β × Bool)) : Prop :=
  ∃ ks, see o P t ks [] = .ok (some x.1) x.2 []

variable {o : Outputs α a} {P : ID → β} {t : α} {o' : Outputs α' a} {P' : ID → β} {t' : α'}

theorem root_mem (t : α) : ([] : DecisionMap) ∈ levels t 0 := List.mem_cons_self

theorem shows_ok (h : ∀ x, Shows o P t x → Shows o' P' t' x) {ks : List Bool} {v : Val a} {l : List (β × Bool)}
    {r : List Bool} (hs : see o P t ks [] = .ok (some v) l r) : see o' P' t' ks [] = .ok (some v) l r := by
  obtain ⟨u, rfl, hl, hu⟩ := see_used hs
  obtain ⟨ks', hk⟩ := h (v, l) ⟨_, hu⟩
  obtain ⟨u', hk', hl', hu'⟩ := see_used hk
  have : u' = u := hl'.symm.trans hl
  subst this
  exact see_more r hu'

theorem shows_waits (hS : Plain o t) (hE : Finishes o t) (hS' : Plain o' t')
    (h : ∀ x, Shows o P t x ↔ Shows o' P' t' x) {ks : List Bool} {p : β} (hs : see o P t ks [] = .need p) :
    see o' P' t' ks [] = .need p := by
  rcases see_cases (P := P') hS' ks (root_mem t') with ⟨v, l, r, hs'⟩ | ⟨q, hs'⟩
  · rw [shows_ok (fun x => (h x).mpr) hs'] at hs; cases hs
  · obtain ⟨d, E, i, hD, hi, hp, hn, hm⟩ := see_waits hS (root_mem t) hs
    obtain ⟨d', E', j, hD', hj, hq, hn', hm'⟩ := see_waits hS' (root_mem t') hs'
    -- One way to go on from there, in the first program, and so in the second.
    obtain ⟨js, v, l, hl⟩ := hE.view P hD
    have hr := shows_ok (fun x => (h x).mp) ((hm js).trans hl)
    rw [hm'] at hr
    cases js with
    | nil => rw [see_nil hi] at hl; cases hl
    | cons k js =>
      rw [see_cons hi] at hl
      rw [see_cons hj] at hr
      obtain ⟨u, _, e, _⟩ := see_used hl
      obtain ⟨u', _, e', _⟩ := see_used hr
      rw [logBy_cons, List.append_assoc] at e e'
      have hlen : (logBy P E).length = (logBy P' E').length := by
        unfold logBy
        rw [List.length_reverse, List.length_reverse, List.length_map, List.length_map, hn, hn']
      have hh := List.append_inj_right (e.symm.trans e') hlen
      have : P i = P' j := congrArg Prod.fst (List.cons.inj hh).1
      rw [hs', ← hp, ← hq, this]

/-- **The finished answers decide everything that is seen**, requests and unused alternatives included. -/
theorem shows_iff_sees (hS : Plain o t) (hE : Finishes o t) (hS' : Plain o' t') :
    (∀ x, Shows o P t x ↔ Shows o' P' t' x) ↔ SeesSame o P t o' P' t' := by
  constructor
  · intro h ks
    rcases see_cases (P := P) hS ks (root_mem t) with ⟨v, l, r, hs⟩ | ⟨p, hs⟩
    · rw [hs, shows_ok (fun x => (h x).mp) hs]
    · rw [hs, shows_waits hS hE hS' h hs]
  · exact fun h x => exists_congr fun ks => by rw [h ks]

/-! ## Rounds -/

/-- An answer of a search, seen: its value, and its decisions, oldest first. -/
def viewAnswer (o : Outputs α a) (P : ID → β) (x : Answer α) : Option (Val a) × List (β × Bool) :=
  (o.read x.value, logBy P x.map)

/-- **What a client sees of a round**: its answers in order, its flags, and what it cost. -/
def viewRound (o : Outputs α a) (P : ID → β) (r : Result α) : List (Option (Val a) × List (β × Bool)) × Flags × Nat :=
  (r.answers.map (viewAnswer o P), r.flags, r.nodes)

theorem see_reached (hS : Plain o t) : ∀ (d : Nat) {D : DecisionMap}, D ∈ levels t d →
    ∃ us, ∀ ks, see o P t (us ++ ks) [] = see o P t ks D
  | 0, D, h => by cases List.mem_singleton.mp h; exact ⟨[], fun _ => rfl⟩
  | d + 1, E, h => by
    obtain ⟨D, hD, hE⟩ := List.mem_flatMap.mp h
    obtain ⟨us, hu⟩ := see_reached hS d hD
    unfold kids at hE
    rcases hS d D hD with ⟨v, x, hx, _⟩ | ⟨i, hi⟩
    · rw [hx] at hE; exact (List.not_mem_nil hE).elim
    · rw [hi] at hE
      have : ∃ k, E = (i, dec k) :: D := by
        rcases List.mem_cons.mp hE with rfl | hE
        · exact ⟨false, rfl⟩
        · exact ⟨true, List.mem_singleton.mp hE⟩
      obtain ⟨k, rfl⟩ := this
      exact ⟨us ++ [k], fun ks => by rw [List.append_assoc]; exact (hu _).trans (see_cons hi k ks)⟩

/-- The derivations of the generated program are the finished answers that `see` shows. -/
theorem shows_iff_derivation (hS : Plain o t) (v : Val a) (l : List (β × Bool)) :
    Shows o P t (v, l) ↔ ∃ x, HasDerivation t x ∧ viewAnswer o P x = (some v, l) := by
  constructor
  · rintro ⟨ks, h⟩
    have key : ∀ (ks : List Bool) {d : Nat} {D : DecisionMap}, D ∈ levels t d →
        see o P t ks D = .ok (some v) l [] → ∃ x, HasDerivation t x ∧ viewAnswer o P x = (some v, l) := by
      intro ks
      induction ks with
      | nil =>
        intro d D hD h
        rcases hS d D hD with ⟨w, x, hx, _⟩ | ⟨i, hi⟩
        · rw [see_value hx] at h
          obtain ⟨hv, hl, _⟩ := Seen.ok.inj h
          exact ⟨⟨x, D⟩, ⟨d, hD, hx⟩, Prod.ext hv hl⟩
        · rw [see_nil hi] at h; cases h
      | cons k ks ih =>
        intro d D hD h
        rcases hS d D hD with ⟨w, x, hx, _⟩ | ⟨i, hi⟩
        · rw [see_value hx] at h; exact nomatch (Seen.ok.inj h).2.2
        · rw [see_cons hi] at h; exact ih (mem_child hD hi k) h
    exact key ks (root_mem t) h
  · rintro ⟨⟨x, D⟩, ⟨d, hD, hx⟩, hv⟩
    obtain ⟨us, hu⟩ := see_reached (P := P) hS d hD
    refine ⟨us ++ [], (hu []).trans ((see_value hx []).trans ?_)⟩
    exact congrArg (fun p : Option (Val a) × List (β × Bool) => Seen.ok p.1 p.2 []) hv

/-- **Complete rounds decide.** The budgets, the levels and the programs are each side's own, and so are the premises:
each round has visited its whole tree. -/
theorem complete_iff_sees [OpenSteps α] [OpenSteps α'] {T : Program α} {T' : Program α'} {n n' b b' : Nat}
    (hS : Plain o (T n Supply.root)) (hE : Finishes o (T n Supply.root)) (hS' : Plain o' (T' n' Supply.root))
    (hb : (searchAt T n b).flags.budgetCut = false) (hb' : (searchAt T' n' b').flags.budgetCut = false) :
    (∀ x, x ∈ (searchAt T n b).answers.map (viewAnswer o P) ↔
      x ∈ (searchAt T' n' b').answers.map (viewAnswer o' P')) ↔
    SeesSame o P (T n Supply.root) o' P' (T' n' Supply.root) := by
  have key : ∀ {γ : Type} [Normalize γ] [OpenSteps γ] {o : Outputs γ a} {P : ID → β} {T : Program γ} {n b : Nat},
      Plain o (T n Supply.root) → (searchAt T n b).flags.budgetCut = false → ∀ v l,
        (some v, l) ∈ (searchAt T n b).answers.map (viewAnswer o P) ↔ Shows o P (T n Supply.root) (v, l) := by
    intro γ _ _ o P T n b hS hb v l
    rw [shows_iff_derivation hS, List.mem_map]
    exact exists_congr fun x => and_congr_left fun _ => (searchAt_enumerates T n b hb).mem_iff x
  have none : ∀ {γ : Type} [Normalize γ] [OpenSteps γ] {o : Outputs γ a} {P : ID → β} {T : Program γ} {n b : Nat},
      Plain o (T n Supply.root) → (searchAt T n b).flags.budgetCut = false → ∀ l,
        (none, l) ∉ (searchAt T n b).answers.map (viewAnswer o P) := by
    intro γ _ _ o P T n b hS hb l h
    obtain ⟨x, hx, hv⟩ := List.mem_map.mp h
    obtain ⟨d, hD, hp⟩ := (searchAt_enumerates T n b hb).mem_iff x |>.mp hx
    rcases hS d _ hD with ⟨w, y, hy, hr⟩ | ⟨i, hi⟩
    · rw [hp] at hy
      cases hy
      cases hr.symm.trans (congrArg Prod.fst hv)
    · rw [hp] at hi; cases hi
  rw [← shows_iff_sees hS hE hS']
  constructor
  · exact fun h x => (key hS hb _ _).symm.trans ((h _).trans (key hS' hb' _ _))
  · rintro h ⟨v, l⟩
    cases v with
    | none => exact iff_of_false (none hS hb l) (none hS' hb' l)
    | some v => exact (key hS hb _ _).trans ((h _).trans (key hS' hb' _ _).symm)

/-! ### Equal budgets -/

/-- **Two nodes in step**: maps that the two searches reach, with the same log and the same readings from there on. -/
def Twin (o : Outputs α a) (P : ID → β) (t : α) (o' : Outputs α' a) (P' : ID → β) (t' : α')
    (x : DecisionMap × DecisionMap) : Prop :=
  (∃ d, x.1 ∈ levels t d) ∧ (∃ d, x.2 ∈ levels t' d) ∧ logBy P x.1 = logBy P' x.2 ∧
    ∀ ks, see o P t ks x.1 = see o' P' t' ks x.2

/-- One node: twins have twin children, and are recorded alike. -/
theorem Twin.step (hS : Plain o t) (hS' : Plain o' t') {x : DecisionMap × DecisionMap} (h : Twin o P t o' P' t' x)
    {r : Result α} {r' : Result α'} (hr : viewRound o P r = viewRound o' P' r') :
    (∃ cs : List (DecisionMap × DecisionMap), (∀ y ∈ cs, Twin o P t o' P' t' y) ∧
      children x.1 (Normalize.probe x.1 t) = cs.map Prod.fst ∧
      children x.2 (Normalize.probe x.2 t') = cs.map Prod.snd) ∧
    viewRound o P (record x.1 r (Normalize.probe x.1 t)) =
      viewRound o' P' (record x.2 r' (Normalize.probe x.2 t')) := by
  obtain ⟨⟨d, hD⟩, ⟨d', hD'⟩, hl, hs⟩ := h
  obtain ⟨ha, hr⟩ := Prod.mk.inj hr
  obtain ⟨hf, hn⟩ := Prod.mk.inj hr
  rcases hS d _ hD with ⟨v, y, hy, _⟩ | ⟨i, hi⟩ <;> rcases hS' d' _ hD' with ⟨v', y', hy', _⟩ | ⟨i', hi'⟩
  · have h₀ := hs []
    rw [see_value hy, see_value hy'] at h₀
    refine ⟨⟨[], fun _ h => (List.not_mem_nil h).elim, by rw [hy]; rfl, by rw [hy']; rfl⟩, ?_⟩
    rw [hy, hy']
    show ((viewAnswer o P ⟨y, x.1⟩) :: r.answers.map _, r.flags, r.nodes + 1) =
      ((viewAnswer o' P' ⟨y', x.2⟩) :: r'.answers.map _, r'.flags, r'.nodes + 1)
    rw [ha, hf, hn, show viewAnswer o P ⟨y, x.1⟩ = viewAnswer o' P' ⟨y', x.2⟩ from
      Prod.ext (Seen.ok.inj h₀).1 hl]
  · have h₀ := hs []; rw [see_value hy, see_nil hi'] at h₀; cases h₀
  · have h₀ := hs []; rw [see_nil hi, see_value hy'] at h₀; cases h₀
  · have h₀ := hs []
    rw [see_nil hi, see_nil hi'] at h₀
    have hP : P i = P' i' := Seen.need.inj h₀
    have child : ∀ k, Twin o P t o' P' t' ((i, dec k) :: x.1, (i', dec k) :: x.2) := fun k =>
      ⟨⟨d + 1, mem_child hD hi k⟩, ⟨d' + 1, mem_child hD' hi' k⟩, by
        show logBy P ((i, dec k) :: x.1) = logBy P' ((i', dec k) :: x.2)
        rw [logBy_cons, logBy_cons, hl, hP], fun ks => by
        have := hs (k :: ks)
        rwa [see_cons hi, see_cons hi'] at this⟩
    refine ⟨⟨[((i, dec false) :: x.1, (i', dec false) :: x.2), ((i, dec true) :: x.1, (i', dec true) :: x.2)],
      fun y hy => ?_, by rw [hi]; rfl, by rw [hi']; rfl⟩, ?_⟩
    · rcases List.mem_cons.mp hy with rfl | hy
      · exact child false
      · cases List.mem_singleton.mp hy; exact child true
    · rw [hi, hi']
      show (r.answers.map _, r.flags, r.nodes + 1) = (r'.answers.map _, r'.flags, r'.nodes + 1)
      rw [ha, hf, hn]

theorem bfs_twins (hS : Plain o t) (hS' : Plain o' t') : ∀ (b : Nat) (front back : List (DecisionMap × DecisionMap))
    {r : Result α} {r' : Result α'}, (∀ x ∈ front, Twin o P t o' P' t' x) → (∀ x ∈ back, Twin o P t o' P' t' x) →
      viewRound o P r = viewRound o' P' r' →
      viewRound o P (bfs t b (front.map Prod.fst) (back.map Prod.fst) r) =
        viewRound o' P' (bfs t' b (front.map Prod.snd) (back.map Prod.snd) r')
  | 0, [], [], _, _, _, _, hr => hr
  | 0, _ :: _, _, _, _, _, _, hr => cut hr
  | 0, [], _ :: _, _, _, _, _, hr => cut hr
  | b + 1, x :: front, back, r, r', hF, hB, hr => by
    obtain ⟨⟨cs, hc, h₁, h₂⟩, hr⟩ := (hF x List.mem_cons_self).step hS hS' hr
    show viewRound o P (bfs t b (front.map Prod.fst) ((children x.1 (Normalize.probe x.1 t)).reverse ++ _) _) =
      viewRound o' P' (bfs t' b (front.map Prod.snd) ((children x.2 (Normalize.probe x.2 t')).reverse ++ _) _)
    rw [h₁, h₂, ← List.map_reverse, ← List.map_reverse, ← List.map_append, ← List.map_append]
    refine bfs_twins hS hS' b _ _ (fun y hy => hF y (List.mem_cons_of_mem _ hy)) (fun y hy => ?_) hr
    rcases List.mem_append.mp hy with hy | hy
    · exact hc y (List.mem_reverse.mp hy)
    · exact hB y hy
  | b + 1, [], back, r, r', _, hB, hr => by
    rw [List.map_nil, List.map_nil, bfs, bfs, ← List.map_reverse, ← List.map_reverse]
    cases hb : back.reverse with
    | nil => exact hr
    | cons x front =>
      have hB' : ∀ y ∈ x :: front, Twin o P t o' P' t' y := fun y hy => hB y (List.mem_reverse.mp (hb ▸ hy))
      obtain ⟨⟨cs, hc, h₁, h₂⟩, hr⟩ := (hB' x List.mem_cons_self).step hS hS' hr
      show viewRound o P (bfs t b (front.map Prod.fst) (children x.1 (Normalize.probe x.1 t)).reverse _) =
        viewRound o' P' (bfs t' b (front.map Prod.snd) (children x.2 (Normalize.probe x.2 t')).reverse _)
      rw [h₁, h₂, ← List.map_reverse, ← List.map_reverse]
      exact bfs_twins hS hS' b _ _ (fun y hy => hB' y (List.mem_cons_of_mem _ hy))
        (fun y hy => hc y (List.mem_reverse.mp hy)) hr
where
  cut {r : Result α} {r' : Result α'} (hr : viewRound o P r = viewRound o' P' r') :
      viewRound o P { r with flags := { r.flags with budgetCut := true } } =
        viewRound o' P' { r' with flags := { r'.flags with budgetCut := true } } := by
    obtain ⟨ha, hr⟩ := Prod.mk.inj hr
    obtain ⟨hf, hn⟩ := Prod.mk.inj hr
    unfold viewRound
    rw [ha, hf, hn]

/-- **Equal budgets.** Two programs that are seen the same, and are plain at the maps that their own searches reach,
have the same round at every budget: the same answers in one order, the same flags and the same number of nodes. A cut
round is included. The two levels may differ. -/
theorem sees_equal_budget {T : Program α} {T' : Program α'} {n n' : Nat} (hS : Plain o (T n Supply.root))
    (hS' : Plain o' (T' n' Supply.root)) (h : SeesSame o P (T n Supply.root) o' P' (T' n' Supply.root)) (b : Nat) :
    viewRound o P (searchAt T n b) = viewRound o' P' (searchAt T' n' b) := by
  have hr := bfs_twins (P := P) (P' := P') hS hS' b [([], [])] [] (r := ⟨[], Flags.none, 0⟩) (r' := ⟨[], Flags.none, 0⟩)
    (fun x hx => by
      cases List.mem_singleton.mp hx
      exact ⟨⟨0, root_mem _⟩, ⟨0, root_mem _⟩, rfl, h⟩)
    (fun _ hx => (List.not_mem_nil hx).elim) rfl
  obtain ⟨ha, hr⟩ := Prod.mk.inj hr
  obtain ⟨hf, hn⟩ := Prod.mk.inj hr
  refine Prod.ext ?_ (Prod.ext hf hn)
  show (List.reverse _).map _ = (List.reverse _).map _
  rw [List.map_reverse, List.map_reverse]
  exact congrArg List.reverse ha

end Answers

end Cleap.Trace.See
