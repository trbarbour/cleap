import Cleap.Tests.REP4Map
import KicsLean.BranchSearch

/-!
# Cleap.Bridge.REP10Branch: may a branch change its map and keep its log? (step REP10)

doc/TASK-LEAN-AFTER-476.md, "REP10". Nothing of the runtime changes: this module compares two branches of the search as it
is, a decision map with a log of atoms. Both branches use the same names for their unknowns; nothing is hidden or renamed.

**What is observed of one step** (`SameProbe`, `SameDecision`): which kind of probe the term gives, the atom and key of a post
or clash, the number and arities of a choice's alternatives, the refusal with its key and reason, and the list of the
children **in order and with repetitions**. Not observed: which representative of a class of equal unknowns the probe
prints, the first new entry of an `assume`, the order of the entries of a map or a log, and the size of a map.

Two relations:

* `SameJoint`, **the joint models**: the map and the log hold together under the same valuations. A step doesn't keep its
  outcome: when the log already excludes every model, `addBinds` may refuse on one side only (`SameJoint.addBinds`, and the
  controls of `Cleap.Tests.REP10Branch`).
* `SameBranch`: the maps have the same models, and the logs give the same atom at each key. It implies `SameJoint`, and the
  step of the search on a good `N.L` term keeps it, with every child accounted for (`step_same`), so whole rounds do as well
  (`bbfs_same`). It is the **coarsest** relation that can do this: two branches that no good term tells apart by the
  kind of its probe are related by it (`sameBranch_iff`).
-/

namespace Cleap.REP10

open KicsLean KicsLean.DecisionMap
open Cleap.Tests.REP4Map (SameModels Both)

/-! ## Joint models -/

/-- `σ` satisfies the map of the branch, and makes every atom of its log true. -/
def Joint (σ : Valuation) (b : Branch) : Prop := (σ ⊨ b.map) ∧ b.log.AllTrue σ

/-- Well-scoped maps, and the same coherent joint models. -/
structure SameJoint (b c : Branch) : Prop where
  left : b.map.WellScoped
  right : c.map.WellScoped
  joint : ∀ σ, Coherent σ → (Joint σ b ↔ Joint σ c)

/-- No coherent valuation is a joint model. -/
def Dead (b : Branch) : Prop := ∀ σ, Coherent σ → ¬ Joint σ b

theorem SameJoint.symm {b c : Branch} (h : SameJoint b c) : SameJoint c b :=
  ⟨h.right, h.left, fun σ k => (h.joint σ k).symm⟩

theorem SameJoint.dead {b c : Branch} (h : SameJoint b c) (d : Dead b) : Dead c :=
  fun σ k j => d σ k ((h.joint σ k).mpr j)

/-- What joint models say about adding bindings: both refuse, both succeed and agree, or **one refuses and the other goes on
with a dead branch**. -/
def JointStep (A B : AtomLog) : Option DecisionMap → Option DecisionMap → Prop
  | none, none => True
  | some D, some E => SameJoint ⟨D, A⟩ ⟨E, B⟩
  | some D, none => Dead ⟨D, A⟩
  | none, some E => Dead ⟨E, B⟩

/-- **Adding shared bindings, under joint agreement alone.** The bindings must be well-scoped for each map. -/
theorem SameJoint.addBinds {b c : Branch} (h : SameJoint b c) {bs : Binds} (hb : BindsWS' b.map bs)
    (hc : BindsWS' c.map bs) : JointStep b.log c.log (b.map.addBinds bs) (c.map.addBinds bs) := by
  have side : ∀ {b c : Branch}, SameJoint b c → BindsWS' b.map bs → BindsWS' c.map bs → ∀ {D},
      b.map.addBinds bs = some D → c.map.addBinds bs = none → Dead ⟨D, b.log⟩ := by
    intro b c h hb hc D e n σ k j
    have s := (addBinds_sat_iff h.left hb e k).mp j.1
    have t := (h.joint σ k).mp ⟨s.1, j.2⟩
    obtain ⟨_, x⟩ := (addBinds_some_iff h.right hc).mpr ⟨σ, k, t.1, s.2⟩
    rw [n] at x; cases x
  cases e : b.map.addBinds bs with
  | none => cases e' : c.map.addBinds bs with
    | none => trivial
    | some E => exact side h.symm hc hb e' e
  | some D => cases e' : c.map.addBinds bs with
    | none => exact side h hb hc e e'
    | some E =>
      refine ⟨addBinds_wellScoped h.left hb e, addBinds_wellScoped h.right hc e', fun σ k => ?_⟩
      simp only [Joint, addBinds_sat_iff h.left hb e k, addBinds_sat_iff h.right hc e' k]
      have := h.joint σ k
      simp only [Joint] at this
      constructor
      · rintro ⟨⟨s, t⟩, l⟩; exact ⟨⟨(this.mp ⟨s, l⟩).1, t⟩, (this.mp ⟨s, l⟩).2⟩
      · rintro ⟨⟨s, t⟩, l⟩; exact ⟨⟨(this.mpr ⟨s, l⟩).1, t⟩, (this.mpr ⟨s, l⟩).2⟩

/-- **When one joint model satisfies the bindings, neither side refuses.** -/
theorem SameJoint.both_succeed {b c : Branch} (h : SameJoint b c) {bs : Binds} (hb : BindsWS' b.map bs)
    (hc : BindsWS' c.map bs) {σ : Valuation} (k : Coherent σ) (j : Joint σ b) (s : σ ⊨ bs) :
    ∃ D E, b.map.addBinds bs = some D ∧ c.map.addBinds bs = some E ∧ SameJoint ⟨D, b.log⟩ ⟨E, c.log⟩ := by
  obtain ⟨D, e⟩ := (addBinds_some_iff h.left hb).mpr ⟨σ, k, j.1, s⟩
  obtain ⟨E, e'⟩ := (addBinds_some_iff h.right hc).mpr ⟨σ, k, ((h.joint σ k).mp j).1, s⟩
  have := h.addBinds hb hc
  rw [e, e'] at this
  exact ⟨D, E, e, e', this⟩

/-- **Appending a common atom** keeps the joint models, for any atom, and even under different keys. -/
theorem SameJoint.append {b c : Branch} (h : SameJoint b c) (g g' : ID) (a : LinAtom) :
    SameJoint ⟨b.map, (g, a) :: b.log⟩ ⟨c.map, (g', a) :: c.log⟩ :=
  ⟨h.left, h.right, fun σ k => by
    have := h.joint σ k
    simp only [Joint, AtomLog.true_cons] at this ⊢
    exact ⟨fun ⟨s, t, l⟩ => ⟨(this.mp ⟨s, l⟩).1, t, (this.mp ⟨s, l⟩).2⟩,
      fun ⟨s, t, l⟩ => ⟨(this.mpr ⟨s, l⟩).1, t, (this.mpr ⟨s, l⟩).2⟩⟩⟩

/-! ## Models of one map -/

section Models

variable {D E : DecisionMap}

/-- A model gives an entry's key its constructor. -/
theorem index_of_mem {i : ID} {k a : Nat} (m : (i, Decision.ctor k a) ∈ D) {σ : Valuation} (s : σ ⊨ D) : (σ i).index = k :=
  (holds_ctor (s _ m)).1

/-- An undecided class is free: some model gives it any constructor without arguments. -/
theorem free_model (hD : D.WellScoped) {c : ID} (hs : D.ScopedIn c) (hl : D.lookup c = none) (k : Nat) :
    ∃ σ, Coherent σ ∧ (σ ⊨ D) ∧ (σ c).index = k := by
  obtain ⟨σ, hc, h⟩ := exists_model (wellScoped_add_ctor hD hs hl k 0)
  exact ⟨σ, hc, (DecisionMap.sat_cons.mp h).2, (holds_ctor (DecisionMap.sat_cons.mp h).1).1⟩

/-- A model gives a decided unknown its constructor. -/
theorem head_of_decision (hD : D.WellScoped) {i : ID} (hi : D.Reach [] i) {k a : Nat}
    (h : D.decision i = some (.ctor k a)) {σ : Valuation} (hc : Coherent σ) (hs : σ ⊨ D) :
    (σ i).index = k ∧ (σ i).arity = a := by
  have := holds_ctor (hs _ (lookup_mem h))
  rwa [Reach.canon_eq hD hc hs hi] at this

/-- **The decision is what the models say**: a constructor that every model gives is decided. -/
theorem decision_of_head (hD : D.WellScoped) {i : ID} (hi : D.Reach [] i) {k a : Nat}
    (h : ∀ σ, Coherent σ → (σ ⊨ D) → (σ i).index = k ∧ (σ i).arity = a) : D.decision i = some (.ctor k a) := by
  cases e : D.decision i with
  | none =>
    obtain ⟨σ, hc, hs, x⟩ := free_model hD (Reach.scoped_canon hD rfl hi) e (k + 1)
    rw [Reach.canon_eq hD hc hs hi, (h σ hc hs).1] at x
    omega
  | some d => cases d with
    | alias j => exact absurd e (lookup_canon_ne_alias hD i j)
    | ctor k' a' =>
      obtain ⟨σ, hc, hs⟩ := exists_model hD
      have x := head_of_decision hD hi e hc hs
      have y := h σ hc hs
      rw [← x.1, ← x.2, y.1, y.2]

/-- Two unknowns, one reachable in each map, that are equal in every model. -/
structure Cross (D E : DecisionMap) (i j : ID) : Prop where
  left : D.Reach [] i
  right : E.Reach [] j
  equal : ∀ σ, Coherent σ → (σ ⊨ D) → σ i = σ j

theorem Cross.symm (h : SameModels D E) {i j : ID} (x : Cross D E i j) : Cross E D j i :=
  ⟨x.right, x.left, fun σ c s => (x.equal σ c ((h.models σ c).mpr s)).symm⟩

theorem same_symm (h : SameModels D E) : SameModels E D := ⟨h.right, h.left, fun σ c => (h.models σ c).symm⟩

/-- **Maps with the same models decide equal unknowns alike.** -/
theorem Cross.decision (h : SameModels D E) {i j : ID} (x : Cross D E i j) : D.decision i = E.decision j := by
  have one : ∀ {D E : DecisionMap} {i j : ID}, SameModels D E → Cross D E i j → ∀ {k a},
      D.decision i = some (.ctor k a) → E.decision j = some (.ctor k a) := by
    intro D E i j h x k a e
    refine decision_of_head h.right x.right fun σ c s => ?_
    have s := (h.models σ c).mpr s
    rw [← x.equal σ c s]
    exact head_of_decision h.left x.left e c s
  cases e : D.decision i with
  | some d => cases d with
    | alias j => exact absurd e (lookup_canon_ne_alias h.left i j)
    | ctor k a => exact (one h x e).symm
  | none => cases e' : E.decision j with
    | none => rfl
    | some d => cases d with
      | alias j' => exact absurd e' (lookup_canon_ne_alias h.right j j')
      | ctor k a => rw [one (same_symm h) (x.symm h) e'] at e; cases e

/-- The representatives of equal unknowns are equal in every model. They may be different names. -/
theorem Cross.canon (h : SameModels D E) {i j : ID} (x : Cross D E i j) : Cross D E (D.canon i) (E.canon j) :=
  ⟨ScopedIn.reach h.left (Reach.scoped_canon h.left rfl x.left),
    ScopedIn.reach h.right (Reach.scoped_canon h.right rfl x.right), fun σ c s => by
      rw [Reach.canon_eq h.left c s x.left, Reach.canon_eq h.right c ((h.models σ c).mp s) x.right]
      exact x.equal σ c s⟩

/-- The arguments of equal unknowns are equal. -/
theorem Cross.child (h : SameModels D E) {i j : ID} (x : Cross D E i j) {k a t : Nat}
    (e : D.decision i = some (.ctor k a)) (ht : t < a) : Cross D E (.arg t i) (.arg t j) :=
  ⟨⟨x.left, .inl ⟨k, a, e, ht⟩⟩, ⟨x.right, .inl ⟨k, a, (x.decision h).symm.trans e, ht⟩⟩, fun σ c s => by
    have hi := (head_of_decision h.left x.left e c s).2
    have q := x.equal σ c s
    have p := c.getElem? (i := i) (t := t) (by omega)
    rw [q, c.getElem? (i := j) (t := t) (by rw [← q]; omega)] at p
    exact (Option.some.inj p).symm⟩

/-- An undecided class gets the same constructor on both sides, under whichever name. -/
theorem cons_same (h : SameModels D E) {c d : ID} (x : Cross D E c d) (hc : D.ScopedIn c) (hd : E.ScopedIn d)
    (n : D.lookup c = none) (m : E.lookup d = none) (k a : Nat) :
    SameModels ((c, .ctor k a) :: D) ((d, .ctor k a) :: E) :=
  ⟨wellScoped_add_ctor h.left hc n k a, wellScoped_add_ctor h.right hd m k a, fun σ q => by
    simp only [DecisionMap.sat_cons]
    constructor
    · rintro ⟨p, s⟩
      refine ⟨?_, (h.models σ q).mp s⟩
      simp only [Decision.holds] at p ⊢
      rwa [← x.equal σ q s]
    · rintro ⟨p, s⟩
      have s := (h.models σ q).mpr s
      refine ⟨?_, s⟩
      simp only [Decision.holds] at p ⊢
      rwa [x.equal σ q s]⟩

/-- **A new entry excludes a model**: a well-scoped map with an entry that `D` lacks has fewer models than `D`. So whether
bindings grow a map doesn't depend on its representation. -/
theorem grow (hD : D.WellScoped) (hE : E.WellScoped) (sub : ∀ e ∈ D, e ∈ E) {e : ID × Decision} (he : e ∈ E)
    (hn : e ∉ D) : ∃ σ, Coherent σ ∧ (σ ⊨ D) ∧ ¬ (σ ⊨ E) := by
  -- An ID that `E` has in scope is in scope in `D`, or the first constructor that `D` lacks on its path is free in `D`.
  have scope : ∀ {i : ID}, E.ScopedIn i → D.ScopedIn i ∨ ∃ σ, Coherent σ ∧ (σ ⊨ D) ∧ ¬ (σ ⊨ E) := by
    intro i
    induction i with
    | prog _ => exact fun _ => .inl trivial
    | arg t p ih =>
      rintro ⟨hp, k, a, m, ht⟩
      rcases ih hp with hs | r
      · cases l : D.lookup p with
        | none =>
          obtain ⟨σ, c, s, x⟩ := free_model hD hs l (k + 1)
          exact .inr ⟨σ, c, s, fun s' => Nat.succ_ne_self k (x.symm.trans (index_of_mem m s'))⟩
        | some d =>
          have := (lookup_of_mem hE.nodup (sub _ (lookup_mem l))).symm.trans (lookup_of_mem hE.nodup m)
          cases this
          exact .inl ⟨hs, k, a, lookup_mem l, ht⟩
      · exact .inr r
  obtain ⟨i, d⟩ := e
  rcases scope (hE.keys _ he) with hi | r
  · cases l : D.lookup i with
    | some d' =>
      have := (lookup_of_mem hE.nodup (sub _ (lookup_mem l))).symm.trans (lookup_of_mem hE.nodup he)
      cases this
      exact absurd (lookup_mem l) hn
    | none => cases d with
      | ctor k a =>
        obtain ⟨σ, c, s, x⟩ := free_model hD hi l (k + 1)
        exact ⟨σ, c, s, fun s' => Nat.succ_ne_self k (x.symm.trans (index_of_mem he s'))⟩
      | alias j =>
        rcases scope (hE.targets _ _ he) with hj | r
        · -- The class of `j` isn't `i`, since a rank decreases along the aliases of `E`.
          obtain ⟨r, hr⟩ := hE.acyclic
          have hrD : IsRank D r := ⟨fun _ _ m => hr.1 _ _ (sub _ m), fun _ _ _ m => hr.2 _ _ _ (sub _ m)⟩
          have ne : D.canon j ≠ i := fun q => by
            have x := canon_le_rank hD hrD hj
            have y := hr.1 _ _ he
            rw [q] at x; omega
          have rj := ScopedIn.reach hD hj
          have sj := Reach.scoped_canon hD rfl rj
          have done : ∀ {σ : Valuation}, Coherent σ → (σ ⊨ D) → (σ i).index ≠ (σ (D.canon j)).index →
              ∃ σ, Coherent σ ∧ (σ ⊨ D) ∧ ¬ (σ ⊨ E) := fun {σ} c s q =>
            ⟨σ, c, s, fun s' => q (by
              rw [Reach.canon_eq hD c s rj]; exact congrArg GTerm.index (Decision.holds_alias_iff.mp (s' _ he)))⟩
          cases l' : D.lookup (D.canon j) with
          | none =>
            have l₂ : DecisionMap.lookup ((i, Decision.ctor 1 0) :: D) (D.canon j) = none := by
              simp only [DecisionMap.lookup, List.lookup]
              split
              · rename_i q; exact absurd (by simpa using q) ne
              · exact l'
            obtain ⟨σ, c, s, x⟩ := free_model (wellScoped_add_ctor hD hi l 1 0)
              (ScopedIn.mono (fun _ m => List.mem_cons_of_mem _ m) sj) l₂ 2
            exact done c (DecisionMap.sat_cons.mp s).2 (by rw [index_of_mem List.mem_cons_self s, x]; decide)
          | some d => cases d with
            | alias j' => exact absurd l' (lookup_canon_ne_alias hD j j')
            | ctor k a =>
              obtain ⟨σ, c, s, x⟩ := free_model hD hi l (k + 1)
              exact done c s (by rw [index_of_mem (lookup_mem l') s, x]; exact Nat.succ_ne_self k)
        · exact r
  · exact r

/-- Bindings grow a map exactly when some model of it doesn't satisfy them. -/
theorem length_iff (hD : D.WellScoped) (hE : E.WellScoped) (h : Extends E D) :
    E.length = D.length ↔ ∀ σ, Coherent σ → (σ ⊨ D) → (σ ⊨ E) := by
  constructor
  · intro q σ _ s; rwa [Extends.eq_of_length h q]
  · intro all
    obtain ⟨l, rfl⟩ := h
    cases l with
    | nil => rfl
    | cons e l =>
      have hn : e ∉ D := fun m => by
        have := hE.nodup
        rw [List.cons_append, List.map_cons, List.nodup_cons] at this
        exact this.1 (List.mem_map_of_mem (List.mem_append_right _ m))
      obtain ⟨σ, c, s, x⟩ := grow hD hE (fun _ m => List.mem_append_right _ m) List.mem_cons_self hn
      exact absurd (all σ c s) x

end Models

/-! ## The relation that a step keeps -/

/-- **The operational relation**: the maps have the same models, each key is logged once, and the logs give the same atom at
each key. Nothing is asked of the atoms' references. -/
structure SameBranch (b c : Branch) : Prop where
  maps : SameModels b.map c.map
  left : (b.log.map Prod.fst).Nodup
  right : (c.log.map Prod.fst).Nodup
  look : ∀ g, b.log.lookup g = c.log.lookup g

theorem mem_of_look : ∀ {A : AtomLog} {g : ID} {a : LinAtom}, A.lookup g = some a → (g, a) ∈ A
  | (k, d) :: A, g, a, h => by
    simp only [List.lookup] at h
    split at h
    · rename_i q; cases h; rw [show g = k by simpa using q]; exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (mem_of_look h)

theorem look_of_mem : ∀ {A : AtomLog} {g : ID} {a : LinAtom}, (A.map Prod.fst).Nodup → (g, a) ∈ A → A.lookup g = some a
  | (k, d) :: A, g, a, n, h => by
    have ⟨n₁, n₂⟩ := List.nodup_cons.mp n
    simp only [List.lookup]
    rcases List.mem_cons.mp h with q | m
    · cases q; simp
    · split
      · rename_i q
        exact absurd (List.mem_map_of_mem (f := Prod.fst) m) (by rw [show g = k by simpa using q]; exact n₁)
      · exact look_of_mem n₂ m

namespace SameBranch

variable {b c : Branch}

theorem refl (h : b.map.WellScoped) (n : (b.log.map Prod.fst).Nodup) : SameBranch b b :=
  ⟨⟨h, h, fun _ _ => .rfl⟩, n, n, fun _ => rfl⟩

/-- A valid branch of the search may be replaced by itself. -/
theorem of_valid {S : TypingCtx} (h : b.Valid S) : SameBranch b b := refl h.ws h.keys

theorem symm (h : SameBranch b c) : SameBranch c b := ⟨same_symm h.maps, h.right, h.left, fun g => (h.look g).symm⟩

theorem trans {d : Branch} (h : SameBranch b c) (k : SameBranch c d) : SameBranch b d :=
  ⟨⟨h.maps.left, k.maps.right, fun σ q => (h.maps.models σ q).trans (k.maps.models σ q)⟩, h.left, k.right,
    fun g => (h.look g).trans (k.look g)⟩

/-- The logs hold under the same valuations, any at all. -/
theorem atoms (h : SameBranch b c) (σ : Valuation) : b.log.AllTrue σ ↔ c.log.AllTrue σ :=
  ⟨fun t e m => t e (mem_of_look ((h.look _).trans (look_of_mem h.right m))),
    fun t e m => t e (mem_of_look ((h.look _).symm.trans (look_of_mem h.left m)))⟩

/-- **It implies joint agreement.** -/
theorem joint (h : SameBranch b c) : SameJoint b c :=
  ⟨h.maps.left, h.maps.right, fun σ k => and_congr (h.maps.models σ k) (h.atoms σ)⟩

/-- So the meaning that the search's theorems use, `Branch.Holds`, is the same too. -/
theorem holds (h : SameBranch b c) (S : TypingCtx) (σ : Valuation) : b.Holds S σ ↔ c.Holds S σ :=
  ⟨fun ⟨k, w, s, t⟩ => ⟨k, w, (h.maps.models σ k).mp s, (h.atoms σ).mp t⟩,
    fun ⟨k, w, s, t⟩ => ⟨k, w, (h.maps.models σ k).mpr s, (h.atoms σ).mpr t⟩⟩

/-- Both refuse the bindings, or both succeed with related branches. The logs play no part. -/
theorem addBinds (h : SameBranch b c) {bs : Binds} (hb : BindsWS' b.map bs) (hc : BindsWS' c.map bs) :
    Both (fun D E => SameBranch ⟨D, b.log⟩ ⟨E, c.log⟩) (b.map.addBinds bs) (c.map.addBinds bs) := by
  have := h.maps.addBinds hb hc
  revert this
  cases b.map.addBinds bs <;> cases c.map.addBinds bs <;> intro this
  · trivial
  · exact this.elim
  · exact this.elim
  · exact ⟨this, h.left, h.right, h.look⟩

/-- **Appending a common atom under a common fresh key.** Fresh on one side is fresh on the other. -/
theorem append (h : SameBranch b c) {g : ID} (n : b.log.lookup g = none) (a : LinAtom) :
    SameBranch ⟨b.map, (g, a) :: b.log⟩ ⟨c.map, (g, a) :: c.log⟩ :=
  ⟨h.maps, List.nodup_cons.mpr ⟨lookup_none_not_mem n, h.left⟩,
    List.nodup_cons.mpr ⟨lookup_none_not_mem ((h.look g).symm.trans n), h.right⟩, fun i => by
      simp only [List.lookup]
      split
      · rfl
      · exact h.look i⟩

end SameBranch

/-! ## One probe -/

/-- Values of the same shape, whose holes are undecided and equal in every model. -/
inductive SameValue (D E : DecisionMap) : N.L → N.L → Prop where
  | zero : SameValue D E .zero .zero
  | succ {v w : N.L} : SameValue D E v w → SameValue D E (.succ v) (.succ w)
  | hole {c d : ID} : Cross D E c d → D.lookup c = none → E.lookup d = none → SameValue D E (.hole c) (.hole d)

/-- They mean the same number under every model. -/
theorem SameValue.sem {D E : DecisionMap} {v w : N.L} (h : SameValue D E v w) {σ : Valuation} (c : Coherent σ) (s : σ ⊨ D) :
    N.L.sem σ v = N.L.sem σ w := by
  induction h with
  | zero => rfl
  | succ _ ih => simp only [N.L.sem, ih]
  | hole x _ _ => simp only [N.L.sem, x.equal σ c s]

/-- **The same probe up to representatives.** The first ID of an `assume` isn't compared: the step doesn't read it. -/
inductive SameProbe (D E : DecisionMap) : BProbe N.L → BProbe N.L → Prop where
  | value {v w : N.L} : SameValue D E v w → SameProbe D E (.value v) (.value w)
  | fail : SameProbe D E .fail .fail
  | cut : SameProbe D E .cut .cut
  | need {c d : ID} (ars : List Nat) : Cross D E c d → D.ScopedIn c → E.ScopedIn d → D.lookup c = none → E.lookup d = none →
      SameProbe D E (.need c ars) (.need d ars)
  | assume {i j : ID} {D' E' : DecisionMap} : SameModels D' E' → SameProbe D E (.assume i D') (.assume j E')
  | post (g : ID) (a : LinAtom) : SameProbe D E (.post g a) (.post g a)
  | clash (g : ID) (a : LinAtom) : SameProbe D E (.clash g a) (.clash g a)

section Probe

variable {D E : DecisionMap}

theorem SameProbe.succ {p q : BProbe N.L} (h : SameProbe D E p q) : SameProbe D E (p.map .succ) (q.map .succ) := by
  cases h with
  | value v => exact .value v.succ
  | fail => exact .fail
  | cut => exact .cut
  | need ars x a b c d => exact .need ars x a b c d
  | assume m => exact .assume m
  | post g a => exact .post g a
  | clash g a => exact .clash g a

/-- Equal unknowns resolve alike. The fuel of each side is the length of its own map, and it never runs out: a rank of the
map bounds the walk. -/
theorem resolve_same (h : SameModels D E) {r s : ID → Nat} (hr : IsRank D r) (hs : IsRank E s) :
    ∀ (f g : Nat) {i j : ID}, Cross D E i j → r (D.canon i) < f → s (E.canon j) < g →
      SameProbe D E (.lift (N.L.resolve D f i)) (.lift (N.L.resolve E g j))
  | 0, _, _, _, _, l, _ => absurd l (Nat.not_lt_zero _)
  | _ + 1, 0, _, _, _, _, l => absurd l (Nat.not_lt_zero _)
  | f + 1, g + 1, i, j, x, l, l' => by
    have q := x.decision h
    simp only [DecisionMap.decision] at q
    have y := x.canon h
    simp only [N.L.resolve, ← q]
    split
    · rename_i n; exact .value (.hole y n (q ▸ n))
    · exact .value .zero
    · rename_i e
      have m := lookup_mem e
      have m' := lookup_mem (q ▸ e)
      have sc : D.ScopedIn (.arg 0 (D.canon i)) := ⟨h.left.keys _ m, 1, 1, m, Nat.zero_lt_one⟩
      have sc' : E.ScopedIn (.arg 0 (E.canon j)) := ⟨h.right.keys _ m', 1, 1, m', Nat.zero_lt_one⟩
      have down := resolve_same h hr hs f g (x.child h e Nat.zero_lt_one)
        (by rw [canon_arg_decided h.left e Nat.zero_lt_one]
            have := canon_le_rank h.left hr sc; have := hr.2 _ _ _ m 0 Nat.zero_lt_one; omega)
        (by rw [canon_arg_decided h.right (q ▸ e) Nat.zero_lt_one]
            have := canon_le_rank h.right hs sc'; have := hs.2 _ _ _ m' 0 Nat.zero_lt_one; omega)
      simp only [ID.child, ← BProbe.lift_map]
      exact down.succ
    · exact .fail

/-- A guard's bindings hold in both maps, or fail in both, or extend both. -/
theorem check_same (h : SameModels D E) {bs : Binds} (hD : BindsWS' D bs) (hE : BindsWS' E bs) :
    (checkConstraint D (.bind bs) = .ok ∧ checkConstraint E (.bind bs) = .ok) ∨
    (checkConstraint D (.bind bs) = .bad ∧ checkConstraint E (.bind bs) = .bad) ∨
    ∃ i j D' E', checkConstraint D (.bind bs) = .missing i D' ∧ checkConstraint E (.bind bs) = .missing j E' ∧
      SameModels D' E' := by
  have both := h.addBinds hD hE
  simp only [checkConstraint]
  cases e : D.addBinds bs with
  | none => cases e' : E.addBinds bs with
    | none => exact .inr (.inl ⟨rfl, rfl⟩)
    | some _ => rw [e, e'] at both; exact both.elim
  | some D' => cases e' : E.addBinds bs with
    | none => rw [e, e'] at both; exact both.elim
    | some E' =>
      rw [e, e'] at both
      have both : SameModels D' E' := both
      have x := addBinds_extends e
      have x' := addBinds_extends e'
      have q : D'.length = D.length ↔ E'.length = E.length :=
        (length_iff h.left both.left x).trans <| .trans
          ⟨fun k σ c s => (both.models σ c).mp (k σ c ((h.models σ c).mpr s)),
            fun k σ c s => (both.models σ c).mpr (k σ c ((h.models σ c).mp s))⟩ (length_iff h.right both.right x').symm
      by_cases l : D'.length = D.length
      · simp only [l, q.mp l, ite_true]; exact .inl ⟨trivial, trivial⟩
      · have l' : ¬ E'.length = E.length := fun k => l (q.mpr k)
        simp only [l, l', ite_false]
        cases D' with
        | nil => exact absurd (Nat.le_antisymm (Nat.zero_le _) x.length_le) l
        | cons d D' => cases E' with
          | nil => exact absurd (Nat.le_antisymm (Nat.zero_le _) x'.length_le) l'
          | cons d' E' => exact .inr (.inr ⟨_, _, _, _, rfl, rfl, both⟩)

/-- **One probe.** Related branches give a good `N.L` term the same probe, up to representatives. -/
theorem probe_same {b c : Branch} (h : SameBranch b c) {Γ : Scope} {t : N.L} (ht : N.L.Good Γ t) :
    ScopeIn b.map Γ → ScopeIn c.map Γ → SameProbe b.map c.map (N.L.bprobe b t) (N.L.bprobe c t) := by
  have cross : ∀ {Γ : Scope} {i : ID}, InScope Γ i → ScopeIn b.map Γ → ScopeIn c.map Γ → Cross b.map c.map i i :=
    fun hi s s' => ⟨hi.reach s, hi.reach s', fun _ _ _ => rfl⟩
  induction ht with
  | zero => exact fun _ _ => .value .zero
  | succ _ ih => exact fun s s' => (ih s s').succ
  | @choice Γ i ars alts hi _ ih =>
    intro s s'
    have x := cross hi s s'
    have q := x.decision h.maps
    simp only [DecisionMap.decision] at q
    simp only [N.L.bprobe, ← q]
    split
    · rename_i n
      exact .need ars (x.canon h.maps) (Reach.scoped_canon h.maps.left rfl x.left)
        (Reach.scoped_canon h.maps.right rfl x.right) n (q ▸ n)
    · rename_i d l
      split
      · rename_i k p
        cases d with
        | alias _ => cases p
        | ctor k' a =>
          simp only [Decision.pick] at p
          split at p
          · rename_i n
            cases p
            refine ih k a n ?_ ?_ <;> intro p b m <;> rcases List.mem_cons.mp m with e | m
            · cases e; exact ⟨k, l⟩
            · exact s _ _ m
            · cases e; exact ⟨k, q.symm.trans l⟩
            · exact s' _ _ m
          · cases p
      · exact .fail
  | fail => exact fun _ _ => .fail
  | @hole Γ i hi =>
    intro s s'
    obtain ⟨r₀, hr₀⟩ := h.maps.left.acyclic
    obtain ⟨r, hr, l⟩ := exists_bounded_rank hr₀
    obtain ⟨u₀, hu₀⟩ := h.maps.right.acyclic
    obtain ⟨u, hu, l'⟩ := exists_bounded_rank hu₀
    exact resolve_same h.maps hr hu _ _ (cross hi s s') (Nat.lt_succ_of_le (l _)) (Nat.lt_succ_of_le (l' _))
  | @guard Γ g c' x hg _ ih =>
    intro s s'
    cases c' with
    | bind bs =>
      simp only [N.L.bprobe]
      rcases check_same h.maps (hg.2 bs rfl _ h.maps.left s) (hg.2 bs rfl _ h.maps.right s') with
        ⟨e, e'⟩ | ⟨e, e'⟩ | ⟨i, j, D', E', e, e', m⟩
      · rw [e, e']; exact ih s s'
      · rw [e, e']; exact .fail
      · rw [e, e']; exact .assume m
    | atom a =>
      simp only [N.L.bprobe, ← h.look g]
      split
      · exact .post g a
      · split
        · exact ih s s'
        · exact .clash g a
  | cut => exact fun _ _ => .cut

end Probe

/-! ## One step -/

/-- Two lists of the same length, related place by place: the same order and the same repetitions. -/
inductive Pointwise {α β : Type} (R : α → β → Prop) : List α → List β → Prop where
  | nil : Pointwise R [] []
  | cons {x : α} {y : β} {l : List α} {m : List β} : R x y → Pointwise R l m → Pointwise R (x :: l) (y :: m)

namespace Pointwise

variable {α β : Type} {R : α → β → Prop}

theorem append {l l' : List α} {m m' : List β} (h : Pointwise R l m) (h' : Pointwise R l' m') :
    Pointwise R (l ++ l') (m ++ m') := by
  induction h with
  | nil => exact h'
  | cons r _ ih => exact .cons r ih

theorem reverse {l : List α} {m : List β} (h : Pointwise R l m) : Pointwise R l.reverse m.reverse := by
  induction h with
  | nil => exact .nil
  | cons r _ ih => rw [List.reverse_cons, List.reverse_cons]; exact ih.append (.cons r .nil)

theorem length {l : List α} {m : List β} (h : Pointwise R l m) : l.length = m.length := by
  induction h with
  | nil => rfl
  | cons _ _ ih => exact congrArg (· + 1) ih

end Pointwise

section Step

variable (S : TypingCtx)

/-- Both prepare the post, with related maps, or both refuse it for one reason. -/
inductive SamePrep (R : DecisionMap → DecisionMap → Prop) : Prep → Prep → Prop where
  | ok {D E : DecisionMap} : R D E → SamePrep R (.ok D) (.ok E)
  | refused (r : RefusalReason) : SamePrep R (.refused r) (.refused r)

/-- The walk to one reference opens the same single-constructor parents, at any ID. The reference needn't be reachable, and
the maps needn't be typed. -/
theorem prepareID_same : ∀ (x : ID) {D E : DecisionMap}, SameModels D E →
    SamePrep (fun D' E' => SameModels D' E' ∧ D'.Reach [] x ∧ E'.Reach [] x) (prepareID S x D) (prepareID S x E)
  | .prog _, _, _, h => .ok ⟨h, trivial, trivial⟩
  | .arg t p, D, E, h => by
    have ih := prepareID_same p h
    simp only [prepareID]
    generalize prepareID S p D = u at ih
    generalize prepareID S p E = v at ih
    cases ih with
    | refused r => exact .refused r
    | @ok D₁ E₁ r =>
      obtain ⟨m, rD, rE⟩ := r
      have x : Cross D₁ E₁ p p := ⟨rD, rE, fun _ _ _ => rfl⟩
      have q := x.decision m
      simp only [← q]
      split
      · rename_i k a e
        split
        · rename_i ht; exact .ok ⟨m, ⟨rD, .inl ⟨k, a, e, ht⟩⟩, ⟨rE, .inl ⟨k, a, q ▸ e, ht⟩⟩⟩
        · exact .refused _
      · exact .refused _
      · rename_i e
        split
        · rename_i a _
          split
          · rename_i ht
            have sD := Reach.scoped_canon m.left rfl rD
            have sE := Reach.scoped_canon m.right rfl rE
            have m₂ := cons_same m (x.canon m) sD sE e (q.symm.trans e) 0 a
            have opened : ∀ {F : DecisionMap}, F.WellScoped → F.Reach [] p →
                DecisionMap.WellScoped ((F.canon p, .ctor 0 a) :: F) →
                DecisionMap.Reach ((F.canon p, .ctor 0 a) :: F) [] (.arg t p) := by
              intro F w r w₂
              have r₂ := Reach.extends w w₂ (fun _ m => List.mem_cons_of_mem _ m) r
              refine ⟨r₂, .inl ⟨0, a, decision_of_head w₂ r₂ fun σ c s => ?_, ht⟩⟩
              have := holds_ctor (DecisionMap.sat_cons.mp s).1
              rwa [Reach.canon_eq w c (DecisionMap.sat_cons.mp s).2 r] at this
            exact .ok ⟨m₂, opened m.left rD m₂.left, opened m.right rE m₂.right⟩
          · exact .refused _
        · exact .refused _

theorem prepareRefs_same : ∀ (xs : List ID) {D E : DecisionMap}, SameModels D E →
    SamePrep SameModels (prepareRefs S xs D) (prepareRefs S xs E)
  | [], _, _, h => .ok h
  | x :: xs, D, E, h => by
    have one := prepareID_same S x h
    simp only [prepareRefs]
    generalize prepareID S x D = u at one
    generalize prepareID S x E = v at one
    cases one with
    | refused r => exact .refused r
    | ok r => exact prepareRefs_same xs r.1

/-- **Preparing a post**: the same refusal, or maps that stay related. -/
theorem preparePost_same {D E : DecisionMap} (h : SameModels D E) (a : LinAtom) :
    SamePrep SameModels (preparePost S D a) (preparePost S E a) := by
  have := prepareRefs_same S a.refs h
  simp only [preparePost]
  generalize prepareRefs S a.refs D = u at this
  generalize prepareRefs S a.refs E = v at this
  cases this with
  | refused r => exact .refused r
  | ok m =>
    cases a.refs.all fun x => typeCodeOf S x == some .nat with
    | true => exact .ok m
    | false => exact .refused _

/-- The children of a choice, alternative by alternative. -/
theorem branchMaps_same {b c : Branch} (h : SameBranch b c) {i j : ID} (x : Cross b.map c.map i j) (hi : b.map.ScopedIn i)
    (hj : c.map.ScopedIn j) (n : b.map.lookup i = none) (m : c.map.lookup j = none) : ∀ (k : Nat) (ars : List Nat),
    Pointwise SameBranch ((branchMaps i b.map k ars).map fun D => ⟨D, b.log⟩) ((branchMaps j c.map k ars).map fun D => ⟨D, c.log⟩)
  | _, [] => .nil
  | k, a :: ars => .cons ⟨cons_same h.maps x hi hj n m k a, h.left, h.right, h.look⟩ (branchMaps_same h x hi hj n m (k + 1) ars)

/-- **What the step decides**: the children, place by place, and the refusal with its key and reason. -/
structure SameDecision (d e : List Branch × Option Refusal) : Prop where
  children : Pointwise SameBranch d.1 e.1
  refusal : d.2 = e.2

/-- **One step of the search keeps the relation.** For a good closed `N.L` term, the two branches give the same probe up to
representatives, the same refusal, and children related place by place, so no child is lost, added or merged. -/
theorem step_same {b c : Branch} (h : SameBranch b c) {t : N.L} (ht : N.L.Good [] t) :
    SameProbe b.map c.map (BranchProbe.bprobe b t) (BranchProbe.bprobe c t) ∧
    SameDecision (bdecide S b (BranchProbe.bprobe b t)) (bdecide S c (BranchProbe.bprobe c t)) := by
  have p : SameProbe b.map c.map (N.L.bprobe b t) (N.L.bprobe c t) :=
    probe_same h ht (fun _ _ m => nomatch m) (fun _ _ m => nomatch m)
  refine ⟨p, ?_⟩
  have fresh : ∀ g a, N.L.bprobe b t = .post g a → b.log.lookup g = none := fun g a e => post_fresh b t e
  show SameDecision (bdecide S b (N.L.bprobe b t)) (bdecide S c (N.L.bprobe c t))
  generalize N.L.bprobe b t = u at p fresh
  generalize N.L.bprobe c t = v at p
  cases p with
  | value _ => exact ⟨.nil, rfl⟩
  | fail => exact ⟨.nil, rfl⟩
  | cut => exact ⟨.nil, rfl⟩
  | need ars x hi hj n m => exact ⟨branchMaps_same h x hi hj n m 0 ars, rfl⟩
  | assume m => exact ⟨.cons ⟨m, h.left, h.right, h.look⟩ .nil, rfl⟩
  | clash g a => exact ⟨.nil, rfl⟩
  | post g a =>
    have r := preparePost_same S h.maps a
    simp only [bdecide]
    generalize preparePost S b.map a = u at r
    generalize preparePost S c.map a = v at r
    cases r with
    | refused r => exact ⟨.nil, rfl⟩
    | ok m =>
      have h' : SameBranch ⟨_, b.log⟩ ⟨_, c.log⟩ := ⟨m, h.left, h.right, h.look⟩
      exact ⟨.cons (h'.append (fresh g a rfl) a) .nil, rfl⟩

/-! ## A round: the step repeated -/

/-- Answers found at related branches, with values that mean the same. -/
structure SameAnswer (x y : BAnswer N.L) : Prop where
  value : SameValue x.branch.map y.branch.map x.value y.value
  branch : SameBranch x.branch y.branch

/-- Results of two rounds: the answers place by place, and equal flags, refusals and node counts. -/
structure SameResult (r s : BResult N.L) : Prop where
  answers : Pointwise SameAnswer r.answers s.answers
  flags : r.flags = s.flags
  refused : r.refused = s.refused
  nodes : r.nodes = s.nodes

/-- One visit records alike and gives related children. -/
theorem visit_same {b c : Branch} (h : SameBranch b c) {t : N.L} (ht : N.L.Good [] t) {r s : BResult N.L}
    (q : SameResult r s) : Pointwise SameBranch (bvisit S t b r).1 (bvisit S t c s).1 ∧
      SameResult (bvisit S t b r).2 (bvisit S t c s).2 := by
  obtain ⟨p, d⟩ := step_same S h ht
  refine ⟨d.children, ?_⟩
  simp only [bvisit]
  rw [← d.refusal]
  generalize (bdecide S b (BranchProbe.bprobe b t)).2 = o
  generalize BranchProbe.bprobe b t = u at p
  generalize BranchProbe.bprobe c t = v at p
  obtain ⟨a, f, e, n⟩ := q
  cases p <;> simp only [bnote, f, e, n]
  case value v => exact ⟨.cons ⟨v, h⟩ a, rfl, rfl, rfl⟩
  all_goals exact ⟨a, rfl, rfl, rfl⟩

/-- **A round from related frontiers.** The queue is related place by place, so a sibling that waits, or that the budget never
reaches, must be related from the start (`Cleap.Tests.REP10Branch.sibling_needed`). -/
theorem bbfs_same {t : N.L} (ht : N.L.Good [] t) : ∀ (k : Nat) {F F' B B' : List Branch} {r s : BResult N.L},
    Pointwise SameBranch F F' → Pointwise SameBranch B B' → SameResult r s →
      SameResult (bbfs S t k F B r) (bbfs S t k F' B' s)
  | 0, _, _, _, _, _, _, f, b, q => by
    cases f <;> cases b <;> simp only [bbfs]
    · exact q
    all_goals exact ⟨q.answers, by rw [q.flags], q.refused, q.nodes⟩
  | k + 1, _, _, _, _, _, _, f, b, q => by
    cases f with
    | cons h f =>
      have v := visit_same S h ht q
      exact bbfs_same ht k f (v.1.reverse.append b) v.2
    | nil =>
      have b := b.reverse
      simp only [bbfs]
      revert b
      generalize List.reverse _ = B
      generalize List.reverse _ = B'
      intro b
      cases b with
      | nil => exact q
      | cons h f =>
        have v := visit_same S h ht q
        exact bbfs_same ht k f v.1.reverse v.2

/-- **The client theorem.** A round that starts from one branch may start from any related one. -/
theorem replace_branch {b c : Branch} (h : SameBranch b c) {t : N.L} (ht : N.L.Good [] t) (k : Nat) :
    SameResult (bbfs S t k [b] [] ⟨[], Flags.none, [], 0⟩) (bbfs S t k [c] [] ⟨[], Flags.none, [], 0⟩) :=
  bbfs_same S ht k (.cons h .nil) .nil ⟨.nil, rfl, rfl, rfl⟩

end Step

end Cleap.REP10
