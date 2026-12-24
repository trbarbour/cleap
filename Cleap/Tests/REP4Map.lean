import Cleap.Bridge.REP4Store
import KicsLean.Branch
import KicsLean.Capsule
import KicsLean.CountDerivations

/-!
# Cleap.Tests.REP4Map: the search's decision map as a store (step REP4)

doc/TASK-REP4.md, "Controls and decision" (what a constraint store needs besides lookups); the reviews of the Agda
steps (doc/REVIEW-CA8-CAF1.md §6, doc/REVIEW-AGDA-THROUGH-451.md §4). Nothing of the runtime changes: this
module reads `KicsLean.DecisionMap` and proves what the relations of the model say about it.

* `SameEntries`: no key twice, and equal raw lookups. **Then the maps are rearrangements of each other**
  (`SameEntries.perm`, by the model's `perm_of_agree`), so the length, `hasAlias`, `canon` and `decision` are equal, and
  `addBinds` keeps the relation (`SameEntries.addBinds`). So it also keeps the absence of shadows.
* Without that premise raw lookups don't suffice: `hasAlias` sees a shadowed alias, and the fuel of `canon` counts
  shadowed entries.
* **Raw lookups are too fine**: `i := j` and `j := i` differ as entries and have the same models.
* `SameModels` is the relation that ignores the direction, and `addBinds` keeps it (`SameModels.addBinds`).
* **They are too coarse for a branch**, whose log of atoms isn't in the map (`log_unseen`); and so are the values that each
  unknown may take by itself (`alone_agree`, `alone_lost`).
-/

namespace Cleap.Tests.REP4Map

open KicsLean KicsLean.DecisionMap
open Cleap.REP4 (Distinct lists perm_of_agree)

def p (n : Nat) : ID := .prog [n]

/-! ## Equal entries -/

/-- The lookup of the decision map is the model's. -/
theorem lookup_find : ∀ (D : DecisionMap) (i : ID), D.lookup i = Cleap.REP4.find D i
  | [], _ => rfl
  | (j, d) :: D, i => by
    have ih := lookup_find D i
    simp only [DecisionMap.lookup, List.lookup, Cleap.REP4.find] at ih ⊢
    split
    · rename_i h; rw [ite_eq_left (by simpa using h)]
    · rename_i h; rw [ite_eq_right (by simpa using h)]; exact ih

/-- No key twice on either side, and equal raw lookups. -/
structure SameEntries (D E : DecisionMap) : Prop where
  left : (D.map Prod.fst).Nodup
  right : (E.map Prod.fst).Nodup
  look : ∀ i, D.lookup i = E.lookup i

namespace SameEntries

variable {D E : DecisionMap}

/-- **They are rearrangements of each other.** -/
theorem perm (h : SameEntries D E) : D.Perm E :=
  perm_of_agree h.left h.right fun i => (lookup_find D i).symm.trans ((h.look i).trans (lookup_find E i))

theorem length (h : SameEntries D E) : D.length = E.length := h.perm.length_eq

theorem hasAlias (h : SameEntries D E) : D.hasAlias = E.hasAlias := by
  rw [Bool.eq_iff_iff]
  simp only [DecisionMap.hasAlias, List.any_eq_true, h.perm.mem_iff]

theorem canonF_eq (h : SameEntries D E) : ∀ f i, D.canonF f i = E.canonF f i
  | 0, _ => rfl
  | f + 1, i => by
    have look : ∀ r, D.canonLook (D.canonF f) r = E.canonLook (E.canonF f) r := fun r => by
      simp only [canonLook, h.look r]
      split
      · exact canonF_eq h f _
      · rfl
    show D.canonStep (D.canonF f) i = E.canonStep (E.canonF f) i
    induction i with
    | prog _ => exact look _
    | arg t i ih => simp only [canonStep, ih]; exact look _

theorem canon (h : SameEntries D E) (i : ID) : D.canon i = E.canon i := by
  simp only [DecisionMap.canon, h.hasAlias, h.length, h.canonF_eq]

theorem decision (h : SameEntries D E) (i : ID) : D.decision i = E.decision i := by
  simp only [DecisionMap.decision, h.canon, h.look]

theorem occursF (h : SameEntries D E) (c : ID) : ∀ f j, D.occursF c f j = E.occursF c f j
  | 0, _ => rfl
  | f + 1, j => by
    simp only [DecisionMap.occursF, h.canon, h.look, h.occursF c f]

theorem occurs (h : SameEntries D E) (c j : ID) : D.occurs c j = E.occurs c j := by
  simp only [DecisionMap.occurs, h.length, h.occursF]

/-- An entry at an undecided key is added alike, and adds no shadow. -/
theorem cons (h : SameEntries D E) {i : ID} (n : D.lookup i = none) (d : Decision) :
    SameEntries ((i, d) :: D) ((i, d) :: E) := by
  have out : ∀ {F : DecisionMap}, F.lookup i = none → i ∉ F.map Prod.fst := fun n m =>
    let ⟨(_, d), m, e⟩ := List.mem_map.mp m
    lookup_none (d := d) n (e ▸ m)
  refine ⟨List.nodup_cons.mpr ⟨out n, h.left⟩, List.nodup_cons.mpr ⟨out (h.look i ▸ n), h.right⟩, fun j => ?_⟩
  simp only [DecisionMap.lookup, List.lookup]
  split
  · rfl
  · exact h.look j

end SameEntries

/-- Both operations refuse, or both succeed with maps that are related. -/
def Both (R : DecisionMap → DecisionMap → Prop) : Option DecisionMap → Option DecisionMap → Prop
  | none, none => True
  | some D, some E => R D E
  | _, _ => False

namespace SameEntries

variable {D E : DecisionMap}

theorem aliasArgs {rec rec' : DecisionMap → ID → ID → Option DecisionMap}
    (hr : ∀ D E i j, SameEntries D E → Both SameEntries (rec D i j) (rec' E i j)) (ci cj : ID) :
    ∀ (ts : List Nat) {D E}, SameEntries D E →
      Both SameEntries (DecisionMap.aliasArgs rec ci cj ts D) (DecisionMap.aliasArgs rec' ci cj ts E)
  | [], _, _, h => h
  | t :: ts, D, E, h => by
    have b := hr D E (ci.child t) (cj.child t) h
    simp only [DecisionMap.aliasArgs]
    split <;> rename_i e <;> rw [e] at b <;> split <;> rename_i e' <;> rw [e'] at b
    · exact aliasArgs hr ci cj ts b
    · exact b.elim
    · exact b.elim
    · trivial

theorem addAliasF : ∀ (f : Nat) (D E : DecisionMap) (i j : ID), SameEntries D E →
    Both SameEntries (D.addAliasF f i j) (E.addAliasF f i j)
  | 0, _, _, _, _, _ => trivial
  | f + 1, D, E, i, j, h => by
    simp only [DecisionMap.addAliasF, ← h.canon, ← h.look, ← h.occurs]
    split
    · exact h
    · split
      · rename_i n; split
        · trivial
        · exact h.cons n _
      · rename_i n _; split
        · trivial
        · exact h.cons n _
      · split
        · exact aliasArgs (addAliasF f) _ _ _ h
        · trivial
      · trivial

theorem addBind (h : SameEntries D E) : ∀ b, Both SameEntries (D.addBind b) (E.addBind b)
  | (i, .ctor k a) => by
    simp only [DecisionMap.addBind, ← h.canon, ← h.look]
    split
    · rename_i n; exact h.cons n _
    · split
      · exact h
      · trivial
    · trivial
  | (i, .alias j) => by
    simp only [DecisionMap.addBind, ← h.length]
    exact addAliasF _ D E i j h

/-- **Adding bindings keeps the relation**, for any bindings at all. -/
theorem addBinds : ∀ (bs : Binds) {D E}, SameEntries D E → Both SameEntries (D.addBinds bs) (E.addBinds bs)
  | [], _, _, h => h
  | b :: bs, D, E, h => by
    have r := h.addBind b
    simp only [DecisionMap.addBinds]
    split <;> rename_i e <;> rw [e] at r <;> split <;> rename_i e' <;> rw [e'] at r
    · exact addBinds bs r
    · exact r.elim
    · exact r.elim
    · trivial

end SameEntries

/-- **The producers add no shadow.** `addBinds`, from any map without one: -/
theorem addBinds_nodup {D D' : DecisionMap} (h : (D.map Prod.fst).Nodup) {bs : Binds}
    (e : D.addBinds bs = some D') : (D'.map Prod.fst).Nodup := by
  have b := SameEntries.addBinds bs ⟨h, h, fun _ => rfl⟩
  rw [e] at b; exact b.left
/-- the children of a node of the search, which are maps grown from the node's: -/
example {α : Type} [Normalize α] [OpenSteps α] {t : α} {D D' : DecisionMap} (h : D' ∈ kids t D) (n : (D.map Prod.fst).Nodup) :
    (D'.map Prod.fst).Nodup := (kids_grows h).nodup n
/-- and the map of every answer that has a derivation. -/
example {α : Type} [Normalize α] [OpenSteps α] {t : α} {a : Answer α} (h : HasDerivation t a) : (a.map.map Prod.fst).Nodup := h.nodup
/-- Every branch that the search with constraints reaches is valid (`KicsLean.bbfs_valid`), so its map has none either. -/
example {S : TypingCtx} {b : Branch} (h : b.Valid S) : (b.map.map Prod.fst).Nodup := h.ws.nodup

/-! ## What a shadow would change -/

/-- `hasAlias` sees a shadowed alias, which no lookup returns. -/
def shadowed : DecisionMap := [(p 0, .ctor 0 0), (p 0, .alias (p 1))]
def plain : DecisionMap := [(p 0, .ctor 0 0)]
theorem shadow_agrees (i : ID) : plain.lookup i = shadowed.lookup i := by
  rw [lookup_find, lookup_find]; exact Cleap.REP4.hidden_agree (p 0) (Decision.ctor 0 0) (Decision.alias (p 1)) i
example : plain.hasAlias = false ∧ shadowed.hasAlias = true := by decide

/-- `canon` takes its fuel from the raw length. On a cycle, which `addBind` never makes, one shadowed entry more ends
the walk elsewhere. -/
def cycle : DecisionMap := [(p 0, .alias (p 1)), (p 1, .alias (p 0))]
def longer : DecisionMap := cycle ++ [(p 0, .alias (p 1))]
example : cycle.lookup (p 0) = longer.lookup (p 0) ∧ cycle.lookup (p 1) = longer.lookup (p 1) := by decide
example : cycle.canon (p 0) = p 1 ∧ longer.canon (p 0) = p 0 := by decide

/-! ## Too fine: the direction of an alias -/

def ij : DecisionMap := [(p 0, .alias (p 1))]
def ji : DecisionMap := [(p 1, .alias (p 0))]

/-- Both are what adding the one equation gives, written one way or the other. -/
example : addBinds [] [(p 0, .alias (p 1))] = some ij ∧ addBinds [] [(p 1, .alias (p 0))] = some ji := by decide
/-- The entries differ, and so does the representative that `canon` reports. -/
theorem directions_differ : ij.lookup (p 0) ≠ ji.lookup (p 0) ∧ ij.canon (p 0) = p 1 ∧ ji.canon (p 0) = p 0 := by decide
/-- The models are the same. -/
theorem directions_models (σ : Valuation) : (σ ⊨ ij) ↔ (σ ⊨ ji) := by
  simp only [Sat, ij, ji, List.mem_singleton, forall_eq, Decision.holds_alias_iff]
  exact eq_comm

/-! ## The relation by models -/

/-- Well-scoped maps with the same coherent models. -/
structure SameModels (D E : DecisionMap) : Prop where
  left : D.WellScoped
  right : E.WellScoped
  models : ∀ σ, Coherent σ → ((σ ⊨ D) ↔ (σ ⊨ E))

/-- **Adding bindings keeps it**: both refuse, or both succeed with the same models. The bindings must be well-scoped
for each map, as the search's are. -/
theorem SameModels.addBinds {D E : DecisionMap} (h : SameModels D E) {bs : Binds} (hD : BindsWS' D bs)
    (hE : BindsWS' E bs) : Both SameModels (D.addBinds bs) (E.addBinds bs) := by
  have some_iff : (∃ D', D.addBinds bs = some D') ↔ ∃ E', E.addBinds bs = some E' :=
    (addBinds_some_iff h.left hD).trans <| .trans
      ⟨fun ⟨σ, c, s, b⟩ => ⟨σ, c, (h.models σ c).mp s, b⟩, fun ⟨σ, c, s, b⟩ => ⟨σ, c, (h.models σ c).mpr s, b⟩⟩
      (addBinds_some_iff h.right hE).symm
  cases e : D.addBinds bs with
  | none => cases e' : E.addBinds bs with
    | none => trivial
    | some E' => obtain ⟨_, x⟩ := some_iff.mpr ⟨E', e'⟩; rw [e] at x; cases x
  | some D' => cases e' : E.addBinds bs with
    | none => obtain ⟨_, x⟩ := some_iff.mp ⟨D', e⟩; rw [e'] at x; cases x
    | some E' => exact ⟨addBinds_wellScoped h.left hD e, addBinds_wellScoped h.right hE e', fun σ c =>
        (addBinds_sat_iff h.left hD e c).trans
          ((and_congr_left fun _ => h.models σ c).trans (addBinds_sat_iff h.right hE e' c).symm)⟩

/-- It relates the two directions, which equal entries don't. -/
theorem directions : SameModels ij ji ∧ ¬ SameEntries ij ji :=
  ⟨⟨wellScoped_sound (by decide), wellScoped_sound (by decide), fun σ _ => directions_models σ⟩,
    fun h => directions_differ.1 (h.look _)⟩

/-! ## Too coarse: unknowns one at a time, and the log -/

/-- The value that `σ` gives everywhere: constructor `k` without arguments. -/
def const (k : Nat) : Valuation := fun _ => .app k []
def two (k l : Nat) : Valuation := fun i => .app (if i = p 0 then k else l) []
theorem two_coherent (k l : Nat) : Coherent (two k l) := fun _ _ h => absurd h (Nat.not_lt_zero _)

/-- Some model of the map gives `i` this value: all that a question about one unknown can learn. -/
def Possible (D : DecisionMap) (i : ID) (g : GTerm) : Prop := ∃ σ, Coherent σ ∧ (σ ⊨ D) ∧ σ i = g

/-- With and without the equation, each of the two unknowns may be `false` and may be `true`. -/
theorem alone_agree (k : Nat) (i : ID) : Possible ij i (.app k []) ∧ Possible [] i (.app k []) :=
  have c : Coherent (const k) := fun _ _ h => absurd h (Nat.not_lt_zero _)
  ⟨⟨const k, c, by simp only [Sat, ij, List.mem_singleton, forall_eq, Decision.holds_alias_iff]; rfl, rfl⟩,
    ⟨const k, c, by simp [Sat], rfl⟩⟩

/-- **The next binding shows the difference**: after `0 := true`, the other unknown may be `false` only without the
equation. So this relation isn't kept by `addBinds`. -/
theorem alone_lost : ¬ Possible ((p 0, .ctor 1 0) :: ij) (p 1) (.app 0 []) ∧
    Possible [(p 0, .ctor 1 0)] (p 1) (.app 0 []) := by
  constructor
  · rintro ⟨σ, _, s, e⟩
    simp only [Sat, ij, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq,
      Decision.holds_alias_iff, Decision.holds_ctor_iff] at s
    obtain ⟨⟨as, h, _⟩, h'⟩ := s
    rw [h', e] at h
    cases h
  · refine ⟨two 1 0, two_coherent 1 0, ?_, by decide⟩
    simp only [Sat, List.mem_singleton, forall_eq, Decision.holds_ctor_iff]
    exact ⟨[], by decide, rfl⟩

/-- `x = y` between numbers, as an atom of the log. -/
def equal : LinAtom := ⟨[(p 0, 1), (p 1, -1)], 0, .eq⟩

/-- The number 1 for the first unknown, and 0 for the second. -/
def oneZero : Valuation := fun i => if i = p 0 then .app 1 [.app 0 []] else .app 0 []
theorem oneZero_coherent : Coherent oneZero := fun i t h => by
  by_cases e : i = p 0
  · subst e
    have ht : t = 0 := Nat.lt_one_iff.mp h
    subst ht; rfl
  · have : (oneZero i).arity = 0 := by simp only [oneZero, ite_eq_right e]; rfl
    exact absurd h (by rw [this]; exact Nat.not_lt_zero _)

/-- **The log isn't in the map.** Two branches with one map, so equal at every lookup. The log of the second can hold,
and it refuses a model that the first allows. -/
theorem log_unseen : (⟨[], []⟩ : Branch).map = (⟨[], [(p 2, equal)]⟩ : Branch).map ∧
    AtomLog.AllTrue (const 0) [(p 2, equal)] ∧
    AtomLog.AllTrue oneZero [] ∧ ¬ AtomLog.AllTrue oneZero [(p 2, equal)] := by
  refine ⟨rfl, ?_, AtomLog.true_nil _, fun h => ?_⟩
  · intro e m; cases List.mem_singleton.mp m; rfl
  · exact absurd (h _ List.mem_cons_self) (by decide)

/-! ## Axioms -/

/-- info: 'Cleap.Tests.REP4Map.SameEntries.addBinds' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SameEntries.addBinds
/-- info: 'Cleap.Tests.REP4Map.SameModels.addBinds' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SameModels.addBinds
/-- info: 'Cleap.Tests.REP4Map.SameEntries.canon' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SameEntries.canon
/-- info: 'Cleap.Tests.REP4Map.addBinds_nodup' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms addBinds_nodup
/-- info: 'Cleap.Tests.REP4Map.alone_lost' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms alone_lost
/-- info: 'Cleap.Tests.REP4Map.log_unseen' depends on axioms: [propext] -/
#guard_msgs in #print axioms log_unseen

end Cleap.Tests.REP4Map
