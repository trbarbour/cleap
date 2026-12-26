import Cleap.Bridge.REP54Need
import Cleap.Bridge.REP70Order

/-!
# Cleap.Bridge.REP70Few: which orders of the environment have to be asked for (step REP70)

doc/TASK-LEAN-AFTER-811.md; doc/DESIGN.md D24, D33, Q22. Two programs have environments of their own, of any type, and
a piece that gives a bit. Step REP60 needs every order of the fields of the environment, and a family of orders with
the result that decides in a common environment.

* `On s`: the two programs agree when the bits `s` are asked for, fields and result.
* **`fewer_envs`**: an order of all fields can be left out, if the family asks for all fields in this order and then for
  the result, and some other order of all fields is kept.
-/

namespace Cleap.Trace.Obs.Uses

open KicsLean
open FieldsEnv (field res order client)
open Coins.Any.Chain (Decides)

section Few

variable {c : Ty} (d d' : Tm [] c) (e e' : Tm [.shared c] .bit)

/-- **The two programs agree when the bits `s` are asked for in this order.** -/
def On (s : List (Leaf (.pair c .bit))) : Prop := ∀ ks,
  LikeLog (placeOf (pack d e)) (placeOf (pack d' e')) (demands s (FieldsEnv.both d e) [] ks)
    (demands s (FieldsEnv.both d' e') [] ks)

variable {d d' e e'}

theorem on_test {l : Leaf (.pair c .bit)} {ls : List (Leaf (.pair c .bit))} :
    Agree (.letS (pack d e) (tup l ls)) (.letS (pack d' e') (tup l ls)) ↔ On d d' e e' (l :: ls) :=
  PairEnv.test_iff_demands

/-- The test of an order, as a client of the two names. -/
theorem on_client {l : Leaf (.pair c .bit)} {ls : List (Leaf (.pair c .bit))} :
    Agree (.letS d (.letS e (client l ls))) (.letS d' (.letS e' (client l ls))) ↔ On d d' e e' (l :: ls) :=
  Iff.trans ⟨fun h => (packed_agree d e _).trans (h.trans (packed_agree d' e' _).symm),
    fun h => (packed_agree d e _).symm.trans (h.trans (packed_agree d' e' _))⟩ on_test

theorem on_asks (o : List (Leaf c) × List (Leaf c)) :
    Agree (.letS d (.letS e (asks o).2)) (.letS d' (.letS e' (asks o).2)) ↔ On d d' e e' (order o.1 o.2) := by
  obtain ⟨g, t⟩ := o
  cases g with
  | nil => exact on_client
  | cons l g => exact on_client

/-- **All orders decide every client of either kind**, and agree if the clients do. -/
theorem on_all : (∀ s : List (Leaf (.pair c .bit)), s ≠ [] → On d d' e e' s) ↔ Same₂ d d' e e' := by
  constructor
  · intro h
    have all : ∀ {b : Ty} (t : Tm [.shared .bit, .shared c] b), Agree (.letS d (.letS e t)) (.letS d' (.letS e' t)) :=
      fixed_iff.mp (tested_tests.mp fun l ls _ => on_test.mpr (h (l :: ls) nofun))
    exact ⟨all, envs_iff.mp all⟩
  · intro h s hs
    match s, hs with
    | l :: ls, _ => exact on_client.mp (h.1 _)

/-- The places of the environment are its own. -/
theorem own_place {i : ID} (hi : OfEnv d i) : placeOf (pack d e) i = placeOf d i := by
  obtain ⟨q, k, rfl, hk, hk'⟩ := hi
  exact ((placeOf_placed (pack d e)).bound k hk hk' q).trans (placeOf_placed d k hk hk' q).symm

/-- Fields alone, for the programs and for the environments. -/
theorem on_fields {l : Leaf c} {ls : List (Leaf c)} :
    Agree (.letS d (tup l ls)) (.letS d' (tup l ls)) ↔ On d d' e e' ((l :: ls).map field) := by
  refine PairEnv.test_iff_demands.trans (forall_congr' fun ks => ?_)
  rw [FieldsEnv.both_env, FieldsEnv.both_env]
  have view : ∀ {b : Tm [] c} {k : Tm [.shared c] .bit} {D : DecisionMap}, (∀ x ∈ D, OfEnv b x.1) →
      D.map (decisionView (placeOf (pack b k))) = D.map (decisionView (placeOf b)) := fun h =>
    List.map_congr_left fun x hx => by
      show (_, _) = (_, _)
      rw [own_place (h x hx)]
  have h₁ := PairEnv.root_run d (l :: ls) ks
  have h₂ := PairEnv.root_run d' (l :: ls) ks
  cases hr : demands (l :: ls) (copy d 0 []) [] ks with
  | bad => rw [hr] at h₁; exact h₁.elim
  | need i =>
    cases hr' : demands (l :: ls) (copy d' 0 []) [] ks with
    | bad => rw [hr'] at h₂; exact h₂.elim
    | need j =>
      rw [hr] at h₁
      rw [hr'] at h₂
      show placeOf d i = placeOf d' j ↔ placeOf (pack d e) i = placeOf (pack d' e') j
      rw [own_place h₁.2, own_place h₂.2]
    | ok _ _ _ => exact Iff.rfl
  | ok vs D r =>
    cases hr' : demands (l :: ls) (copy d' 0 []) [] ks with
    | bad => rw [hr'] at h₂; exact h₂.elim
    | need j => exact Iff.rfl
    | ok vs' E r' =>
      show (_ ∧ _ ∧ _) ↔ (_ ∧ _ ∧ _)
      rw [view (env_new hr).2, view (env_new hr').2]

/-- The clients of the environments alone, by orders. -/
theorem sameEnv_on : SameEnv d d' ↔ ∀ g : List (Leaf c), g.Nodup → g ≠ [] → On d d' e e' (g.map field) := by
  constructor
  · intro h g _ hg
    match g, hg with
    | l :: ls, _ => exact on_fields.mp (h _)
  · exact fun h => (tests_iff.mp (tested_tests.mp fun l ls hl => on_fields.mpr (h (l :: ls) hl nofun))).1

/-- **Fewer orders of the environment alone.** `F` decides in a common environment. `G` has every order of fields, but
an order `g` of all fields may be missing if `F` has `g` and then the result, and `G` has some order of all fields.
Then `G` and `F` decide every client of either kind, for two environments. -/
theorem fewer_envs {F : List (List (Leaf c) × List (Leaf c))} (hF : Decides F) {G : List (List (Leaf c))}
    (hG : ∀ g : List (Leaf c), g.Nodup → g ≠ [] → g ∈ G ∨ (∀ l, l ∈ g) ∧ (g, []) ∈ F ∧ ∃ g₀ ∈ G, ∀ l, l ∈ g₀)
    (h₁ : ∀ g ∈ G, On d d' e e' (g.map field)) (h₂ : ∀ o ∈ F, On d d' e e' (order o.1 o.2)) : Same₂ d d' e e' := by
  have env : SameEnv d d' := sameEnv_on.mpr fun g hn hne => by
    rcases hG g hn hne with hg | ⟨all, hgF, g₀, hg₀, all₀⟩
    · exact h₁ g hg
    · intro ks
      rw [FieldsEnv.both_env, FieldsEnv.both_env]
      exact order_from_result all₀ all (fun ks => by
        have := h₁ g₀ hg₀ ks
        rwa [FieldsEnv.both_env, FieldsEnv.both_env] at this) (h₂ _ hgF) ks
  have all : ∀ {b : Ty} (t : Tm [.shared .bit, .shared c] b), Agree (.letS d (.letS e t)) (.letS d (.letS e' t)) :=
    fun t => hF d e e' (fun o ho => (asks_iff o).mp ((common_shared env _).mp ((on_asks o).mpr (h₂ o ho)))) t
  exact (same₂_common env).mpr ⟨all, uses_iff.mp all⟩

end Few

end Cleap.Trace.Obs.Uses
