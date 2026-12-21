import Cleap.Bridge.PeanoBridge
import Cleap.Bridge.DetBind
library_module bridge

/-!
# Cleap.Bridge.DetTrack: the runtime term shared by a deterministic binding (step G9.2)

doc/TASK-G9.md G9.2, D3, D4, C2; Fable's ruling on G9 (1). The lifter keeps `let z := e` as a Lean
`let` of **one** runtime term `t` (`Cleap/Meta/Lift.lean`), so every read of `z` in the program is
the same `t` under the same valuation: that is the binding's one identity, and no syntactic
substitution is needed. The joint readers realise the binding by the value `f` of its deterministic
source term (`PairEnvKit.Real.det`); this module relates that value to `t`:

* **`Tracks S E f t`**: at every OK valuation `t` has a value, and it encodes `f` of the
  realisation `E`. Built structurally: a hole on a typed root (`Tracks.hole`), the successor
  (`Tracks.succ`).
* **The field rules** (`FS.track`, `FC.track`): a variable bound to such a term reads `t` (soundness
  and completeness keeping the valuation), in place of `FS.var`/`FC.var`'s equation for every
  valuation (which fails for `succ ⊥`: the runtime successor of an undefined number is undefined,
  the source's is `succ ⊥`; at an OK valuation every hole is defined).
* `noAtom_succ`: the successor adds no atom guard.
-/

namespace Cleap.Bridge.DetTrack

open KicsLean
open Cleap.Source (Val Ty Tm Derives Env Ctx Var)
open Cleap.Bridge.PairEnv (valOf valOf_of_instance instance_of_le_valOf)
open Cleap.Bridge.PairEnvKit (FS FC HoleScalar)
open Cleap.Bridge.PairFrame (OK)

variable {S : TypingCtx} {Γ : Ctx}

/-- **The runtime term `t` holds the value `f` of the realisation `E`** at every OK valuation. -/
def Tracks {α β : Type} [Semantics α β] {a : Ty} [Faithful β a] (S : TypingCtx)
    (E : Valuation → Env Γ) (f : Env Γ → Val a) (t : α) : Prop :=
  ∀ σ, OK S σ → ∃ u : β, Instance σ t u ∧ f (E σ) = Faithful.enc u

/-- **A hole on a typed root** tracks the variable the realisation reads off it. -/
theorem Tracks.hole {α β : Type} [Semantics α β] {a : Ty} [Faithful β a] [HoleScalar α β a]
    {E : Valuation → Env Γ} {x : Var Γ a} {p : List Nat}
    (hS : S p = some (.data (HoleScalar.code α)))
    (he : ∀ σ, (E σ).get x = valOf σ (HoleScalar.hole (α := α) (.prog p))) :
    Tracks (β := β) S E (fun ρ => ρ.get x) (HoleScalar.hole (α := α) (.prog p)) := by
  intro σ hσ
  have hc : KicsLean.typeCodeOf S (.prog p) = some (HoleScalar.code α) := by
    show (match S p with | some (.data s) => some s | _ => none) = _
    rw [hS]
  obtain ⟨u, hu⟩ := HoleScalar.gr_onto (α := α) _ (hσ.2 _ _ hc)
  have hi := HoleScalar.inst_hole σ (.prog p) u hu
  exact ⟨u, hi, (he σ).trans (valOf_of_instance hi)⟩

/-- The runtime successor of a number with a value. -/
theorem instance_succ {σ : Valuation} {t : Cleap.Std.N.L} {u : Cleap.Std.N} (h : Instance σ t u) :
    Instance σ (Cleap.Std.N.L.succ t) (Cleap.Std.N.succ u) := by
  unfold Instance at h ⊢
  show Sem.map Cleap.Std.N.L.ofVal ((KicsLean.N.L.sem σ t.toRef).map (· + 1)) = _
  have h' : Sem.map Cleap.Std.N.L.ofVal (KicsLean.N.L.sem σ t.toRef) = .value u := h
  revert h'
  cases KicsLean.N.L.sem σ t.toRef with
  | value k => intro h'; cases h'; rfl
  | fail => intro h'; cases h'
  | cut => intro h'; cases h'

/-- **The successor** tracks the successor of the value. -/
theorem Tracks.succ {E : Valuation → Env Γ} {f : Env Γ → Val .nat} {t : Cleap.Std.N.L}
    (h : Tracks (β := Cleap.Std.N) S E f t) :
    Tracks (β := Cleap.Std.N) S E (fun ρ => .succ (f ρ)) (Cleap.Std.N.L.succ t) := by
  intro σ hσ
  obtain ⟨u, hi, he⟩ := h σ hσ
  exact ⟨.succ u, instance_succ hi, by show Val.succ (f (E σ)) = _; rw [he]; rfl⟩

/-- **Rule `var` for a tracked term**, soundness: a variable whose realisation is `f` of an earlier
realisation `E'`, read by the term that tracks it. -/
theorem FS.track {α β : Type} [Semantics α β] {a : Ty} [Faithful β a] {E : Valuation → Env Γ}
    {Γ' : Ctx} {E' : Valuation → Env Γ'} {f : Env Γ' → Val a} {x : Var Γ a} {t : α}
    (h : Tracks (β := β) S E' f t) (hx : ∀ σ, (E σ).get x = f (E' σ)) :
    FS (β := β) S E (.var x) t := fun σ u hσ i => by
  obtain ⟨u', i', he⟩ := h σ hσ
  have e : u = u' := by
    unfold Instance at i i'
    rw [i] at i'
    cases i'
    rfl
  subst e
  exact Derives.var_iff.mpr (by rw [hx σ, he]; exact Cleap.Source.Le.refl _)

/-- **Rule `var` for a tracked term**, completeness keeping the valuation. -/
theorem FC.track {α β : Type} [Semantics α β] {a : Ty} [Faithful β a] {E : Valuation → Env Γ}
    {Γ' : Ctx} {E' : Valuation → Env Γ'} {f : Env Γ' → Val a} {x : Var Γ a} {t : α}
    (h : Tracks (β := β) S E' f t) (hx : ∀ σ, (E σ).get x = f (E' σ)) :
    FC (β := β) S E (.var x) t := fun σ u hσ d => by
  obtain ⟨u', i', he⟩ := h σ hσ
  have hl := Derives.var_iff.mp d
  rw [hx σ, he, ← valOf_of_instance (a := a) i'] at hl
  exact instance_of_le_valOf hl

/-- `FS.track` over the readers' own realisation (the form the emitter writes: `E` is fixed by the
goal, so `f` is read off the tracking proof). -/
theorem FS.trackSelf {α β : Type} [Semantics α β] {a : Ty} [Faithful β a] {E : Valuation → Env Γ}
    {f : Env Γ → Val a} {x : Var Γ a} {t : α} (h : Tracks (β := β) S E f t)
    (hx : ∀ σ, (E σ).get x = f (E σ)) : FS (β := β) S E (.var x) t :=
  FS.track h hx

/-- `FC.track` over the readers' own realisation. -/
theorem FC.trackSelf {α β : Type} [Semantics α β] {a : Ty} [Faithful β a] {E : Valuation → Env Γ}
    {f : Env Γ → Val a} {x : Var Γ a} {t : α} (h : Tracks (β := β) S E f t)
    (hx : ∀ σ, (E σ).get x = f (E σ)) : FC (β := β) S E (.var x) t :=
  FC.track h hx

/-- The successor adds no atom guard. -/
theorem noAtom_succ {t : Cleap.Std.N.L} (h : BranchTerm.NoAtom (β := Cleap.Std.N) t) :
    BranchTerm.NoAtom (β := Cleap.Std.N) (Cleap.Std.N.L.succ t) :=
  KicsLean.N.L.NoAtom.succ h

end Cleap.Bridge.DetTrack

/-! ## Axioms -/

/-- info: 'Cleap.Bridge.DetTrack.FS.track' does not depend on any axioms -/
#guard_msgs in #print axioms Cleap.Bridge.DetTrack.FS.track
/-- info: 'Cleap.Bridge.DetTrack.FC.track' does not depend on any axioms -/
#guard_msgs in #print axioms Cleap.Bridge.DetTrack.FC.track
/-- info: 'Cleap.Bridge.DetTrack.Tracks.succ' depends on axioms: [propext] -/
#guard_msgs in #print axioms Cleap.Bridge.DetTrack.Tracks.succ
