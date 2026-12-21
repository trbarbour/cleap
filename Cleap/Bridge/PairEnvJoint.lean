import Cleap.Bridge.PairEnv
library_module bridge

/-!
# Cleap.Bridge.PairEnvJoint: the environment rule over readers, free of any meaning (step V11.3)

doc/TASK-V11.md J4, J5, K3; Fable's ruling 1 on V11 (item 1). A guarded result under shared
bindings, `lets bs (ec &> e)`, observes `enc w` exactly when one environment of the bindings
derives the guard's success and the result's `enc w`. The rule here asks two **readers** of a
realisation of the bindings:

* the **guard reader** `G n σ`, what makes the guard succeed at fuel `n` and valuation `σ`;
* the **result reader** `R n σ w`, what makes the result mean `w` there;

and concludes `Obs (lets bs (ec &> e)) (enc w) ↔ ∃ n σ, OK S σ ∧ G n σ ∧ R n σ w`. It mentions no
meaning of programs. The two statements are corollaries:

* `SourceLevelA.env_rule2` (the joint meaning, `answersA`): the core, and a program whose joint
  meaning at the root is `w` exactly when both readers hold (`hP`).
* `SourceLevel.env_guard_rule` (step V9, the binding meaning): re-proved from the core in
  `Cleap.Bridge.PairEnvGuard`, with `G` the constraint's truth and `R` both fields' instances.

A result that is a variable is a reader of its own (J4): it is not rewritten as `.mk (fst p) (snd p)`.

**The fold of readers (J5)** is `Completes.and`: a reader that keeps the valuation (its
completeness gives the realisation itself back) conjoins with any earlier completeness, with the
same final witness. Every reader of V11's fragment keeps the valuation; a reader that changes
private roots beside an atom guard is not covered (the emitter refuses it).
-/

namespace Cleap.Bridge.PairEnvJoint

open KicsLean
open Cleap.Source (Obs Val Ty Tm Total Derives Env Ctx)
open Cleap.Bridge.PairFrame
open Cleap.Bridge.PairEnv

/-- **The source side.** A guarded term under shared bindings observes the total values its body
derives under one environment of the bindings in which the guard derives success. -/
theorem obs_lets_guard_iff {Γ : Ctx} {c : Ty} (bs : Binds Γ) (ec : Tm Γ .bit) (e : Tm Γ c)
    (w : Val c) :
    Obs (lets bs (.guard ec e)) w ↔
      Total w ∧ ∃ ρ, DerivesB bs ρ ∧ Derives ρ ec .one ∧ Derives ρ e w := by
  unfold Obs
  rw [derives_lets_iff]
  constructor
  · rintro ⟨tw, ρ, hb, h⟩
    rcases Derives.guard_iff.mp h with hb' | ⟨hc, hp⟩
    · subst hb'; exact absurd tw (by intro t; cases t)
    exact ⟨tw, ρ, hb, hc, hp⟩
  · rintro ⟨tw, ρ, hb, hc, hp⟩
    exact ⟨tw, ρ, hb, Derives.guard_iff.mpr (.inr ⟨hc, hp⟩)⟩

section Core

variable {β : Type} {c : Ty} [Faithful β c]

/-- **The completeness of the readers at a realisation**: where the guard and the result derive
in the realisation `(n₀, σ₀)`, one fuel and valuation satisfy both readers. -/
def Completes {Γ : Ctx} (S : TypingCtx) (env : Nat → Valuation → Env Γ) (ec : Tm Γ .bit)
    (e : Tm Γ c) (G : Nat → Valuation → Prop) (R : Nat → Valuation → β → Prop) : Prop :=
  ∀ n₀ σ₀ w, OK S σ₀ → Derives (env n₀ σ₀) ec .one → Derives (env n₀ σ₀) e (Faithful.enc w) →
    ∃ n σ, OK S σ ∧ G n σ ∧ R n σ w

/-- **K3, the core.** -/
theorem env_core {S : TypingCtx} {Γ : Ctx} (bs : Binds Γ) (ec : Tm Γ .bit) (e : Tm Γ c)
    (env : Nat → Valuation → Env Γ) (G : Nat → Valuation → Prop) (R : Nat → Valuation → β → Prop)
    (hbs : ∀ n σ, OK S σ → DerivesB bs (env n σ))
    (hbc : ∀ ρ (w : β), DerivesB bs ρ → Derives ρ ec .one → Derives ρ e (Faithful.enc w) →
      ∃ n σ, OK S σ ∧ Env.Le ρ (env n σ))
    (sG : ∀ n σ, OK S σ → G n σ → Derives (env n σ) ec .one)
    (sR : ∀ n σ (w : β), OK S σ → R n σ w → Derives (env n σ) e (Faithful.enc w))
    (hc : Completes S env ec e G R) (w : β) :
    Obs (lets bs (.guard ec e)) (Faithful.enc w) ↔ ∃ n σ, OK S σ ∧ G n σ ∧ R n σ w := by
  rw [obs_lets_guard_iff]
  constructor
  · rintro ⟨-, ρ, hb, dc, de⟩
    obtain ⟨n₀, σ₀, h₀, hle⟩ := hbc ρ w hb dc de
    exact hc n₀ σ₀ w h₀ (dc.env_mono hle) (de.env_mono hle)
  · rintro ⟨n, σ, hσ, hg, hr⟩
    exact ⟨Faithful.total w, env n σ, hbs n σ hσ, sG n σ hσ hg, sR n σ w hσ hr⟩

/-- **J5, one step of the fold.** A guard reader that keeps the valuation (where the guard derives
in a realisation, it holds there) conjoins with a result reader's completeness. -/
theorem Completes.of_keep {S : TypingCtx} {Γ : Ctx} {env : Nat → Valuation → Env Γ}
    {ec : Tm Γ .bit} {e : Tm Γ c} {G : Nat → Valuation → Prop} {R : Nat → Valuation → β → Prop}
    (cG : ∀ n σ, OK S σ → Derives (env n σ) ec .one → G n σ)
    (cR : ∀ n σ (w : β), OK S σ → Derives (env n σ) e (Faithful.enc w) → R n σ w) :
    Completes S env ec e G R :=
  fun n₀ σ₀ w h₀ dc de => ⟨n₀, σ₀, h₀, cG n₀ σ₀ h₀ dc, cR n₀ σ₀ w h₀ de⟩

/-- **J5, the fold.** A reader that keeps the valuation conjoins with any earlier completeness: the
earlier witness is the final one. -/
theorem Completes.and {S : TypingCtx} {Γ : Ctx} {env : Nat → Valuation → Env Γ}
    {ec : Tm Γ .bit} {e : Tm Γ c} {G : Nat → Valuation → Prop} {R R' : Nat → Valuation → β → Prop}
    (h : Completes S env ec e G R)
    (keep : ∀ n σ (w : β), OK S σ → G n σ → R n σ w → R' n σ w) :
    Completes S env ec e G (fun n σ w => R n σ w ∧ R' n σ w) := by
  intro n₀ σ₀ w h₀ dc de
  obtain ⟨n, σ, hσ, hg, hr⟩ := h n₀ σ₀ w h₀ dc de
  exact ⟨n, σ, hσ, hg, hr, keep n σ w hσ hg hr⟩

/-! ### Step G4: readers that keep the valuation, pointwise (C1, M1)

doc/TASK-G4.md M1; Fable's ruling on G4 (1a). The graph of a public query fixes the valuation's
public part, so its claims need the readers' completeness **at the realisation itself**, not at
some other fuel and valuation. Every reader of V11's fragment has it (`Completes.of_keep`'s two
premises); `Keeps` names it, it is closed under conjunction (the fold), and it gives `Completes`.
The rule at one valuation (`env_at`) then needs no realisation premise at all; the realisation
premise `hbc` enters only when the input is hidden (`env_core_keep`, today's statement). The
general `env_core` (any `Completes`) is unchanged: it does not follow from the pointwise rule. -/

/-- **The readers keep the valuation**: where the guard and the result derive in a realisation,
both readers hold at that same fuel and valuation. -/
def Keeps {Γ : Ctx} (S : TypingCtx) (env : Nat → Valuation → Env Γ) (ec : Tm Γ .bit)
    (e : Tm Γ c) (G : Nat → Valuation → Prop) (R : Nat → Valuation → β → Prop) : Prop :=
  ∀ n σ w, OK S σ → Derives (env n σ) ec .one → Derives (env n σ) e (Faithful.enc w) →
    G n σ ∧ R n σ w

theorem Keeps.of {S : TypingCtx} {Γ : Ctx} {env : Nat → Valuation → Env Γ}
    {ec : Tm Γ .bit} {e : Tm Γ c} {G : Nat → Valuation → Prop} {R : Nat → Valuation → β → Prop}
    (cG : ∀ n σ, OK S σ → Derives (env n σ) ec .one → G n σ)
    (cR : ∀ n σ (w : β), OK S σ → Derives (env n σ) e (Faithful.enc w) → R n σ w) :
    Keeps S env ec e G R :=
  fun n σ w h dc de => ⟨cG n σ h dc, cR n σ w h de⟩

/-- **The fold, pointwise**: a second result reader that keeps the valuation conjoins. -/
theorem Keeps.and {S : TypingCtx} {Γ : Ctx} {env : Nat → Valuation → Env Γ}
    {ec : Tm Γ .bit} {e : Tm Γ c} {G : Nat → Valuation → Prop} {R R' : Nat → Valuation → β → Prop}
    (h : Keeps S env ec e G R)
    (cR' : ∀ n σ (w : β), OK S σ → Derives (env n σ) e (Faithful.enc w) → R' n σ w) :
    Keeps S env ec e G (fun n σ w => R n σ w ∧ R' n σ w) := by
  intro n σ w hσ dc de
  obtain ⟨hg, hr⟩ := h n σ w hσ dc de
  exact ⟨hg, hr, cR' n σ w hσ de⟩

theorem Keeps.completes {S : TypingCtx} {Γ : Ctx} {env : Nat → Valuation → Env Γ}
    {ec : Tm Γ .bit} {e : Tm Γ c} {G : Nat → Valuation → Prop} {R : Nat → Valuation → β → Prop}
    (h : Keeps S env ec e G R) : Completes S env ec e G R :=
  fun n₀ σ₀ w h₀ dc de => ⟨n₀, σ₀, h₀, h n₀ σ₀ w h₀ dc de⟩

/-- **C1, the rule at one valuation.** At a realisation `(n, σ)`, the guarded result derives `enc w`
exactly when both readers hold there: the final valuation is the initial one, so it agrees with it
on every public root. -/
theorem env_at {S : TypingCtx} {Γ : Ctx} {env : Nat → Valuation → Env Γ}
    {ec : Tm Γ .bit} {e : Tm Γ c} {G : Nat → Valuation → Prop} {R : Nat → Valuation → β → Prop}
    (sG : ∀ n σ, OK S σ → G n σ → Derives (env n σ) ec .one)
    (sR : ∀ n σ (w : β), OK S σ → R n σ w → Derives (env n σ) e (Faithful.enc w))
    (hk : Keeps S env ec e G R) {n : Nat} {σ : Valuation} (hσ : OK S σ) (w : β) :
    Derives (env n σ) (.guard ec e) (Faithful.enc w) ↔ G n σ ∧ R n σ w := by
  constructor
  · intro h
    rcases Derives.guard_iff.mp h with hb | ⟨dc, de⟩
    · exact absurd (hb ▸ Faithful.total w) (by intro t; cases t)
    · exact hk n σ w hσ dc de
  · rintro ⟨hg, hr⟩
    exact Derives.guard_iff.mpr (.inr ⟨sG n σ hσ hg, sR n σ w hσ hr⟩)

/-- **Today's rule, from the pointwise one** (M1: the present theorem derived): with the
realisation premise, the observations of the guarded term are the readers' joint holdings. -/
theorem env_core_keep {S : TypingCtx} {Γ : Ctx} (bs : Binds Γ) (ec : Tm Γ .bit) (e : Tm Γ c)
    (env : Nat → Valuation → Env Γ) (G : Nat → Valuation → Prop) (R : Nat → Valuation → β → Prop)
    (hbs : ∀ n σ, OK S σ → DerivesB bs (env n σ))
    (hbc : ∀ ρ (w : β), DerivesB bs ρ → Derives ρ ec .one → Derives ρ e (Faithful.enc w) →
      ∃ n σ, OK S σ ∧ Env.Le ρ (env n σ))
    (sG : ∀ n σ, OK S σ → G n σ → Derives (env n σ) ec .one)
    (sR : ∀ n σ (w : β), OK S σ → R n σ w → Derives (env n σ) e (Faithful.enc w))
    (hk : Keeps S env ec e G R) (w : β) :
    Obs (lets bs (.guard ec e)) (Faithful.enc w) ↔ ∃ n σ, OK S σ ∧ G n σ ∧ R n σ w := by
  rw [obs_lets_guard_iff]
  constructor
  · rintro ⟨-, ρ, hb, dc, de⟩
    obtain ⟨n₀, σ₀, h₀, hle⟩ := hbc ρ w hb dc de
    exact ⟨n₀, σ₀, h₀, (env_at sG sR hk h₀ w).mp
      (Derives.guard_iff.mpr (.inr ⟨dc.env_mono hle, de.env_mono hle⟩))⟩
  · rintro ⟨n, σ, hσ, hg, hr⟩
    exact ⟨Faithful.total w, env n σ, hbs n σ hσ, sG n σ hσ hg, sR n σ w hσ hr⟩

/-! ### Step G5: readers complete up to an extension (E2, E3; B1)

doc/TASK-G5.md E1–E3; Fable's ruling on G5. A private unknown's reader is complete only **up to an
extension**: the source derivation picks the private value, and a valuation holding it must be
found. `Keeps` is still pointwise (each reader is complete at the valuation it is given); what is
new is the step from a source environment to a valuation that realises it, taken **from** a given
valuation `(n₀, σ₀)` and constrained by a relation `Ext` (what the extension must keep).

* `Over n₀ σ₀ ρ`: which source environments the rule is asked about at `(n₀, σ₀)` (for the graph:
  the public part read off `σ₀`, any private value).
* `RealisesUpTo`: every such environment in which the guard and the result derive is below the
  realisation at some `(n, σ)` that extends `(n₀, σ₀)` in the sense of `Ext`. The whole environment
  is below (`Env.Le`), so every observation an earlier reader made is kept by monotonicity.
* `CompletesUpTo`: the readers hold at such an extension.

`env_ext` (E3) folds the two: a realisation up to an extension, and readers that keep the
valuation, give completeness up to the extension. `env_at` is its instance with the identity
extension (`extSame`, over `ρ = env n₀ σ₀`): `env_at_of_ext` has `env_at`'s statement. What `Ext`
must keep for the graph (E2: the interface, the earlier observations, the domain) is
`Cleap.Bridge.Graph.PubExt`; a rule with `extAny` would be the closed completeness that E2 forbids.
-/

/-- **Completeness up to an extension**: wherever a source environment `Over` the realisation
`(n₀, σ₀)` derives the guard's success and the result's `enc w`, both readers hold at an extension
`(n, σ)` of `(n₀, σ₀)`. -/
def CompletesUpTo {Γ : Ctx} (S : TypingCtx) (Over : Nat → Valuation → Env Γ → Prop)
    (Ext : Nat → Valuation → Nat → Valuation → Prop) (ec : Tm Γ .bit) (e : Tm Γ c)
    (G : Nat → Valuation → Prop) (R : Nat → Valuation → β → Prop) : Prop :=
  ∀ n₀ σ₀ ρ (w : β), OK S σ₀ → Over n₀ σ₀ ρ → Derives ρ ec .one → Derives ρ e (Faithful.enc w) →
    ∃ n σ, Ext n₀ σ₀ n σ ∧ OK S σ ∧ G n σ ∧ R n σ w

/-- **Realisation up to an extension** (E2's premise): every such environment is below the
realisation at an extension of `(n₀, σ₀)`. -/
def RealisesUpTo {Γ : Ctx} (S : TypingCtx) (Over : Nat → Valuation → Env Γ → Prop)
    (Ext : Nat → Valuation → Nat → Valuation → Prop) (env : Nat → Valuation → Env Γ)
    (ec : Tm Γ .bit) (e : Tm Γ c) : Prop :=
  ∀ n₀ σ₀ ρ (w : β), OK S σ₀ → Over n₀ σ₀ ρ → Derives ρ ec .one → Derives ρ e (Faithful.enc w) →
    ∃ n σ, Ext n₀ σ₀ n σ ∧ OK S σ ∧ Env.Le ρ (env n σ)

/-- **E3, the rule with an extension (B1).** Readers that keep the valuation, and a realisation up
to an extension, give the readers' completeness up to that extension. -/
theorem env_ext {S : TypingCtx} {Γ : Ctx} {env : Nat → Valuation → Env Γ}
    {Over : Nat → Valuation → Env Γ → Prop} {Ext : Nat → Valuation → Nat → Valuation → Prop}
    {ec : Tm Γ .bit} {e : Tm Γ c} {G : Nat → Valuation → Prop} {R : Nat → Valuation → β → Prop}
    (hext : RealisesUpTo (β := β) S Over Ext env ec e) (hk : Keeps S env ec e G R) :
    CompletesUpTo S Over Ext ec e G R := by
  intro n₀ σ₀ ρ w h₀ ho dc de
  obtain ⟨n, σ, hx, hσ, hle⟩ := hext n₀ σ₀ ρ w h₀ ho dc de
  obtain ⟨hg, hr⟩ := hk n σ w hσ (dc.env_mono hle) (de.env_mono hle)
  exact ⟨n, σ, hx, hσ, hg, hr⟩

/-- The environments over a realisation when nothing is private: the realisation itself. -/
def overAt {Γ : Ctx} (env : Nat → Valuation → Env Γ) : Nat → Valuation → Env Γ → Prop :=
  fun n σ ρ => ρ = env n σ

/-- **The identity extension realises**: the environment is the realisation, at the same fuel and
valuation. -/
theorem realises_at {S : TypingCtx} {Γ : Ctx} (env : Nat → Valuation → Env Γ) (ec : Tm Γ .bit)
    (e : Tm Γ c) : RealisesUpTo (β := β) S (overAt env) Cleap.Bridge.PairEnv.extSame env ec e := by
  intro n₀ σ₀ ρ _ h₀ ho _ _
  subst ho
  exact ⟨n₀, σ₀, ⟨rfl, rfl⟩, h₀, fun _ _ => Cleap.Source.Le.refl _⟩

/-- **`env_at`, as the instance of E3 with the identity extension** (B1; acceptance criterion 2:
the statement is `env_at`'s, checked by `rfl` against `type_of% env_at` in
`Cleap/Bridge/G5Query.lean`). The forward direction is `env_ext` at `extSame`; the converse is the
readers' soundness. -/
theorem env_at_of_ext {S : TypingCtx} {Γ : Ctx} {env : Nat → Valuation → Env Γ}
    {ec : Tm Γ .bit} {e : Tm Γ c} {G : Nat → Valuation → Prop} {R : Nat → Valuation → β → Prop}
    (sG : ∀ n σ, OK S σ → G n σ → Derives (env n σ) ec .one)
    (sR : ∀ n σ (w : β), OK S σ → R n σ w → Derives (env n σ) e (Faithful.enc w))
    (hk : Keeps S env ec e G R) {n : Nat} {σ : Valuation} (hσ : OK S σ) (w : β) :
    Derives (env n σ) (.guard ec e) (Faithful.enc w) ↔ G n σ ∧ R n σ w := by
  constructor
  · intro h
    rcases Derives.guard_iff.mp h with hb | ⟨dc, de⟩
    · exact absurd (hb ▸ Faithful.total w) (by intro t; cases t)
    · obtain ⟨_, _, ⟨rfl, rfl⟩, -, hg, hr⟩ :=
        env_ext (realises_at env ec e) hk n σ _ w hσ rfl dc de
      exact ⟨hg, hr⟩
  · rintro ⟨hg, hr⟩
    exact Derives.guard_iff.mpr (.inr ⟨sG n σ hσ hg, sR n σ w hσ hr⟩)

end Core

/-! ## The joint corollary -/

section Joint

variable {α β : Type} [JointSem α β] {c : Ty} [Faithful β c]

/-- **K3, the joint rule**: a program whose joint meaning at the root is `w` exactly when the guard
and result readers hold pairs with `lets bs (ec &> e)` under the joint statement. -/
theorem SourceLevelA.env_rule2 {S : TypingCtx} {P : Program α} {Γ : Ctx} (bs : Binds Γ)
    (ec : Tm Γ .bit) (e : Tm Γ c) (env : Nat → Valuation → Env Γ) (G : Nat → Valuation → Prop)
    (R : Nat → Valuation → β → Prop)
    (hP : ∀ n σ (w : β), OK S σ → (JointSem.semA σ (P n Supply.root) = .value w ↔ G n σ ∧ R n σ w))
    (hbs : ∀ n σ, OK S σ → DerivesB bs (env n σ))
    (hbc : ∀ ρ (w : β), DerivesB bs ρ → Derives ρ ec .one → Derives ρ e (Faithful.enc w) →
      ∃ n σ, OK S σ ∧ Env.Le ρ (env n σ))
    (sG : ∀ n σ, OK S σ → G n σ → Derives (env n σ) ec .one)
    (sR : ∀ n σ (w : β), OK S σ → R n σ w → Derives (env n σ) e (Faithful.enc w))
    (hc : Completes S env ec e G R) :
    Cleap.Bridge.SourceLevelA S (lets bs (.guard ec e)) Faithful.enc P := by
  intro w
  rw [env_core bs ec e env G R hbs hbc sG sR hc w]
  constructor
  · rintro ⟨n, σ, hσ, hg, hr⟩
    exact ⟨n, σ, hσ.1, hσ.2, (hP n σ w hσ).mpr ⟨hg, hr⟩⟩
  · rintro ⟨n, σ, hc', ht, h⟩
    exact ⟨n, σ, ⟨hc', ht⟩, (hP n σ w ⟨hc', ht⟩).mp h⟩

end Joint

end Cleap.Bridge.PairEnvJoint

/-! ## Axioms (pinned) -/

/--
info: 'Cleap.Bridge.PairEnvJoint.env_core' depends on axioms: [propext]
-/
#guard_msgs in #print axioms Cleap.Bridge.PairEnvJoint.env_core
/--
info: 'Cleap.Bridge.PairEnvJoint.SourceLevelA.env_rule2' depends on axioms: [propext]
-/
#guard_msgs in #print axioms Cleap.Bridge.PairEnvJoint.SourceLevelA.env_rule2
/--
info: 'Cleap.Bridge.PairEnvJoint.env_at' does not depend on any axioms
-/
#guard_msgs in #print axioms Cleap.Bridge.PairEnvJoint.env_at
/--
info: 'Cleap.Bridge.PairEnvJoint.env_core_keep' depends on axioms: [propext]
-/
#guard_msgs in #print axioms Cleap.Bridge.PairEnvJoint.env_core_keep
/--
info: 'Cleap.Bridge.PairEnvJoint.env_ext' depends on axioms: [propext]
-/
#guard_msgs in #print axioms Cleap.Bridge.PairEnvJoint.env_ext
/--
info: 'Cleap.Bridge.PairEnvJoint.env_at_of_ext' depends on axioms: [propext]
-/
#guard_msgs in #print axioms Cleap.Bridge.PairEnvJoint.env_at_of_ext
