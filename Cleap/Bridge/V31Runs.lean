import Cleap.Bridge.V30Runs

/-!
# Cleap.Bridge.V31Runs: from the text of a template to the text of every unit (step V31, item 4)

doc/TASK-LEAN-AFTER-476.md, V31. `V30Runs` models the old comparison of an arm with a class's equation (`accepts`),
and proves that two texts that differ in the types of binders alone pass it, under premises. Here one text stands for
those of all units. `Txt.fill f σ` puts names in the places of a template's names, and whatever `σ` says in the
places of the types of what it binds. `accepts_fill` is the inclusion: a decidable check on the template and the
equation, `fits`, gives acceptance for every `f` and `σ`.

`Cleap.Bridge.V31Texts` evaluates `fits` on the texts of the templates.
-/

namespace Cleap.Bridge.V31Runs

open Cleap.Bridge.V30Runs

/-- The limit on nesting that the old comparison has (`V21Exact.exactly`). -/
def limit : Nat := 200

/-- **A template filled**: `f` renames constants and variables, and `σ` spells the types of what is bound. -/
def _root_.Cleap.Bridge.V30Runs.Txt.fill (f : Lean.Name → Lean.Name) (σ : Txt → Txt) : Txt → Txt
  | .const n u => .const (f n) u
  | .var n => .var (f n)
  | .app g x => .app (g.fill f σ) (x.fill f σ)
  | .lam t b => .lam (σ t) (b.fill f σ)
  | .pi t b => .pi (t.fill f σ) (b.fill f σ)
  | .letE t v b => .letE (t.fill f σ) (v.fill f σ) (b.fill f σ)
  | .bvar i => .bvar i
  | .atom s => .atom s

/-- Whether a text has no function in it, so that no spelling of a type changes it. -/
def _root_.Cleap.Bridge.V30Runs.Txt.flat : Txt → Bool
  | .lam .. => false
  | .app f x => f.flat && x.flat
  | .pi t b => t.flat && b.flat
  | .letE t v b => t.flat && v.flat && b.flat
  | .const .. | .var _ | .bvar _ | .atom _ => true

variable (A : Asks)

/-- Whether the walk can follow a text into its functions: every application has a head, every instance is flat, and
so is whatever the walk doesn't go into. -/
def plain : Txt → Bool
  | .app f x => f.headed && plain f && plain x && (!A.isInst x || x.flat)
  | .lam _ b => plain b
  | e => e.flat

/-- **What is to be checked of a template and an equation's right side**, once for all units: they differ in the types
of binders alone, the walk can follow, and they are within the limit. -/
def fits (a b : Txt) : Bool := alike (A := A) a b && plain A a && decide (a.depth ≤ limit)

variable {A}

theorem fill_flat {f : Lean.Name → Lean.Name} {σ τ : Txt → Txt} : ∀ {a : Txt}, a.flat = true →
    a.fill f σ = a.fill f τ
  | .app g x, h => by
    have h := Bool.and_eq_true_iff.mp h
    show Txt.app _ _ = Txt.app _ _
    rw [fill_flat h.1, fill_flat h.2]
  | .pi t b, h => by
    have h := Bool.and_eq_true_iff.mp h
    show Txt.pi _ _ = Txt.pi _ _
    rw [fill_flat h.1, fill_flat h.2]
  | .letE t v b, h => by
    have h := Bool.and_eq_true_iff.mp h
    have h' := Bool.and_eq_true_iff.mp h.1
    show Txt.letE _ _ _ = Txt.letE _ _ _
    rw [fill_flat h'.1, fill_flat h'.2, fill_flat h.2]
  | .const .., _ | .var _, _ | .bvar _, _ | .atom _, _ => rfl

theorem headed_fill (f : Lean.Name → Lean.Name) (σ : Txt → Txt) : ∀ a : Txt, (a.fill f σ).headed = a.headed
  | .app g _ => headed_fill f σ g
  | .const .. | .var _ | .bvar _ | .lam .. | .pi .. | .letE .. | .atom _ => rfl

theorem depth_fill (f : Lean.Name → Lean.Name) (σ : Txt → Txt) : ∀ a : Txt, (a.fill f σ).depth = a.depth
  | .app g x => by
    show max (g.fill f σ).depth ((x.fill f σ).depth + 1) = _
    rw [depth_fill f σ g, depth_fill f σ x]; rfl
  | .lam _ b => congrArg (· + 1) (depth_fill f σ b)
  | .const .. | .var _ | .bvar _ | .pi .. | .letE .. | .atom _ => rfl

theorem plain_app {f x : Txt} (h : plain A (.app f x) = true) :
    f.headed = true ∧ plain A f = true ∧ plain A x = true ∧ (A.isInst x = true → x.flat = true) := by
  simp only [plain, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true'] at h
  exact ⟨h.1.1.1, h.1.1.2, h.1.2, fun e => h.2.elim (fun e' => by rw [e] at e'; cases e') id⟩

/-- A text with two spellings of its types. -/
theorem alike_self {B : Asks} {f : Lean.Name → Lean.Name} {σ τ : Txt → Txt}
    (hi : ∀ x, B.isInst (x.fill f σ) = true → A.isInst x = true) :
    ∀ {a : Txt}, plain A a = true → Alike B (a.fill f σ) (a.fill f τ)
  | .app g x, h =>
    have ⟨hh, hg, hx, hf⟩ := plain_app h
    .app ((headed_fill f σ g).trans hh) (alike_self hi hg) (fun e => fill_flat (hf (hi x e))) (alike_self hi hx)
  | .lam _ _, h => .lam _ _ (alike_self hi h)
  | .pi _ _, h => fill_flat (σ := σ) (τ := τ) h ▸ .same _
  | .letE _ _ _, h => fill_flat (σ := σ) (τ := τ) h ▸ .same _
  | .const .., _ | .var _, _ | .bvar _, _ | .atom _, _ => .same _

/-- **The relation holds of every unit once it holds of the template.** `B` is what the walk is asked for the unit. -/
theorem alike_fill {B : Asks} {f : Lean.Name → Lean.Name} {σ τ : Txt → Txt}
    (hi : ∀ x, B.isInst (x.fill f σ) = true → A.isInst x = true) {a b : Txt} (h : Alike A a b) :
    plain A a = true → Alike B (a.fill f σ) (b.fill f τ) := by
  induction h with
  | same a => exact alike_self hi
  | lam _ _ _ ih => exact fun h => .lam _ _ (ih h)
  | app hh _ he _ ihf ihx =>
    intro h
    have ⟨_, hg, hx, hf⟩ := plain_app h
    exact .app ((headed_fill f σ _).trans hh) (ihf hg)
      (fun e => (fill_flat (hf (hi _ e))).trans (congrArg _ (he (hi _ e)))) (ihx hx)

/-- **The inclusion, for every unit** (item 4). Where `fits` holds of a template and an equation, the old walk accepts
what the template says for a unit, against what the equation says for it, whatever the unit's names and the spelling
of the types on either side. Two premises are left, about the unit: what is an instance there is one in the template,
and unwatched texts that differ in the types of binders alone are convertible. -/
theorem accepts_fill {a b : Txt} (h : fits A a b = true) {B : Asks} (f : Lean.Name → Lean.Name) (σ τ : Txt → Txt)
    (instances : ∀ x, B.isInst (x.fill f σ) = true → A.isInst x = true) (conv : Txt → Txt → Bool)
    (types : ∀ x y, Alike B x y → quiet B x y = true → conv x y = true) :
    accepts B conv limit (a.fill f σ) (b.fill f τ) = true := by
  simp only [fits, Bool.and_eq_true, decide_eq_true_eq] at h
  exact accepts_of_alike (alike_fill instances (alike_sound h.1.1) h.1.2) (depth_fill f σ a ▸ h.2) types

end Cleap.Bridge.V31Runs
