import Cleap.Bridge.Faithful
import Cleap.Source.Semantics
import KicsLean.Answers

/-!
# Cleap.Bridge.Statement: the statement of the capability `source` (steps E1 and S3)

doc/TASK-E1.md, E1.0; doc/TASK-S3.md, G1 and G3. `SourceLevel S e enc P` says that the source
term `e` observes exactly the encoded answers of the program `P` under the typing context `S`:
its answers over coherent valuations well-typed in `S` (S2's V3; step N2, doc/REVIEW-63-79.md §1).
`SourceLevelRaw e enc P` is the same over all coherent valuations (`KicsLean.answersRaw`); the
two agree when `P` is typed by a context of numbers and Booleans (`SourceLevel.of_raw`).

**What `source` certifies (G1).** Registration (`Cleap.Meta.statementOf`) fixes every argument:
`S` is `q.ctx`, the generated typing context of `q` (step N1), `e` is `source% q`, the term the
reader extracts from `q`'s declaration, and `enc` is `Faithful.enc` of the registered encoding
of `q`'s result type. A theorem about another term or
another encoding registers only as `paired` (with a supplied specification), and
`#logic_capabilities` prints the term and the encoding.

**The explicit route (G3).** A hand-proved equivalence `∀ v, Obs e v ↔ Obs (source% q) v`
turns a pairing with `e` and the registered encoding into the fixed statement
(`SourceLevel.of_obs_iff`); the result then registers as `source`.

This module imports only the source layer and the runtime's meaning (`KicsLean.Answers`), so
both the bit-valued queries of `Cleap.Bridge.Target` and the open queries of the tests can use
it.
-/

namespace Cleap.Bridge

open Cleap.Source (Obs Val Ty Tm)

/-- **Capability `source`** (step N2). `e` observes exactly the encoded answers of `P` under
the typing context `S`. -/
def SourceLevel {α β : Type} [KicsLean.Semantics α β] {a : Ty} (S : KicsLean.TypingCtx)
    (e : Tm [] a) (enc : β → Val a) (P : KicsLean.Program α) : Prop :=
  ∀ b, Obs e (enc b) ↔ KicsLean.answers S P b

/-- **The raw pairing.** `e` observes exactly the encoded answers of `P` over all coherent
valuations (the statement of `source` before step N2; the capability `paired`). -/
def SourceLevelRaw {α β : Type} [KicsLean.Semantics α β] {a : Ty} (e : Tm [] a)
    (enc : β → Val a) (P : KicsLean.Program α) : Prop :=
  ∀ b, Obs e (enc b) ↔ KicsLean.answersRaw P b

/-- **Capability `source`, joint** (step C3d; R5 of doc/TASK-B1.md). `e` observes exactly the
encoded answers of `P` under the joint meaning, where a theory atom is read by its truth, over
valuations well-typed in `S`. The statement of `source` for a query whose program can post an
atom. -/
def SourceLevelA {α β : Type} [KicsLean.JointSem α β] {a : Ty} (S : KicsLean.TypingCtx)
    (e : Tm [] a) (enc : β → Val a) (P : KicsLean.Program α) : Prop :=
  ∀ b, Obs e (enc b) ↔ KicsLean.answersA S P b

/-- **Q3, for the statement**: where the joint and binding meanings agree on every run, the
binding and joint statements are the same claim. -/
theorem SourceLevel.iff_joint {α β : Type} [KicsLean.Semantics α β] [KicsLean.JointSem α β]
    {a : Ty} {S : KicsLean.TypingCtx} {e : Tm [] a} {enc : β → Val a} {P : KicsLean.Program α}
    (h : ∀ n σ, KicsLean.JointSem.semA σ (P n KicsLean.Supply.root) =
      KicsLean.Semantics.sem σ (P n KicsLean.Supply.root)) :
    SourceLevel S e enc P ↔ SourceLevelA S e enc P :=
  ⟨fun hp b => (hp b).trans (KicsLean.answers_iff_answersA_of h),
   fun hp b => (hp b).trans (KicsLean.answers_iff_answersA_of h).symm⟩

/-- Two source terms with the same observations pair jointly with the same programs. -/
theorem SourceLevelA.of_obs_iff {α β : Type} [KicsLean.JointSem α β] {a : Ty}
    {S : KicsLean.TypingCtx} {e e' : Tm [] a} {enc : β → Val a} {P : KicsLean.Program α}
    (h : ∀ v, Obs e v ↔ Obs e' v) (hp : SourceLevelA S e enc P) : SourceLevelA S e' enc P :=
  fun b => (h (enc b)).symm.trans (hp b)

/-- A raw pairing gives the well-typed one when the two relations agree. -/
theorem SourceLevel.of_raw {α β : Type} [KicsLean.Semantics α β] {a : Ty} {S : KicsLean.TypingCtx}
    {e : Tm [] a} {enc : β → Val a} {P : KicsLean.Program α}
    (hS : ∀ b, KicsLean.answers S P b ↔ KicsLean.answersRaw P b) (h : SourceLevelRaw e enc P) :
    SourceLevel S e enc P :=
  fun b => (h b).trans (hS b).symm

/-- **G3, the explicit route.** Two source terms with the same observations pair with the same
programs. -/
theorem SourceLevel.of_obs_iff {α β : Type} [KicsLean.Semantics α β] {a : Ty}
    {S : KicsLean.TypingCtx} {e e' : Tm [] a} {enc : β → Val a} {P : KicsLean.Program α}
    (h : ∀ v, Obs e v ↔ Obs e' v) (hp : SourceLevel S e enc P) : SourceLevel S e' enc P :=
  fun b => (h (enc b)).symm.trans (hp b)

/-- G3 for the raw pairing. -/
theorem SourceLevelRaw.of_obs_iff {α β : Type} [KicsLean.Semantics α β] {a : Ty} {e e' : Tm [] a}
    {enc : β → Val a} {P : KicsLean.Program α} (h : ∀ v, Obs e v ↔ Obs e' v)
    (hp : SourceLevelRaw e enc P) : SourceLevelRaw e' enc P :=
  fun b => (h (enc b)).symm.trans (hp b)

/-- With a faithful encoding, `SourceLevel` determines every observation: a total source value
is an observation iff it encodes an answer. -/
theorem SourceLevel.obs_iff {α β : Type} [KicsLean.Semantics α β] {a : Ty} [inst : Faithful β a]
    {S : KicsLean.TypingCtx} {e : Tm [] a} {P : KicsLean.Program α}
    (h : SourceLevel S e Faithful.enc P) (v : Val a) :
    Obs e v ↔ ∃ b, Faithful.enc b = v ∧ KicsLean.answers S P b := by
  constructor
  · intro hv
    obtain ⟨b, rfl⟩ := inst.onto hv.1
    exact ⟨b, rfl, (h b).mp hv⟩
  · rintro ⟨b, rfl, hb⟩
    exact (h b).mpr hb

/-- `SourceLevel.obs_iff` for the raw pairing. -/
theorem SourceLevelRaw.obs_iff {α β : Type} [KicsLean.Semantics α β] {a : Ty}
    [inst : Faithful β a] {e : Tm [] a} {P : KicsLean.Program α}
    (h : SourceLevelRaw e Faithful.enc P) (v : Val a) :
    Obs e v ↔ ∃ b, Faithful.enc b = v ∧ KicsLean.answersRaw P b := by
  constructor
  · intro hv
    obtain ⟨b, rfl⟩ := inst.onto hv.1
    exact ⟨b, rfl, (h b).mp hv⟩
  · rintro ⟨b, rfl, hb⟩
    exact (h b).mpr hb

/-- info: 'Cleap.Bridge.SourceLevel.iff_joint' does not depend on any axioms -/
#guard_msgs in #print axioms SourceLevel.iff_joint
/-- info: 'Cleap.Bridge.SourceLevelA.of_obs_iff' does not depend on any axioms -/
#guard_msgs in #print axioms SourceLevelA.of_obs_iff

end Cleap.Bridge
