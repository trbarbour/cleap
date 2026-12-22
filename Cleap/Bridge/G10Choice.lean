import Cleap.Bridge.GraphDecide
import Cleap.Bridge.E10Tests
import Cleap.Bridge.ChoiceBind

set_option cleap.messages.long true

/-!
# Cleap.Bridge.G10Choice: the shared choice, generated (step G10)

doc/TASK-G10.md H1–H3, T1–T6, Y1–Y8; Fable's ruling on G10 (/mnt/project-files/g10/fable-plan.md).

* **H1** (`sh`, `shy`): the generated readable graph of a shared choice, `∃ z, (z = A ∨ z = B) ∧ …`,
  for numerals and for an alternative that reads a public variable. The joint route needs an atom
  guard on a projection of a public pair, so each query has one (recorded in REPORT-G10: the closed,
  guardless `let z := 0 ? 1; (z, z)` is served since step G11, `Cleap/Bridge/G11Closed.lean`).
* **H2, T1** (`sh`, `ind`): the mixed pairs `(0, 1)` and `(1, 0)` are not in the shared graph, by
  request (`#logic_graph_decide`, with its reason) and by theorem at every input (`sh_fields_eq`);
  the control with two independent choices has both, by request.
* **H3**: coverage and correctness of the shared source by the public assembler (`logic_correct%`).
* **T2**: the bound variable read three times (`t2three`) and zero times (`t2zero`).
* **T3** (`t3`): a dependent binding after the choice consumes no root (the table of roots in the
  reports: one decision root, `[1]`; and `Tele.roots` by `rfl`).
* **T4**: the mutant that gives a second read of the choice a root of its own is refused by the
  readers (one binding, two roots), and the independent reading it would yield is refuted by H2.
* **T5** (Y7): each changed site's reader returns its components as data; refusal tests check the
  reason.
* **T6**: G9's clients (`G9Client`, `G9Read`, `G9Observe`) build unchanged.
* Registration and an injected failure with a retry for `#logic_graph_decide`:
  `Cleap/Bridge/E5Fixtures/GraphDecide.lean`.
* Acceptance 1: G9's hand proof for `c3src` stays, as a cross-check of the same proposition through the
  telescope (`c3_no_mixed_tele`).
-/

open Cleap.Std (N)
open Cleap.Std.N
open Cleap.Source (Val Total Derives Le Env Tm Var)
open Cleap.Bridge.Graph (selGraph)

namespace Cleap.Bridge.G10Choice

/-! ## H1: the readable graph, numerals -/

set_option linter.unusedVariables false in
@[logic] def sh : N × N :=
  let p : N × N := free; let z : N := N.zero <|> N.succ N.zero; atom!(p.1 ≤ p.2) &> (z, z)

/--
info: Cleap.Bridge.G10Choice.sh.sourceA: one application of `Cleap.Bridge.PairEnvJoint.SourceLevelA.env_rule2` (joint); key: Cleap.Bridge.G10Choice.sh.guard_shape; realisation: binding 1: free, the pair hole on [0], binding 2: a shared choice of two alternatives, one decision on [1] for every read (`Real.choice`; step G10.1)
guard: an atom of 2 terms on fields 0, 1 of the pair on [0] (GSAm, GCAm; keeps the realisation)
result: keeps the realisation
registered as `source`
-/
#guard_msgs in
#logic_pair_source sh

/--
info: #logic_graph Cleap.Bridge.G10Choice.sh: 1 public binder(s), in source order (step G7; the joint route): p (leading unknown 0, the pair hole on [0], read by `pairAt`)
private binder: 1 bindings, as one telescope in binding order: a shared choice (one decision on [1] for every read, `Tele.choice`; step G10.1) (realised by `realises_tele`: the free values on distinct roots in one merge; step G9)
readers: the joint readers of `#logic_pair_source`, keyed by `Cleap.Bridge.G10Choice.sh.guard_shape`; the environment reads only the public roots (`Cleap.Bridge.G10Choice.sh.envReads`)
sh.graph_iff: at the input p₁, p₂, the result v is in the graph exactly when ∃ z, (z = 0 ∨ z = 1) ∧ p₁ ≤ p₂ ∧ v = Val.pair (Val.ofNat z) (Val.ofNat z) (nested existentials in binding order, one per private binder: z; step G9.1)
added: [Cleap.Bridge.G10Choice.sh.sel,
 Cleap.Bridge.G10Choice.sh.body,
 Cleap.Bridge.G10Choice.sh.opened,
 Cleap.Bridge.G10Choice.sh.iface,
 Cleap.Bridge.G10Choice.sh.env,
 Cleap.Bridge.G10Choice.sh.envReads,
 Cleap.Bridge.G10Choice.sh.graph,
 Cleap.Bridge.G10Choice.sh.pubTyped,
 Cleap.Bridge.G10Choice.sh.graph_iff]
-/
#guard_msgs in
#logic_graph sh public p

/--
info: sh.graph_iff : ∀ (p₁ p₂ : Nat) (v : Val (Source.Ty.nat.pair Source.Ty.nat)),
  selGraph sh.sel sh.body ((Val.ofNat p₁).pair (Val.ofNat p₂), ()) v ↔
    ∃ z, (z = 0 ∨ z = 1) ∧ p₁ ≤ p₂ ∧ v = (Val.ofNat z).pair (Val.ofNat z)
-/
#guard_msgs in
#check @sh.graph_iff

/--
info: #logic_graph_sound Cleap.Bridge.G10Choice.sh: the joint route, 1 public binder(s); one application of `Cleap.Bridge.Graph.graphSound_of_readers_tele` to the joint readers; the user's statement by D2 (`soundAt_binders`)
  sh.soundAtRead: the same, read through sh.graph_iff
  the closed soundness is `Cleap.Bridge.G10Choice.sh.sourceA` (a private binder: no closed claim from the graph)
added: [Cleap.Bridge.G10Choice.sh.graphSound, Cleap.Bridge.G10Choice.sh.soundAt, Cleap.Bridge.G10Choice.sh.soundAtRead]
-/
#guard_msgs in
#logic_graph_sound sh

/--
info: #logic_graph_covers Cleap.Bridge.G10Choice.sh at Cleap.Bridge.defaultSchedule: the joint route, 1 public binder(s); one application of `Cleap.Bridge.Graph.graphCovers_of_readers_tele` to the joint readers, which keep the valuation (`Keeps`), with the telescope extension `realises_tele` (`PubExt`: agreement, earlier observations, the domain at the end), from the schedule facts `Cleap.Bridge.defaultSchedule_resource` and `Cleap.Bridge.defaultSchedule_leaf`; the user's statement by D2 (`coversAt_binders_dec`)
  sh.coversAtRead: the same, read through sh.graph_iff
  the closed coverage is `Cleap.Bridge.G10Choice.sh.sourceA` (a private binder: no closed claim from the graph)
added: [Cleap.Bridge.G10Choice.sh.graphCovers,
 Cleap.Bridge.G10Choice.sh.coversAt,
 Cleap.Bridge.G10Choice.sh.coversAtRead]
-/
#guard_msgs in
#logic_graph_covers sh

/--
info: 'Cleap.Bridge.G10Choice.sh.graph_iff' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms sh.graph_iff

/--
info: 'Cleap.Bridge.G10Choice.sh.coversAtRead' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms sh.coversAtRead

/-! ## H1: an alternative that reads a public variable -/

set_option linter.unusedVariables false in
@[logic] def shy : N × N :=
  let p : N × N := free; let y : N := free; let z : N := y <|> N.succ y; atom!(p.1 ≤ y) &> (z, z)

/--
info: Cleap.Bridge.G10Choice.shy.sourceA: one application of `Cleap.Bridge.PairEnvJoint.SourceLevelA.env_rule2` (joint); key: Cleap.Bridge.G10Choice.shy.guard_shape; realisation: binding 1: free, the pair hole on [0], binding 2: free, the hole on [1], binding 3: a shared choice of two alternatives, one decision on [2] for every read (`Real.choice`; step G10.1)
guard: an atom of 2 terms (field 0, the number on [1]; fields of the pair on [0]) (GSAm, GCAm; keeps the realisation)
result: keeps the realisation
registered as `source`
-/
#guard_msgs in
#logic_pair_source shy

/--
info: #logic_graph Cleap.Bridge.G10Choice.shy: 2 public binder(s), in source order (step G7; the joint route): p (leading unknown 0, the pair hole on [0], read by `pairAt`), y (leading unknown 1, the number hole on [1], read by `numAt`)
private binder: 1 bindings, as one telescope in binding order: a shared choice (one decision on [2] for every read, `Tele.choice`; step G10.1) (realised by `realises_tele`: the free values on distinct roots in one merge; step G9)
readers: the joint readers of `#logic_pair_source`, keyed by `Cleap.Bridge.G10Choice.shy.guard_shape`; the environment reads only the public roots (`Cleap.Bridge.G10Choice.shy.envReads`)
shy.graph_iff: at the input p₁, p₂, y, the result v is in the graph exactly when ∃ z, (z = y ∨ z = y + 1) ∧ p₁ ≤ y ∧ v = Val.pair (Val.ofNat z) (Val.ofNat z) (nested existentials in binding order, one per private binder: z; step G9.1)
added: [Cleap.Bridge.G10Choice.shy.sel,
 Cleap.Bridge.G10Choice.shy.body,
 Cleap.Bridge.G10Choice.shy.opened,
 Cleap.Bridge.G10Choice.shy.iface,
 Cleap.Bridge.G10Choice.shy.env,
 Cleap.Bridge.G10Choice.shy.envReads,
 Cleap.Bridge.G10Choice.shy.graph,
 Cleap.Bridge.G10Choice.shy.pubTyped,
 Cleap.Bridge.G10Choice.shy.graph_iff]
-/
#guard_msgs in
#logic_graph shy public p y

/--
info: shy.graph_iff : ∀ (p₁ p₂ y : Nat) (v : Val (Source.Ty.nat.pair Source.Ty.nat)),
  selGraph shy.sel shy.body ((Val.ofNat p₁).pair (Val.ofNat p₂), Val.ofNat y, ()) v ↔
    ∃ z, (z = y ∨ z = y + 1) ∧ p₁ ≤ y ∧ v = (Val.ofNat z).pair (Val.ofNat z)
-/
#guard_msgs in
#check @shy.graph_iff

/--
info: #logic_graph_sound Cleap.Bridge.G10Choice.shy: the joint route, 2 public binder(s); one application of `Cleap.Bridge.Graph.graphSound_of_readers_tele` to the joint readers; the user's statement by D2 (`soundAt_binders`)
  shy.soundAtRead: the same, read through shy.graph_iff
  the closed soundness is `Cleap.Bridge.G10Choice.shy.sourceA` (a private binder: no closed claim from the graph)
added: [Cleap.Bridge.G10Choice.shy.graphSound,
 Cleap.Bridge.G10Choice.shy.soundAt,
 Cleap.Bridge.G10Choice.shy.soundAtRead]
-/
#guard_msgs in
#logic_graph_sound shy

/--
info: #logic_graph_covers Cleap.Bridge.G10Choice.shy at Cleap.Bridge.defaultSchedule: the joint route, 2 public binder(s); one application of `Cleap.Bridge.Graph.graphCovers_of_readers_tele` to the joint readers, which keep the valuation (`Keeps`), with the telescope extension `realises_tele` (`PubExt`: agreement, earlier observations, the domain at the end), from the schedule facts `Cleap.Bridge.defaultSchedule_resource` and `Cleap.Bridge.defaultSchedule_leaf`; the user's statement by D2 (`coversAt_binders_dec`)
  shy.coversAtRead: the same, read through shy.graph_iff
  the closed coverage is `Cleap.Bridge.G10Choice.shy.sourceA` (a private binder: no closed claim from the graph)
added: [Cleap.Bridge.G10Choice.shy.graphCovers,
 Cleap.Bridge.G10Choice.shy.coversAt,
 Cleap.Bridge.G10Choice.shy.coversAtRead]
-/
#guard_msgs in
#logic_graph_covers shy

/-! ## H2, T1: the mixed pairs and the control -/

/--
info: #logic_graph_decide Cleap.Bridge.G10Choice.sh: Cleap.Bridge.G10Choice.sh.noMix01: excluded, from `Cleap.Bridge.G10Choice.sh.graph_iff`: each shared choice's existential peeled into its two alternatives (`exists_choice_iff`), the closed condition decided false in every one of the 2 case(s) (choices [z])
added: [Cleap.Bridge.G10Choice.sh.noMix01]
-/
#guard_msgs in
#logic_graph_decide sh [0, 0] (.pair (.ofNat 0) (.ofNat 1)) as noMix01

/--
info: #logic_graph_decide Cleap.Bridge.G10Choice.sh: Cleap.Bridge.G10Choice.sh.noMix10: excluded, from `Cleap.Bridge.G10Choice.sh.graph_iff`: each shared choice's existential peeled into its two alternatives (`exists_choice_iff`), the closed condition decided false in every one of the 2 case(s) (choices [z])
added: [Cleap.Bridge.G10Choice.sh.noMix10]
-/
#guard_msgs in
#logic_graph_decide sh [0, 0] (.pair (.ofNat 1) (.ofNat 0)) as noMix10

/--
info: #logic_graph_decide Cleap.Bridge.G10Choice.sh: Cleap.Bridge.G10Choice.sh.has11: member, from `Cleap.Bridge.G10Choice.sh.graph_iff`: each shared choice's existential peeled into its two alternatives (`exists_choice_iff`), the closed condition decided (2 case(s), choices [z])
added: [Cleap.Bridge.G10Choice.sh.has11]
-/
#guard_msgs in
#logic_graph_decide sh [0, 0] (.pair (.ofNat 1) (.ofNat 1)) as has11

/--
info: sh.noMix01 : ¬selGraph sh.sel sh.body ((Val.ofNat 0).pair (Val.ofNat 0), ()) ((Val.ofNat 0).pair (Val.ofNat 1))
-/
#guard_msgs in
#check @sh.noMix01

/--
info: 'Cleap.Bridge.G10Choice.sh.noMix01' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms sh.noMix01

/-- **T1 by theorem, at every input**: a result of the shared source has equal fields. -/
theorem sh_fields_eq (p₁ p₂ a b : Nat)
    (h : selGraph sh.sel sh.body ((Val.ofNat p₁).pair (Val.ofNat p₂), ()) ((Val.ofNat a).pair (Val.ofNat b))) :
    a = b := by
  obtain ⟨z, -, -, e⟩ := (sh.graph_iff p₁ p₂ _).mp h
  rw [Val.pair.injEq] at e
  exact (Cleap.Source.Val.ofNat_injective e.1).trans (Cleap.Source.Val.ofNat_injective e.2).symm

/-- In particular neither mixed pair is in the graph, at any input. -/
theorem sh_no_mixed (p₁ p₂ : Nat) :
    ¬ selGraph sh.sel sh.body ((Val.ofNat p₁).pair (Val.ofNat p₂), ()) ((Val.ofNat 0).pair (Val.ofNat 1)) ∧
    ¬ selGraph sh.sel sh.body ((Val.ofNat p₁).pair (Val.ofNat p₂), ()) ((Val.ofNat 1).pair (Val.ofNat 0)) :=
  ⟨fun h => absurd (sh_fields_eq _ _ _ _ h) (by decide),
    fun h => absurd (sh_fields_eq _ _ _ _ h) (by decide)⟩

/--
info: 'Cleap.Bridge.G10Choice.sh_no_mixed' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms sh_no_mixed

set_option linter.unusedVariables false in
/-- **The control**: two independent choices. -/
@[logic] def ind : N × N :=
  let p : N × N := free; let a : N := N.zero <|> N.succ N.zero; let b : N := N.zero <|> N.succ N.zero
  atom!(p.1 ≤ p.2) &> (a, b)

/--
info: Cleap.Bridge.G10Choice.ind.sourceA: one application of `Cleap.Bridge.PairEnvJoint.SourceLevelA.env_rule2` (joint); key: Cleap.Bridge.G10Choice.ind.guard_shape; realisation: binding 1: free, the pair hole on [0], binding 2: a shared choice of two alternatives, one decision on [1] for every read (`Real.choice`; step G10.1), binding 3: a shared choice of two alternatives, one decision on [2] for every read (`Real.choice`; step G10.1)
guard: an atom of 2 terms on fields 0, 1 of the pair on [0] (GSAm, GCAm; keeps the realisation)
result: keeps the realisation
registered as `source`
-/
#guard_msgs in
#logic_pair_source ind

/--
info: #logic_graph Cleap.Bridge.G10Choice.ind: 1 public binder(s), in source order (step G7; the joint route): p (leading unknown 0, the pair hole on [0], read by `pairAt`)
private binder: 2 bindings, as one telescope in binding order: a shared choice (one decision on [1] for every read, `Tele.choice`; step G10.1), a shared choice (one decision on [2] for every read, `Tele.choice`; step G10.1) (realised by `realises_tele`: the free values on distinct roots in one merge; step G9)
readers: the joint readers of `#logic_pair_source`, keyed by `Cleap.Bridge.G10Choice.ind.guard_shape`; the environment reads only the public roots (`Cleap.Bridge.G10Choice.ind.envReads`)
ind.graph_iff: at the input p₁, p₂, the result v is in the graph exactly when ∃ a, (a = 0 ∨ a = 1) ∧ ∃ b, (b = 0 ∨ b = 1) ∧ p₁ ≤ p₂ ∧ v = Val.pair (Val.ofNat a) (Val.ofNat b) (nested existentials in binding order, one per private binder: a, b; step G9.1)
added: [Cleap.Bridge.G10Choice.ind.sel,
 Cleap.Bridge.G10Choice.ind.body,
 Cleap.Bridge.G10Choice.ind.opened,
 Cleap.Bridge.G10Choice.ind.iface,
 Cleap.Bridge.G10Choice.ind.env,
 Cleap.Bridge.G10Choice.ind.envReads,
 Cleap.Bridge.G10Choice.ind.graph,
 Cleap.Bridge.G10Choice.ind.pubTyped,
 Cleap.Bridge.G10Choice.ind.graph_iff]
-/
#guard_msgs in
#logic_graph ind public p

/--
info: #logic_graph_decide Cleap.Bridge.G10Choice.ind: Cleap.Bridge.G10Choice.ind.has01: member, from `Cleap.Bridge.G10Choice.ind.graph_iff`: each shared choice's existential peeled into its two alternatives (`exists_choice_iff`), the closed condition decided (4 case(s), choices [a,
 b])
added: [Cleap.Bridge.G10Choice.ind.has01]
-/
#guard_msgs in
#logic_graph_decide ind [0, 0] (.pair (.ofNat 0) (.ofNat 1)) as has01

/--
info: #logic_graph_decide Cleap.Bridge.G10Choice.ind: Cleap.Bridge.G10Choice.ind.has10: member, from `Cleap.Bridge.G10Choice.ind.graph_iff`: each shared choice's existential peeled into its two alternatives (`exists_choice_iff`), the closed condition decided (4 case(s), choices [a,
 b])
added: [Cleap.Bridge.G10Choice.ind.has10]
-/
#guard_msgs in
#logic_graph_decide ind [0, 0] (.pair (.ofNat 1) (.ofNat 0)) as has10

/-- The control by theorem: at every input where the guard holds, `(0, 1)` is a result. -/
theorem ind_mixed (p₁ p₂ : Nat) (h : p₁ ≤ p₂) :
    selGraph ind.sel ind.body ((Val.ofNat p₁).pair (Val.ofNat p₂), ()) ((Val.ofNat 0).pair (Val.ofNat 1)) :=
  (ind.graph_iff p₁ p₂ _).mpr ⟨0, .inl rfl, 1, .inr rfl, h, rfl⟩

/-! ## H3: coverage and correctness by the public assembler -/

/--
info: #logic_derive_claims Cleap.Bridge.G10Choice.sh at Cleap.Bridge.defaultSchedule:
  route: the registered joint source theorem `Cleap.Bridge.G10Choice.sh.sourceA` (`SourceLevelA`)
  Cleap.Bridge.G10Choice.sh.certified: added, registered as `certified`
  Cleap.Bridge.G10Choice.sh.sound: added, registered as `sound`
  Cleap.Bridge.G10Choice.sh.covered: added, registered as `covered`
  Cleap.Bridge.G10Choice.sh.covered: at `Cleap.Bridge.defaultSchedule` (closer: KicsLean.Linear.intervalCloser), from the schedule facts `Cleap.Bridge.defaultSchedule_resource` and `Cleap.Bridge.defaultSchedule_leaf`; it gives each observation a witnessed label and a representing valuation, not a displayed model (C7 of doc/TASK-B8.md)
  Cleap.Bridge.G10Choice.sh.correct: added
-/
#guard_msgs in
#logic_derive_claims sh

/--
info: logic_correct% Cleap.Bridge.G10Choice.sh: correctness for the reader's relation (`logic_correct_reader%` asks for it by name), at `Cleap.Bridge.defaultSchedule`
-/
#guard_msgs in
example := logic_correct% sh

/-! ## T2: three reads, and none -/

set_option linter.unusedVariables false in
@[logic] def t2three : N × (N × N) :=
  let p : N × N := free; let z : N := N.zero <|> N.succ N.zero; atom!(p.1 ≤ p.2) &> (z, (z, z))

/--
info: Cleap.Bridge.G10Choice.t2three.sourceA: one application of `Cleap.Bridge.PairEnvJoint.SourceLevelA.env_rule2` (joint); key: Cleap.Bridge.G10Choice.t2three.guard_shape; realisation: binding 1: free, the pair hole on [0], binding 2: a shared choice of two alternatives, one decision on [1] for every read (`Real.choice`; step G10.1)
guard: an atom of 2 terms on fields 0, 1 of the pair on [0] (GSAm, GCAm; keeps the realisation)
result: keeps the realisation
registered as `source`
-/
#guard_msgs in
#logic_pair_source t2three

/--
info: #logic_graph Cleap.Bridge.G10Choice.t2three: 1 public binder(s), in source order (step G7; the joint route): p (leading unknown 0, the pair hole on [0], read by `pairAt`)
private binder: 1 bindings, as one telescope in binding order: a shared choice (one decision on [1] for every read, `Tele.choice`; step G10.1) (realised by `realises_tele`: the free values on distinct roots in one merge; step G9)
readers: the joint readers of `#logic_pair_source`, keyed by `Cleap.Bridge.G10Choice.t2three.guard_shape`; the environment reads only the public roots (`Cleap.Bridge.G10Choice.t2three.envReads`)
t2three.graph_iff: at the input p₁, p₂, the result v is in the graph exactly when ∃ z, (z = 0 ∨ z = 1) ∧ p₁ ≤ p₂ ∧ v = Val.pair (Val.ofNat z) (Val.pair (Val.ofNat z) (Val.ofNat z)) (nested existentials in binding order, one per private binder: z; step G9.1)
added: [Cleap.Bridge.G10Choice.t2three.sel,
 Cleap.Bridge.G10Choice.t2three.body,
 Cleap.Bridge.G10Choice.t2three.opened,
 Cleap.Bridge.G10Choice.t2three.iface,
 Cleap.Bridge.G10Choice.t2three.env,
 Cleap.Bridge.G10Choice.t2three.envReads,
 Cleap.Bridge.G10Choice.t2three.graph,
 Cleap.Bridge.G10Choice.t2three.pubTyped,
 Cleap.Bridge.G10Choice.t2three.graph_iff]
-/
#guard_msgs in
#logic_graph t2three public p

set_option linter.unusedVariables false in
@[logic] def t2zero : N × N :=
  let p : N × N := free; let z : N := N.zero <|> N.succ N.zero; atom!(p.1 ≤ p.2) &> (p.1, p.2)

/--
info: Cleap.Bridge.G10Choice.t2zero.sourceA: one application of `Cleap.Bridge.PairEnvJoint.SourceLevelA.env_rule2` (joint); key: Cleap.Bridge.G10Choice.t2zero.guard_shape; realisation: binding 1: free, the pair hole on [0], binding 2: a shared choice of two alternatives, one decision on [1] for every read (`Real.choice`; step G10.1)
guard: an atom of 2 terms on fields 0, 1 of the pair on [0] (GSAm, GCAm; keeps the realisation)
result: keeps the realisation
registered as `source`
-/
#guard_msgs in
#logic_pair_source t2zero

/--
info: #logic_graph Cleap.Bridge.G10Choice.t2zero: 1 public binder(s), in source order (step G7; the joint route): p (leading unknown 0, the pair hole on [0], read by `pairAt`)
private binder: 1 bindings, as one telescope in binding order: a shared choice (one decision on [1] for every read, `Tele.choice`; step G10.1) (realised by `realises_tele`: the free values on distinct roots in one merge; step G9)
readers: the joint readers of `#logic_pair_source`, keyed by `Cleap.Bridge.G10Choice.t2zero.guard_shape`; the environment reads only the public roots (`Cleap.Bridge.G10Choice.t2zero.envReads`)
t2zero.graph_iff: at the input p₁, p₂, the result v is in the graph exactly when ∃ z, (z = 0 ∨ z = 1) ∧ p₁ ≤ p₂ ∧ v = Val.pair (Val.ofNat p₁) (Val.ofNat p₂) (nested existentials in binding order, one per private binder: z; step G9.1)
added: [Cleap.Bridge.G10Choice.t2zero.sel,
 Cleap.Bridge.G10Choice.t2zero.body,
 Cleap.Bridge.G10Choice.t2zero.opened,
 Cleap.Bridge.G10Choice.t2zero.iface,
 Cleap.Bridge.G10Choice.t2zero.env,
 Cleap.Bridge.G10Choice.t2zero.envReads,
 Cleap.Bridge.G10Choice.t2zero.graph,
 Cleap.Bridge.G10Choice.t2zero.pubTyped,
 Cleap.Bridge.G10Choice.t2zero.graph_iff]
-/
#guard_msgs in
#logic_graph t2zero public p

/--
info: #logic_graph_covers Cleap.Bridge.G10Choice.t2zero at Cleap.Bridge.defaultSchedule: the joint route, 1 public binder(s); one application of `Cleap.Bridge.Graph.graphCovers_of_readers_tele` to the joint readers, which keep the valuation (`Keeps`), with the telescope extension `realises_tele` (`PubExt`: agreement, earlier observations, the domain at the end), from the schedule facts `Cleap.Bridge.defaultSchedule_resource` and `Cleap.Bridge.defaultSchedule_leaf`; the user's statement by D2 (`coversAt_binders_dec`)
  t2zero.coversAtRead: the same, read through t2zero.graph_iff
  the closed coverage is `Cleap.Bridge.G10Choice.t2zero.sourceA` (a private binder: no closed claim from the graph)
added: [Cleap.Bridge.G10Choice.t2zero.graphCovers,
 Cleap.Bridge.G10Choice.t2zero.coversAt,
 Cleap.Bridge.G10Choice.t2zero.coversAtRead]
-/
#guard_msgs in
#logic_graph_covers t2zero

/-! ## T3: a dependent binding after the choice consumes no root -/

set_option linter.unusedVariables false in
@[logic] def t3 : N × N :=
  let p : N × N := free; let z : N := N.zero <|> N.succ N.zero; let w : N := N.succ z
  atom!(p.1 ≤ p.2) &> (z, w)

/--
info: Cleap.Bridge.G10Choice.t3.sourceA: one application of `Cleap.Bridge.PairEnvJoint.SourceLevelA.env_rule2` (joint); key: Cleap.Bridge.G10Choice.t3.guard_shape; realisation: binding 1: free, the pair hole on [0], binding 2: a shared choice of two alternatives, one decision on [1] for every read (`Real.choice`; step G10.1), binding 3: deterministic, succ of binding 2 (one shared term, `Real.det`; step G9.2)
guard: an atom of 2 terms on fields 0, 1 of the pair on [0] (GSAm, GCAm; keeps the realisation)
result: keeps the realisation
registered as `source`
-/
#guard_msgs in
#logic_pair_source t3

/--
info: #logic_graph Cleap.Bridge.G10Choice.t3: 1 public binder(s), in source order (step G7; the joint route): p (leading unknown 0, the pair hole on [0], read by `pairAt`)
private binder: 2 bindings, as one telescope in binding order: a shared choice (one decision on [1] for every read, `Tele.choice`; step G10.1), a deterministic binding (its one value, `Real.det`) (realised by `realises_tele`: the free values on distinct roots in one merge; step G9)
readers: the joint readers of `#logic_pair_source`, keyed by `Cleap.Bridge.G10Choice.t3.guard_shape`; the environment reads only the public roots (`Cleap.Bridge.G10Choice.t3.envReads`)
t3.graph_iff: at the input p₁, p₂, the result v is in the graph exactly when ∃ z, (z = 0 ∨ z = 1) ∧ p₁ ≤ p₂ ∧ v = Val.pair (Val.ofNat z) (Val.ofNat (z + 1)) (nested existentials in binding order, one per private binder: z; step G9.1)
added: [Cleap.Bridge.G10Choice.t3.sel,
 Cleap.Bridge.G10Choice.t3.body,
 Cleap.Bridge.G10Choice.t3.opened,
 Cleap.Bridge.G10Choice.t3.iface,
 Cleap.Bridge.G10Choice.t3.env,
 Cleap.Bridge.G10Choice.t3.envReads,
 Cleap.Bridge.G10Choice.t3.graph,
 Cleap.Bridge.G10Choice.t3.pubTyped,
 Cleap.Bridge.G10Choice.t3.graph_iff]
-/
#guard_msgs in
#logic_graph t3 public p

/--
info: #logic_graph_covers Cleap.Bridge.G10Choice.t3 at Cleap.Bridge.defaultSchedule: the joint route, 1 public binder(s); one application of `Cleap.Bridge.Graph.graphCovers_of_readers_tele` to the joint readers, which keep the valuation (`Keeps`), with the telescope extension `realises_tele` (`PubExt`: agreement, earlier observations, the domain at the end), from the schedule facts `Cleap.Bridge.defaultSchedule_resource` and `Cleap.Bridge.defaultSchedule_leaf`; the user's statement by D2 (`coversAt_binders_dec`)
  t3.coversAtRead: the same, read through t3.graph_iff
  the closed coverage is `Cleap.Bridge.G10Choice.t3.sourceA` (a private binder: no closed claim from the graph)
added: [Cleap.Bridge.G10Choice.t3.graphCovers,
 Cleap.Bridge.G10Choice.t3.coversAt,
 Cleap.Bridge.G10Choice.t3.coversAtRead]
-/
#guard_msgs in
#logic_graph_covers t3

/-- The table of roots of T3's telescope, as the generator builds it (`Tele.choice` then `Tele.det`):
the choice's decision root only (Y1). -/
example : (Cleap.Bridge.Graph.Tele.det
    (Cleap.Bridge.Graph.Tele.choice (Cleap.Bridge.Graph.Tele.nil (Δ := [.pair .nat .nat])) [1]
      (.nzero) (.succ .nzero) _ _ Cleap.Bridge.DetBind.DetT.nzero
      (Cleap.Bridge.DetBind.DetT.succ Cleap.Bridge.DetBind.DetT.nzero))
    (.succ (.var .here)) _ (Cleap.Bridge.DetBind.DetT.succ (Cleap.Bridge.DetBind.DetT.var _))).roots =
    [[1]] := rfl

/-! ## T4: the mutant that duplicates the root -/

set_option linter.unusedVariables false in
@[logic] def shM : N × N :=
  let p : N × N := free; let z : N := N.zero <|> N.succ N.zero; atom!(p.1 ≤ p.2) &> (z, z)

/--
error: #logic_pair_source: the shared binding 2 is realised on two roots ([1] and [1, 0])
-/
#guard_msgs in
set_option logic.pairSource.mutantSplitChoiceRoot true in
#logic_pair_source shM

-- The retry without the mutant.
/--
info: Cleap.Bridge.G10Choice.shM.sourceA: one application of `Cleap.Bridge.PairEnvJoint.SourceLevelA.env_rule2` (joint); key: Cleap.Bridge.G10Choice.shM.guard_shape; realisation: binding 1: free, the pair hole on [0], binding 2: a shared choice of two alternatives, one decision on [1] for every read (`Real.choice`; step G10.1)
guard: an atom of 2 terms on fields 0, 1 of the pair on [0] (GSAm, GCAm; keeps the realisation)
result: keeps the realisation
registered as `source`
-/
#guard_msgs in
#logic_pair_source shM

/-- **Y4 catches the mutant's statement**: the reading a root-duplicating generator would give
(two independent choices, `ind`'s form) is not the shared graph. -/
example : ¬ ∀ v, selGraph sh.sel sh.body ((Val.ofNat 0).pair (Val.ofNat 0), ()) v ↔
    ∃ a, (a = 0 ∨ a = 1) ∧ ∃ b, (b = 0 ∨ b = 1) ∧ 0 ≤ 0 ∧ v = (Val.ofNat a).pair (Val.ofNat b) :=
  fun h => sh.noMix01 ((h _).mpr ⟨0, .inl rfl, 1, .inr rfl, Nat.le_refl 0, rfl⟩)

/-! ## T5 (Y7): readers return components; refusals checked by their reasons -/

open Lean Meta in
/--
info: fieldPairOf? field: KicsLean.ID.prog [0]; root: <not-available>
---
info: ctorDecisionOf? ctor: some ((1, 0)); alias: none
---
info: pairTyOf? pair: true; nat: false
---
info: isPairNatTy nat (PR 273's panic): false
---
info: tmResultTy? Ty.nat: false
-/
#guard_msgs in
#eval show MetaM Unit from do
  let fld := mkApp2 (mkConst ``KicsLean.ID.arg) (mkNatLit 1) (mkApp (mkConst ``KicsLean.ID.prog)
    (← mkListLit (mkConst ``Nat) [mkNatLit 0]))
  let prog := mkApp (mkConst ``KicsLean.ID.prog) (← mkListLit (mkConst ``Nat) [mkNatLit 0])
  logInfo m!"fieldPairOf? field: {← Cleap.Meta.PairEnvEmit.fieldPairOf? fld}; root: {← Cleap.Meta.PairEnvEmit.fieldPairOf? prog}"
  let dec := mkApp2 (mkConst ``KicsLean.Decision.ctor) (mkNatLit 1) (mkNatLit 0)
  let ali := mkApp (mkConst ``KicsLean.Decision.alias) prog
  logInfo m!"ctorDecisionOf? ctor: {← Cleap.Meta.PairEnvEmit.ctorDecisionOf? dec}; alias: {← Cleap.Meta.PairEnvEmit.ctorDecisionOf? ali}"
  let nat := mkConst ``Cleap.Source.Ty.nat
  let pr := mkApp2 (mkConst ``Cleap.Source.Ty.pair) nat nat
  logInfo m!"pairTyOf? pair: {(Cleap.Bridge.GraphGen.pairTyOf? pr).isSome}; nat: {(Cleap.Bridge.GraphGen.pairTyOf? nat).isSome}"
  logInfo m!"isPairNatTy nat (PR 273's panic): {← Cleap.Bridge.GraphGen.isPairNatTy nat}"
  logInfo m!"tmResultTy? Ty.nat: {(Cleap.Meta.PairGen.tmResultTy? nat).isSome}"

set_option linter.unusedVariables false in
/-- An alternative that reads a free binding and one that is a numeral: both are recognised
(`jaltRead`), so the source is served. -/
@[logic] def mixedAlt : N × N :=
  let p : N × N := free; let y : N := free; let z : N := y <|> N.succ (N.succ N.zero)
  atom!(p.1 ≤ y) &> (z, z)

/--
info: Cleap.Bridge.G10Choice.mixedAlt.sourceA: one application of `Cleap.Bridge.PairEnvJoint.SourceLevelA.env_rule2` (joint); key: Cleap.Bridge.G10Choice.mixedAlt.guard_shape; realisation: binding 1: free, the pair hole on [0], binding 2: free, the hole on [1], binding 3: a shared choice of two alternatives, one decision on [2] for every read (`Real.choice`; step G10.1)
guard: an atom of 2 terms (field 0, the number on [1]; fields of the pair on [0]) (GSAm, GCAm; keeps the realisation)
result: keeps the realisation
registered as `source`
-/
#guard_msgs in
#logic_pair_source mixedAlt

set_option linter.unusedVariables false in
/-- A choice read by the guard's atom: refused. The refusal comes from the existing check that
the program does not choose before the pair (the guard would split on the decision); G10's own
refusal of an atom operand bound by a choice (`jointParts`) is the second line of defence. -/
@[logic] def atomChoice : N × N :=
  let p : N × N := free; let y : N := free; let z : N := y <|> N.succ y; atom!(p.1 ≤ z) &> (y, y)

/--
error: #logic_pair_source: a pair below a choice (the program chooses before the pair)
-/
#guard_msgs in
#logic_pair_source atomChoice

set_option linter.unusedVariables false in
@[logic] def freeOnly : N × N :=
  let p : N × N := free; let y : N := free; atom!(p.1 ≤ y) &> (y, y)

/--
info: Cleap.Bridge.G10Choice.freeOnly.sourceA: one application of `Cleap.Bridge.PairEnvJoint.SourceLevelA.env_rule2` (joint); key: Cleap.Bridge.G10Choice.freeOnly.guard_shape; realisation: binding 1: free, the pair hole on [0], binding 2: free, the hole on [1]
guard: an atom of 2 terms (field 0, the number on [1]; fields of the pair on [0]) (GSAm, GCAm; keeps the realisation)
result: keeps the realisation
registered as `source`
-/
#guard_msgs in
#logic_pair_source freeOnly

/--
info: #logic_graph Cleap.Bridge.G10Choice.freeOnly: 1 public binder(s), in source order (step G7; the joint route): p (leading unknown 0, the pair hole on [0], read by `pairAt`)
private binder: one, the number hole on [1] (realised by the extension rule, `realises_priv`)
readers: the joint readers of `#logic_pair_source`, keyed by `Cleap.Bridge.G10Choice.freeOnly.guard_shape`; the environment reads only the public roots (`Cleap.Bridge.G10Choice.freeOnly.envReads`)
freeOnly.graph_iff: at the input p₁, p₂, the result v is in the graph exactly when ∃ y, p₁ ≤ y ∧ v = Val.pair (Val.ofNat y) (Val.ofNat y) (the existential form: the private unknown is not the result, so it stays quantified)
added: [Cleap.Bridge.G10Choice.freeOnly.sel,
 Cleap.Bridge.G10Choice.freeOnly.body,
 Cleap.Bridge.G10Choice.freeOnly.opened,
 Cleap.Bridge.G10Choice.freeOnly.iface,
 Cleap.Bridge.G10Choice.freeOnly.env,
 Cleap.Bridge.G10Choice.freeOnly.envReads,
 Cleap.Bridge.G10Choice.freeOnly.graph,
 Cleap.Bridge.G10Choice.freeOnly.pubTyped,
 Cleap.Bridge.G10Choice.freeOnly.graph_iff]
-/
#guard_msgs in
#logic_graph freeOnly public p

/--
info: #logic_graph_decide Cleap.Bridge.G10Choice.freeOnly: Cleap.Bridge.G10Choice.freeOnly.x: excluded, from `Cleap.Bridge.G10Choice.freeOnly.graph_iff`: each private unknown is the number that an equation of the graph gives it, and a condition or a field fails there: the second field is 1, and the query gives 0 there at y = 0 (from the first field)
added: [Cleap.Bridge.G10Choice.freeOnly.x]
-/
#guard_msgs in
#logic_graph_decide freeOnly [0, 0] (.pair (.ofNat 0) (.ofNat 1)) as x

/--
error: #logic_graph_decide: `Cleap.Bridge.G10Choice.sh.noMix01` already exists; the generator does not overwrite or reuse it
-/
#guard_msgs in
#logic_graph_decide sh [0, 0] (.pair (.ofNat 0) (.ofNat 1)) as noMix01

/-! ## The readable theorem is the recorded one (Codex review of PR 283)

`#logic_graph_decide` resolves the readable theorem through its record (`readRecord?`), as the other
graph requests do: a theorem registered under another name is used, and a declaration that only has
the conventional name is not. -/

-- A registered readable theorem (`E10Tests.relU_read`, the graph restated) is found by its record;
-- its right side is not a closed condition, so the point is refused with that reason.
/--
error: #logic_graph_decide: the point is not decided: after peeling the shared choices [], the condition of `Cleap.Bridge.E10Tests.relU_read` is not decided by `decide`
-/
#guard_msgs in
#logic_graph_decide Cleap.Bridge.E10Tests.relU [0, 0] (.ofNat 0) as dec0

set_option linter.unusedVariables false in
@[logic] def unreg : N × N :=
  let p : N × N := free; let z : N := N.zero <|> N.succ N.zero; atom!(p.1 ≤ p.2) &> (z, z)

#logic_pair_source unreg

/-- A theorem with the conventional name but no record (no `#logic_graph`, no registration). -/
theorem unreg.graph_iff (_p₁ _p₂ : Nat) (_v : Val (.pair .nat .nat)) : True ↔ True := Iff.rfl

/--
error: #logic_graph_decide: `Cleap.Bridge.G10Choice.unreg` has no readable theorem: run `#logic_graph Cleap.Bridge.G10Choice.unreg public …` first, or register one with `@[logic_graph_read Cleap.Bridge.G10Choice.unreg]`
-/
#guard_msgs in
#logic_graph_decide unreg [0, 0] (.pair (.ofNat 0) (.ofNat 1)) as bogus

/-! ## Y8: an alternative outside the recognised ones

Three alternatives were refused here (REPORT-G10 D2); step G11.4 serves them as a tree
(`Cleap/Bridge/G11Tree.lean`). An alternative that is not a number of the earlier bindings stays
refused, with the reason. -/

@[logic] def altGuard : N × N :=
  let p : N × N := free; let z : N := N.zero <|> (atom!(p.1 ≤ p.2) &> N.zero)
  atom!(p.1 ≤ p.2) &> (z, z)

/--
error: #logic_pair_source: an alternative of the shared choice 2, `guard`, is not recognised: the joint route reads alternatives `succ^k 0` and `succ^k y`, `y` an earlier number binding, `failed`, and choices among them (steps G10.1, G11.4)
-/
#guard_msgs in
#logic_pair_source altGuard

/-! ## Acceptance 1: G9's hand proof as a cross-check through the telescope -/

open Cleap.Bridge.ChoiceBind in
/-- `c3src` (`let y := free; let z := y ? succ y; (z, z)`) through the library's telescope: its
results are those of the body in an environment the telescope derives, so both fields are the one
value of `z`: the proposition of `c3_no_mixed`. -/
theorem c3_no_mixed_tele {a b : Val .nat} (d : Derives .nil c3src (.pair a b)) (ha : Total a)
    (hb : Total b) : a = b := by
  let T := Cleap.Bridge.Graph.Tele.choice
    (Cleap.Bridge.Graph.Tele.free (α := N.L) (Cleap.Bridge.Graph.Tele.nil (Δ := [])) [0]) [1]
    (.var .here) (.succ (.var .here)) _ _ (Cleap.Bridge.DetBind.DetT.var _)
    (Cleap.Bridge.DetBind.DetT.succ (Cleap.Bridge.DetBind.DetT.var _))
  have e : c3src = T.wrap c3body := rfl
  rw [e] at d
  obtain ⟨ρ, -, hd⟩ := (T.derives_wrap_iff c3body .nil _).mp d
  match ρ, hd with
  | .cons w _, hd =>
    rcases Derives.pair_iff.mp hd with h | ⟨v₁, v₂, e, h₁, h₂⟩
    · cases h
    · cases e
      rw [ha.le_eq (Derives.var_iff.mp h₁), hb.le_eq (Derives.var_iff.mp h₂)]

/--
info: 'Cleap.Bridge.G10Choice.c3_no_mixed_tele' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms c3_no_mixed_tele

end Cleap.Bridge.G10Choice
