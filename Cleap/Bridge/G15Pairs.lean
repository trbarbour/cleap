import Cleap.Bridge.G12Claims
import Cleap.Bridge.GraphTele

/-!
# Cleap.Bridge.G15Pairs: a match on a free pair (step G15.1)

Tests of doc/TASK-G15.md: Y1 to Y4; T1 to T6. Matching an unknown pair opens it once: the fields are its two
numbers wherever they are read. A real choice before a pair, and a choice with one alternative that no source
binding accounts for, stay refused, each in its own words.
-/

open Cleap.Std (N)
open Cleap.Std.N

set_option guard_msgs.diff false

namespace Cleap.Bridge.G15Pairs

/-! ## T1: the program of the brief, with the fields exchanged and not -/

@[logic] def swapped : N × N :=
  let p : N × N := free; match p with | (x, y) => atom!(x ≤ y) &> (y, x)

@[logic] def kept : N × N :=
  let p : N × N := free; match p with | (x, y) => atom!(x ≤ y) &> (x, y)

/--
info: swapped.sourceA: the answers of `Cleap.Bridge.G15Pairs.swapped` are exactly the observations of its source term (joint reading), registered as `source`:
  let p := free; match p with | (x, y) => atom!(x ≤ y) &> (y, x)
-/
#guard_msgs in
#logic_pair_source swapped

/--
info: #logic_graph Cleap.Bridge.G15Pairs.swapped: no public input; private bindings: free p
observation: the result, of type N × N
swapped.graph: the graph, the results the query admits
swapped.graph_iff: the result v is in the graph exactly when ∃ p₁ p₂, p₁ ≤ p₂ ∧ v = Source.Val.pair (Source.Val.ofNat p₂) (Source.Val.ofNat p₁) (the existential form: the private pair contributes two numbers, p₁ and p₂, shared by every projection of it)
-/
#guard_msgs in
#logic_graph swapped

/--
info: #logic_graph_sound Cleap.Bridge.G15Pairs.swapped:
  swapped.soundAt: every result the search represents is in the graph; it holds at every schedule
  swapped.soundAtRead: the same, read through swapped.graph_iff
  the closed soundness is `Cleap.Bridge.G15Pairs.swapped.sourceA` (a private binder: no closed claim from the graph)
-/
#guard_msgs in
#logic_graph_sound swapped

/--
info: #logic_graph_covers Cleap.Bridge.G15Pairs.swapped at `Cleap.Bridge.defaultSchedule`:
  swapped.coversAt: every result in the graph is represented, assuming the schedule's resource growth and its solver's progress along a leaf
  swapped.coversAtRead: the same, read through swapped.graph_iff
  the closed coverage is `Cleap.Bridge.G15Pairs.swapped.sourceA` (a private binder: no closed claim from the graph)
-/
#guard_msgs in
#logic_graph_covers swapped

/--
info: #logic_derive_claims Cleap.Bridge.G15Pairs.swapped (from its source theorem swapped.sourceA):
  certified: swapped.certified
  sound: swapped.sound
  covered: swapped.covered, at `Cleap.Bridge.defaultSchedule`, assuming the schedule's resource growth and its solver's progress along a leaf
  correct: swapped.correct
-/
#guard_msgs in
#logic_derive_claims swapped

/--
info: #logic_graph_decide Cleap.Bridge.G15Pairs.swapped: Cleap.Bridge.G15Pairs.swapped.member: the result is in the graph, with p₁ = 1 (from the second field), p₂ = 3 (from the first field)
-/
#guard_msgs in
#logic_graph_decide swapped [] (.pair (.ofNat 3) (.ofNat 1)) as member

/--
info: #logic_graph_decide Cleap.Bridge.G15Pairs.swapped: Cleap.Bridge.G15Pairs.swapped.excluded: the result is not in the graph: the condition `p₁ ≤ p₂` fails at p₂ = 1 (from the first field), p₁ = 3 (from the second field)
-/
#guard_msgs in
#logic_graph_decide swapped [] (.pair (.ofNat 1) (.ofNat 3)) as excluded

/--
info: kept.sourceA: the answers of `Cleap.Bridge.G15Pairs.kept` are exactly the observations of its source term (joint reading), registered as `source`:
  let p := free; match p with | (x, y) => atom!(x ≤ y) &> (x, y)
-/
#guard_msgs in
#logic_pair_source kept

/--
info: #logic_graph Cleap.Bridge.G15Pairs.kept: no public input; private bindings: free p
observation: the result, of type N × N
kept.graph: the graph, the results the query admits
kept.graph_iff: the result v is in the graph exactly when ∃ p₁ p₂, p₁ ≤ p₂ ∧ v = Source.Val.pair (Source.Val.ofNat p₁) (Source.Val.ofNat p₂) (the existential form: the private pair contributes two numbers, p₁ and p₂, shared by every projection of it)
-/
#guard_msgs in
#logic_graph kept

/--
info: #logic_derive_claims Cleap.Bridge.G15Pairs.kept (from its source theorem kept.sourceA):
  certified: kept.certified
  sound: kept.sound
  covered: kept.covered, at `Cleap.Bridge.defaultSchedule`, assuming the schedule's resource growth and its solver's progress along a leaf
  correct: kept.correct
-/
#guard_msgs in
#logic_derive_claims kept

/--
info: #logic_graph_decide Cleap.Bridge.G15Pairs.kept: Cleap.Bridge.G15Pairs.kept.member: the result is in the graph, with p₁ = 1 (from the first field), p₂ = 3 (from the second field)
-/
#guard_msgs in
#logic_graph_decide kept [] (.pair (.ofNat 1) (.ofNat 3)) as member

/--
info: #logic_graph_decide Cleap.Bridge.G15Pairs.kept: Cleap.Bridge.G15Pairs.kept.excluded: the result is not in the graph: the condition `p₁ ≤ p₂` fails at p₁ = 3 (from the first field), p₂ = 1 (from the second field)
-/
#guard_msgs in
#logic_graph_decide kept [] (.pair (.ofNat 3) (.ofNat 1)) as excluded

/-! The long report names the pair, its second name, and the opening. -/

@[logic] def told : N × N :=
  let p : N × N := free; match p with | (x, y) => atom!(x ≤ y) &> (y, x)

/--
info: Cleap.Bridge.G15Pairs.told.sourceA: one application of `Cleap.Bridge.PairEnvJoint.SourceLevelA.env_rule2` (joint); key: Cleap.Bridge.G15Pairs.told.guard_shape; realisation: binding 1: free, the pair hole on [0], binding 2: another name of the pair 1 (its one root; step G15.1)
opened: the pairs on [[0]], each by a choice with one alternative, its constructor; the program is cut at fuel 0 and the same from fuel 1 on (layered_value_cut; step G16)
guard: an atom of 2 terms on fields 0, 1 of the pair on [0] (GSAm, GCAm; keeps the realisation)
result: keeps the realisation
registered as `source`
-/
#guard_msgs in
set_option cleap.messages.long true in
#logic_pair_source told

/-! ## The same without a guard, on a `free` matched where it stands, below a public number, and with a number result -/

@[logic] def noGuard : N × N := let p : N × N := free; match p with | (x, y) => (y, x)

@[logic] def noField : N × N := let p : N × N := free; match p with | (_, _) => (N.zero, N.succ N.zero)

@[logic] def direct : N × N := match (free : N × N) with | (x, y) => atom!(x ≤ y) &> (y, x)

@[logic] def below : N × N :=
  let z : N := free; let p : N × N := free; match p with | (x, y) => atom!(x ≤ y) &> (z, x)

@[logic] def number : N :=
  let p : N × N := free; match p with | (x, y) => atom!(2 * x + y ≤ 3) &> y

@[logic] def pubPair : N × N :=
  let p : N × N := free; match p with | (x, y) => atom!(x ≤ y) &> (y, x)

/--
info: noGuard.source: the answers of `Cleap.Bridge.G15Pairs.noGuard` are exactly the observations of its source term, registered as `source`:
  let p := free; match p with | (x, y) => (y, x)
-/
#guard_msgs in
#logic_pair_source noGuard

/--
info: #logic_graph Cleap.Bridge.G15Pairs.noGuard: no public input; private bindings: free p
observation: the result, of type N × N
noGuard.graph: the graph, the results the query admits
noGuard.graph_iff: the result v is in the graph exactly when ∃ p₁ p₂, v = Source.Val.pair (Source.Val.ofNat p₂) (Source.Val.ofNat p₁) (the existential form: the private pair contributes two numbers, p₁ and p₂, shared by every projection of it)
-/
#guard_msgs in
#logic_graph noGuard

/--
info: #logic_graph_sound Cleap.Bridge.G15Pairs.noGuard:
  noGuard.soundAt: every result the search represents is in the graph; it holds at every schedule
  noGuard.soundAtRead: the same, read through noGuard.graph_iff
  the closed soundness is `Cleap.Bridge.G15Pairs.noGuard.source` (a private binder: no closed claim from the graph)
-/
#guard_msgs in
#logic_graph_sound noGuard

/--
info: #logic_graph_covers Cleap.Bridge.G15Pairs.noGuard at `Cleap.Bridge.defaultSchedule`:
  noGuard.coversAt: every result in the graph is represented, assuming the schedule's resource growth and its solver's progress along a leaf
  noGuard.coversAtRead: the same, read through noGuard.graph_iff
  the closed coverage is `Cleap.Bridge.G15Pairs.noGuard.source` (a private binder: no closed claim from the graph)
-/
#guard_msgs in
#logic_graph_covers noGuard

/--
info: #logic_derive_claims Cleap.Bridge.G15Pairs.noGuard (from its source theorem noGuard.sourceA):
  certified: noGuard.certified
  sound: noGuard.sound
  covered: noGuard.covered, at `Cleap.Bridge.defaultSchedule`, assuming the schedule's resource growth and its solver's progress along a leaf
  correct: noGuard.correct
-/
#guard_msgs in
#logic_derive_claims noGuard

/--
info: #logic_graph_decide Cleap.Bridge.G15Pairs.noGuard: Cleap.Bridge.G15Pairs.noGuard.member: the result is in the graph, with p₁ = 0 (from the second field), p₂ = 5 (from the first field)
-/
#guard_msgs in
#logic_graph_decide noGuard [] (.pair (.ofNat 5) (.ofNat 0)) as member

/--
info: noField.source: the answers of `Cleap.Bridge.G15Pairs.noField` are exactly the observations of its source term, registered as `source`:
  let p := free; match p with | (n, n_1) => (0, 1)
-/
#guard_msgs in
#logic_pair_source noField

/--
info: #logic_graph Cleap.Bridge.G15Pairs.noField: no public input; private bindings: free p
observation: the result, of type N × N
noField.graph: the graph, the results the query admits
noField.graph_iff: the result v is in the graph exactly when v = Source.Val.pair (Source.Val.ofNat 0) (Source.Val.ofNat 1) (`p` is never used: its type has a value, so it leaves the statement)
-/
#guard_msgs in
#logic_graph noField

/--
info: #logic_graph_sound Cleap.Bridge.G15Pairs.noField:
  noField.soundAt: every result the search represents is in the graph; it holds at every schedule
  noField.soundAtRead: the same, read through noField.graph_iff
  the closed soundness is `Cleap.Bridge.G15Pairs.noField.source` (a private binder: no closed claim from the graph)
-/
#guard_msgs in
#logic_graph_sound noField

/--
info: #logic_graph_covers Cleap.Bridge.G15Pairs.noField at `Cleap.Bridge.defaultSchedule`:
  noField.coversAt: every result in the graph is represented, assuming the schedule's resource growth and its solver's progress along a leaf
  noField.coversAtRead: the same, read through noField.graph_iff
  the closed coverage is `Cleap.Bridge.G15Pairs.noField.source` (a private binder: no closed claim from the graph)
-/
#guard_msgs in
#logic_graph_covers noField

/--
info: #logic_derive_claims Cleap.Bridge.G15Pairs.noField (from its source theorem noField.sourceA):
  certified: noField.certified
  sound: noField.sound
  covered: noField.covered, at `Cleap.Bridge.defaultSchedule`, assuming the schedule's resource growth and its solver's progress along a leaf
  correct: noField.correct
-/
#guard_msgs in
#logic_derive_claims noField

/--
info: #logic_graph_decide Cleap.Bridge.G15Pairs.noField: Cleap.Bridge.G15Pairs.noField.member: the result is in the graph (its condition holds, by `decide`)
-/
#guard_msgs in
#logic_graph_decide noField [] (.pair (.ofNat 0) (.ofNat 1)) as member

/--
info: #logic_graph_decide Cleap.Bridge.G15Pairs.noField: Cleap.Bridge.G15Pairs.noField.excluded: the result is not in the graph: its condition does not hold (by `decide`)
-/
#guard_msgs in
#logic_graph_decide noField [] (.pair (.ofNat 1) (.ofNat 0)) as excluded

/--
info: direct.sourceA: the answers of `Cleap.Bridge.G15Pairs.direct` are exactly the observations of its source term (joint reading), registered as `source`:
  match free with | (x, y) => atom!(x ≤ y) &> (y, x)
-/
#guard_msgs in
#logic_pair_source direct

/--
info: #logic_graph Cleap.Bridge.G15Pairs.direct: no public input; private bindings: free d_2
observation: the result, of type N × N
direct.graph: the graph, the results the query admits
direct.graph_iff: the result v is in the graph exactly when ∃ p₁ p₂, p₁ ≤ p₂ ∧ v = Source.Val.pair (Source.Val.ofNat p₂) (Source.Val.ofNat p₁) (the existential form: the private pair contributes two numbers, p₁ and p₂, shared by every projection of it)
-/
#guard_msgs in
#logic_graph direct

/--
info: #logic_derive_claims Cleap.Bridge.G15Pairs.direct (from its source theorem direct.sourceA):
  certified: direct.certified
  sound: direct.sound
  covered: direct.covered, at `Cleap.Bridge.defaultSchedule`, assuming the schedule's resource growth and its solver's progress along a leaf
  correct: direct.correct
-/
#guard_msgs in
#logic_derive_claims direct

/--
info: below.sourceA: the answers of `Cleap.Bridge.G15Pairs.below` are exactly the observations of its source term (joint reading), registered as `source`:
  let z := free; let p := free; match p with | (x, y) => atom!(x ≤ y) &> (z, x)
-/
#guard_msgs in
#logic_pair_source below

/--
info: #logic_graph Cleap.Bridge.G15Pairs.below: public input z : N; private bindings: free p
observation: the result, of type N × N
below.graph: the graph, relating each public input to the results it admits
below.graph_iff: at the input z, the result v is in the graph exactly when ∃ p₁ p₂, p₁ ≤ p₂ ∧ v = Source.Val.pair (Source.Val.ofNat z) (Source.Val.ofNat p₁) (the existential form: the private pair contributes two numbers, p₁ and p₂, shared by every projection of it)
-/
#guard_msgs in
#logic_graph below public z

/--
info: #logic_graph_sound Cleap.Bridge.G15Pairs.below:
  below.soundAt: at each public input, every result the search represents is in the graph; it holds at every schedule
  below.soundAtRead: the same, read through below.graph_iff
  the closed soundness is `Cleap.Bridge.G15Pairs.below.sourceA` (a private binder: no closed claim from the graph)
-/
#guard_msgs in
#logic_graph_sound below

/--
info: #logic_graph_covers Cleap.Bridge.G15Pairs.below at `Cleap.Bridge.defaultSchedule`:
  below.coversAt: at each public input, every result in the graph is represented, assuming the schedule's resource growth and its solver's progress along a leaf
  below.coversAtRead: the same, read through below.graph_iff
  the closed coverage is `Cleap.Bridge.G15Pairs.below.sourceA` (a private binder: no closed claim from the graph)
-/
#guard_msgs in
#logic_graph_covers below

/--
info: number.sourceA: the answers of `Cleap.Bridge.G15Pairs.number` are exactly the observations of its source term (joint reading), registered as `source`:
  let p := free; match p with | (x, y) => atom!(2 * x + y ≤ 3) &> y
-/
#guard_msgs in
#logic_pair_source number

/--
info: #logic_graph Cleap.Bridge.G15Pairs.number: no public input; private bindings: free p
observation: the result, of type N
number.graph: the graph, the results the query admits
number.graph_iff: the result v is in the graph exactly when ∃ p₁ p₂, 2 * p₁ + p₂ ≤ 3 ∧ v = Source.Val.ofNat p₂ (the existential form: the private pair contributes two numbers, p₁ and p₂, shared by every projection of it)
-/
#guard_msgs in
#logic_graph number

/--
info: #logic_graph_sound Cleap.Bridge.G15Pairs.number:
  number.soundAt: every result the search represents is in the graph; it holds at every schedule
  number.soundAtRead: the same, read through number.graph_iff
  the closed soundness is `Cleap.Bridge.G15Pairs.number.sourceA` (a private binder: no closed claim from the graph)
-/
#guard_msgs in
#logic_graph_sound number

/--
info: #logic_graph_covers Cleap.Bridge.G15Pairs.number at `Cleap.Bridge.defaultSchedule`:
  number.coversAt: every result in the graph is represented, assuming the schedule's resource growth and its solver's progress along a leaf
  number.coversAtRead: the same, read through number.graph_iff
  the closed coverage is `Cleap.Bridge.G15Pairs.number.sourceA` (a private binder: no closed claim from the graph)
-/
#guard_msgs in
#logic_graph_covers number

/--
info: #logic_derive_claims Cleap.Bridge.G15Pairs.number (from its source theorem number.sourceA):
  certified: number.certified
  sound: number.sound
  covered: number.covered, at `Cleap.Bridge.defaultSchedule`, assuming the schedule's resource growth and its solver's progress along a leaf
  correct: number.correct
-/
#guard_msgs in
#logic_derive_claims number

/--
info: pubPair.sourceA: the answers of `Cleap.Bridge.G15Pairs.pubPair` are exactly the observations of its source term (joint reading), registered as `source`:
  let p := free; match p with | (x, y) => atom!(x ≤ y) &> (y, x)
-/
#guard_msgs in
#logic_pair_source pubPair

/--
info: #logic_graph Cleap.Bridge.G15Pairs.pubPair: public input p : N × N; private bindings: none
observation: the result, of type N × N
pubPair.graph: the graph, relating each public input to the results it admits
pubPair.graph_iff: at the input p₁, p₂, the result v is in the graph exactly when p₁ ≤ p₂ ∧ v = Source.Val.pair (Source.Val.ofNat p₂) (Source.Val.ofNat p₁)
-/
#guard_msgs in
#logic_graph pubPair public p

/--
info: #logic_graph_sound Cleap.Bridge.G15Pairs.pubPair:
  pubPair.soundAt: at each public input, every result the search represents is in the graph; it holds at every schedule
  pubPair.soundAtRead: the same, read through pubPair.graph_iff
  the closed soundness is `Cleap.Bridge.G15Pairs.pubPair.sourceA` (a private binder: no closed claim from the graph)
-/
#guard_msgs in
#logic_graph_sound pubPair

/--
info: #logic_graph_covers Cleap.Bridge.G15Pairs.pubPair at `Cleap.Bridge.defaultSchedule`:
  pubPair.coversAt: at each public input, every result in the graph is represented, assuming the schedule's resource growth and its solver's progress along a leaf
  pubPair.coversAtRead: the same, read through pubPair.graph_iff
  the closed coverage is `Cleap.Bridge.G15Pairs.pubPair.sourceA` (a private binder: no closed claim from the graph)
-/
#guard_msgs in
#logic_graph_covers pubPair

/-! ## The pair itself in the result: the lifter puts the opened pair there, the pair of the two field holes -/

@[logic] def whole : N × N := let p : N × N := free; match p with | (x, _) => atom!(1 ≤ x) &> p

@[logic] def wholeNoGuard : N × N := let p : N × N := free; match p with | (_, _) => p

@[logic] def wholePublic : N × N := let p : N × N := free; match p with | (x, y) => atom!(y ≤ x) &> p

/--
info: whole.sourceA: the answers of `Cleap.Bridge.G15Pairs.whole` are exactly the observations of its source term (joint reading), registered as `source`:
  let p := free; match p with | (x, n) => atom!(1 ≤ x) &> p
-/
#guard_msgs in
#logic_pair_source whole

/--
info: #logic_graph Cleap.Bridge.G15Pairs.whole: no public input; private bindings: free p
observation: the result, of type N × N
whole.graph: the graph, the results the query admits
whole.graph_iff: the result v is in the graph exactly when ∃ p₁ p₂, 1 ≤ p₁ ∧ v = Source.Val.pair (Source.Val.ofNat p₁) (Source.Val.ofNat p₂) (the existential form: the private pair contributes two numbers, p₁ and p₂, shared by every projection of it)
-/
#guard_msgs in
#logic_graph whole

/--
info: #logic_graph_sound Cleap.Bridge.G15Pairs.whole:
  whole.soundAt: every result the search represents is in the graph; it holds at every schedule
  whole.soundAtRead: the same, read through whole.graph_iff
  the closed soundness is `Cleap.Bridge.G15Pairs.whole.sourceA` (a private binder: no closed claim from the graph)
-/
#guard_msgs in
#logic_graph_sound whole

/--
info: #logic_graph_covers Cleap.Bridge.G15Pairs.whole at `Cleap.Bridge.defaultSchedule`:
  whole.coversAt: every result in the graph is represented, assuming the schedule's resource growth and its solver's progress along a leaf
  whole.coversAtRead: the same, read through whole.graph_iff
  the closed coverage is `Cleap.Bridge.G15Pairs.whole.sourceA` (a private binder: no closed claim from the graph)
-/
#guard_msgs in
#logic_graph_covers whole

/--
info: #logic_derive_claims Cleap.Bridge.G15Pairs.whole (from its source theorem whole.sourceA):
  certified: whole.certified
  sound: whole.sound
  covered: whole.covered, at `Cleap.Bridge.defaultSchedule`, assuming the schedule's resource growth and its solver's progress along a leaf
  correct: whole.correct
-/
#guard_msgs in
#logic_derive_claims whole

/--
info: #logic_graph_decide Cleap.Bridge.G15Pairs.whole: Cleap.Bridge.G15Pairs.whole.member: the result is in the graph, with p₁ = 1 (from the first field), p₂ = 5 (from the second field)
-/
#guard_msgs in
#logic_graph_decide whole [] (.pair (.ofNat 1) (.ofNat 5)) as member

/--
info: #logic_graph_decide Cleap.Bridge.G15Pairs.whole: Cleap.Bridge.G15Pairs.whole.excluded: the result is not in the graph: the condition `1 ≤ p₁` fails at p₁ = 0 (from the first field)
-/
#guard_msgs in
#logic_graph_decide whole [] (.pair (.ofNat 0) (.ofNat 5)) as excluded

/--
info: wholeNoGuard.source: the answers of `Cleap.Bridge.G15Pairs.wholeNoGuard` are exactly the observations of its source term, registered as `source`:
  let p := free; match p with | (n, n_1) => p
-/
#guard_msgs in
#logic_pair_source wholeNoGuard

/--
info: #logic_graph Cleap.Bridge.G15Pairs.wholeNoGuard: no public input; private bindings: free p
observation: the result, of type N × N
wholeNoGuard.graph: the graph, the results the query admits
wholeNoGuard.graph_iff: the result v is in the graph exactly when ∃ p₁ p₂, v = Source.Val.pair (Source.Val.ofNat p₁) (Source.Val.ofNat p₂) (the existential form: the private pair contributes two numbers, p₁ and p₂, shared by every projection of it)
-/
#guard_msgs in
#logic_graph wholeNoGuard

/--
info: #logic_graph_sound Cleap.Bridge.G15Pairs.wholeNoGuard:
  wholeNoGuard.soundAt: every result the search represents is in the graph; it holds at every schedule
  wholeNoGuard.soundAtRead: the same, read through wholeNoGuard.graph_iff
  the closed soundness is `Cleap.Bridge.G15Pairs.wholeNoGuard.source` (a private binder: no closed claim from the graph)
-/
#guard_msgs in
#logic_graph_sound wholeNoGuard

/--
info: #logic_graph_covers Cleap.Bridge.G15Pairs.wholeNoGuard at `Cleap.Bridge.defaultSchedule`:
  wholeNoGuard.coversAt: every result in the graph is represented, assuming the schedule's resource growth and its solver's progress along a leaf
  wholeNoGuard.coversAtRead: the same, read through wholeNoGuard.graph_iff
  the closed coverage is `Cleap.Bridge.G15Pairs.wholeNoGuard.source` (a private binder: no closed claim from the graph)
-/
#guard_msgs in
#logic_graph_covers wholeNoGuard

/--
info: wholePublic.sourceA: the answers of `Cleap.Bridge.G15Pairs.wholePublic` are exactly the observations of its source term (joint reading), registered as `source`:
  let p := free; match p with | (x, y) => atom!(y ≤ x) &> p
-/
#guard_msgs in
#logic_pair_source wholePublic

/--
info: #logic_graph Cleap.Bridge.G15Pairs.wholePublic: public input p : N × N; private bindings: none
observation: the result, of type N × N
wholePublic.graph: the graph, relating each public input to the results it admits
wholePublic.graph_iff: at the input p₁, p₂, the result v is in the graph exactly when p₂ ≤ p₁ ∧ v = Source.Val.pair (Source.Val.ofNat p₁) (Source.Val.ofNat p₂)
-/
#guard_msgs in
#logic_graph wholePublic public p

/--
info: #logic_graph_sound Cleap.Bridge.G15Pairs.wholePublic:
  wholePublic.soundAt: at each public input, every result the search represents is in the graph; it holds at every schedule
  wholePublic.soundAtRead: the same, read through wholePublic.graph_iff
  the closed soundness is `Cleap.Bridge.G15Pairs.wholePublic.sourceA` (a private binder: no closed claim from the graph)
-/
#guard_msgs in
#logic_graph_sound wholePublic

/--
info: #logic_graph_covers Cleap.Bridge.G15Pairs.wholePublic at `Cleap.Bridge.defaultSchedule`:
  wholePublic.coversAt: at each public input, every result in the graph is represented, assuming the schedule's resource growth and its solver's progress along a leaf
  wholePublic.coversAtRead: the same, read through wholePublic.graph_iff
  the closed coverage is `Cleap.Bridge.G15Pairs.wholePublic.sourceA` (a private binder: no closed claim from the graph)
-/
#guard_msgs in
#logic_graph_covers wholePublic

/-! ## T2: the mutants. One gives the matched pair a second root, one exchanges the fields in the result only -/

@[logic] def swapped2 : N × N :=
  let p : N × N := free; match p with | (x, y) => atom!(x ≤ y) &> (y, x)

/--
error: #logic_pair_source: the shared binding 1 is realised on two roots ([0] and [0, 99])
-/
#guard_msgs in
set_option logic.pairSource.mutantOpenTwice true in
#logic_pair_source swapped2

/--
error: #logic_pair_source: the mutant `mutantSwapResultFields` reads each field of the result as the other, and its proof is refused
-/
#guard_msgs in
set_option logic.pairSource.mutantSwapResultFields true in
#logic_pair_source swapped2

-- The retry without a mutant.
#guard_msgs (drop info) in
#logic_pair_source swapped2
/-! ## T3: matching demands the pair, and not its fields (Y3) -/

@[logic] def gone : N × N := match (failed : N × N) with | (x, y) => atom!(x ≤ y) &> (y, x)

@[logic] def goneUnread : N × N := match (failed : N × N) with | (_, _) => (N.zero, N.zero)

@[logic] def half : N × N :=
  let p : N × N := (N.zero, failed); match p with | (x, _) => atom!(x ≤ 3) &> (x, x)

/--
error: #logic_pair_source: no pair is left: the program fails before it builds a pair (`Prod.L.fail` at the root)
-/
#guard_msgs in
#logic_pair_source gone

/--
error: #logic_pair_source: no pair is left: the program fails before it builds a pair (`Prod.L.fail` at the root)
-/
#guard_msgs in
#logic_pair_source goneUnread

/--
error: #logic_pair_source: the shared binding 1, whose term is `pair`, is not recognised beside an atom guard: the joint route reads `free` bindings, deterministic ones of the form `succ^k y` (step G9.2) or `succ^k 0` (step G14.1) and binary choices (step G10.1)
-/
#guard_msgs in
#logic_pair_source half

/-- A pair that fails gives failure, though no field is read. -/
example (n : Nat) (σ : KicsLean.Valuation) (w : N × N) :
    KicsLean.JointSem.semA σ (goneUnread.L n) ≠ .value w := by
  cases n <;> exact fun h => by cases h

/-- A field that fails and isn't read does no harm: the program has the result `(0, 0)`. -/
example (σ : KicsLean.Valuation) :
    KicsLean.JointSem.semA σ (half.L 1 KicsLean.Supply.root) = .value (N.zero, N.zero) := rfl

/-! ## T4: two pairs, allocated separately, each matched: four unknowns -/

@[logic] def two : N × N :=
  let p : N × N := free; let q : N × N := free
  match p with | (a, b) => match q with | (c, d) => atom!(a ≤ b) &> (c, d)

@[logic] def crossed : N × N :=
  let p : N × N := free; let q : N × N := free
  match p with | (a, b) => match q with | (_, d) => atom!(a ≤ b) &> (a, d)

@[logic] def acrossTwo : N × N :=
  let p : N × N := free; let q : N × N := free
  match p with | (a, _) => match q with | (c, _) => atom!(a ≤ c) &> (a, c)

@[logic] def twice : N × N :=
  let p : N × N := free
  match p with | (a, _) => match p with | (_, b) => atom!(a ≤ b) &> (b, a)

@[logic] def after : N × N :=
  let p : N × N := free; let q : N × N := free
  match p with | (a, b) => atom!(a ≤ b) &> match q with | (c, d) => (c, d)

/--
info: two.sourceA: the answers of `Cleap.Bridge.G15Pairs.two` are exactly the observations of its source term (joint reading), registered as `source`:
  let p := free; let q := free; match p with | (a, b) => match q with | (c, d) => atom!(a ≤ b) &> (c, d)
-/
#guard_msgs in
#logic_pair_source two

/--
info: #logic_graph Cleap.Bridge.G15Pairs.two: no public input; private bindings: free p, q
observation: the result, of type N × N
two.graph: the graph, the results the query admits
two.graph_iff: the result v is in the graph exactly when ∃ p₁ p₂ q₁ q₂, p₁ ≤ p₂ ∧ v = Source.Val.pair (Source.Val.ofNat q₁) (Source.Val.ofNat q₂) (nested existentials in binding order, one per private binder: the pair p as p₁, p₂, shared by its projections, the pair q as q₁, q₂, shared by its projections; step G9.1)
-/
#guard_msgs in
#logic_graph two

/--
info: #logic_graph_sound Cleap.Bridge.G15Pairs.two:
  two.soundAt: every result the search represents is in the graph; it holds at every schedule
  two.soundAtRead: the same, read through two.graph_iff
  the closed soundness is `Cleap.Bridge.G15Pairs.two.sourceA` (a private binder: no closed claim from the graph)
-/
#guard_msgs in
#logic_graph_sound two

/--
info: #logic_graph_covers Cleap.Bridge.G15Pairs.two at `Cleap.Bridge.defaultSchedule`:
  two.coversAt: every result in the graph is represented, assuming the schedule's resource growth and its solver's progress along a leaf
  two.coversAtRead: the same, read through two.graph_iff
  the closed coverage is `Cleap.Bridge.G15Pairs.two.sourceA` (a private binder: no closed claim from the graph)
-/
#guard_msgs in
#logic_graph_covers two

/--
info: #logic_derive_claims Cleap.Bridge.G15Pairs.two (from its source theorem two.sourceA):
  certified: two.certified
  sound: two.sound
  covered: two.covered, at `Cleap.Bridge.defaultSchedule`, assuming the schedule's resource growth and its solver's progress along a leaf
  correct: two.correct
-/
#guard_msgs in
#logic_derive_claims two

/-- The pairs are not one: the guard on the first says nothing of the second. -/
example : Graph.selGraph two.sel two.body () (.pair (.ofNat 5) (.ofNat 0)) :=
  (two.graph_iff _).mpr ⟨0, 0, 5, 0, by decide, rfl⟩

/--
info: crossed.sourceA: the answers of `Cleap.Bridge.G15Pairs.crossed` are exactly the observations of its source term (joint reading), registered as `source`:
  let p := free; let q := free; match p with | (a, b) => match q with | (n, d) => atom!(a ≤ b) &> (a, d)
-/
#guard_msgs in
#logic_pair_source crossed

/--
info: #logic_graph Cleap.Bridge.G15Pairs.crossed: no public input; private bindings: free p, q
observation: the result, of type N × N
crossed.graph: the graph, the results the query admits
crossed.graph_iff: the result v is in the graph exactly when ∃ p₁ p₂ q₁ q₂, p₁ ≤ p₂ ∧ v = Source.Val.pair (Source.Val.ofNat p₁) (Source.Val.ofNat q₂) (nested existentials in binding order, one per private binder: the pair p as p₁, p₂, shared by its projections, the pair q as q₁, q₂, shared by its projections; step G9.1)
-/
#guard_msgs in
#logic_graph crossed

/--
info: #logic_derive_claims Cleap.Bridge.G15Pairs.crossed (from its source theorem crossed.sourceA):
  certified: crossed.certified
  sound: crossed.sound
  covered: crossed.covered, at `Cleap.Bridge.defaultSchedule`, assuming the schedule's resource growth and its solver's progress along a leaf
  correct: crossed.correct
-/
#guard_msgs in
#logic_derive_claims crossed

/-- The pairs are not one: the guard on the first says nothing of the second. -/
example : Graph.selGraph crossed.sel crossed.body () (.pair (.ofNat 4) (.ofNat 0)) :=
  (crossed.graph_iff _).mpr ⟨4, 9, 3, 0, by decide, rfl⟩

-- What stays refused, by name: an atom over two pairs.
/--
error: #logic_pair_source: an atom on fields of two pairs (the joint route reads one pair per atom)
-/
#guard_msgs in
#logic_pair_source acrossTwo

-- Refused until step G16: one pair read by two names in an atom, and a match after the guard.
/--
info: twice.sourceA: the answers of `Cleap.Bridge.G15Pairs.twice` are exactly the observations of its source term (joint reading), registered as `source`:
  let p := free; match p with | (a, n) => match p with | (n_1, b) => atom!(a ≤ b) &> (b, a)
-/
#guard_msgs in
#logic_pair_source twice

/--
info: after.sourceA: the answers of `Cleap.Bridge.G15Pairs.after` are exactly the observations of its source term (joint reading), registered as `source`:
  let p := free; let q := free; match p with | (a, b) => atom!(a ≤ b) &> (match q with | (c, d) => (c, d))
-/
#guard_msgs in
#logic_pair_source after

/-! ## T5: a coin before the match stays refused, in the words it had, and `(0, 1)` comes out nowhere (Y4) -/

@[logic] def coin : N × N :=
  let p : N × N := (N.zero, N.zero) <|> (N.succ N.zero, N.succ N.zero)
  match p with | (x, y) => atom!(x ≤ y) &> (x, y)

/--
error: #logic_pair_source: a pair below a choice (the choice comes before the pair)
-/
#guard_msgs in
#logic_pair_source coin

/--
error: #logic_graph: the pair's joint readers (as for `#logic_pair_source`) refuse: a pair below a choice (the choice comes before the pair)
-/
#guard_msgs in
#logic_graph coin

/-- No reader is wrong about it either: the source term does not derive `(0, 1)`. -/
theorem coin_source : ¬ Source.Derives .nil (source% coin) (.pair (.ofNat 0) (.ofNat 1)) := by
  intro h
  obtain ⟨u, hu, h⟩ := Source.Derives.let_iff.mp h
  obtain ⟨u', hu', h⟩ := Source.Derives.let_iff.mp h
  have h := (Source.Derives.guard_iff.mp h).resolve_left (by intro e; cases e)
  obtain ⟨h₁, h₂⟩ := Source.Derives.pair_pair_iff.mp h.2
  have hl := Source.Derives.var_iff.mp hu'
  have r₁ := Source.Derives.fst_iff.mp h₁
  have r₂ := Source.Derives.snd_iff.mp h₂
  have p₁ := Source.Le.trans (Source.Derives.var_iff.mp (r₁.resolve_left (by intro e; cases e))) hl
  have p₂ := Source.Le.trans (Source.Derives.var_iff.mp (r₂.resolve_left (by intro e; cases e))) hl
  change _ ⊑ u at p₁ p₂
  rcases Source.Derives.choice_iff.mp hu with hu | hu <;>
    rcases Source.Derives.pair_iff.mp hu with rfl | ⟨a, b, rfl, ha, hb⟩ <;> cases p₁ <;> cases p₂
  · rename_i _ _ _ q
    have q := Source.Le.trans q (Source.Derives.nzero_iff.mp hb)
    cases q
  · rename_i q _ _ _
    cases q
    rcases Source.Derives.succ_iff.mp ha with e | ⟨_, e, _⟩ <;> cases e

/-- Nor has the program that result, at any fuel and under any valuation. -/
theorem coin_program (n : Nat) (σ : KicsLean.Valuation) :
    KicsLean.JointSem.semA σ (coin.L n KicsLean.Supply.root) ≠ .value (N.zero, N.succ N.zero) := by
  intro h
  cases n <;>
  · change Cleap.Std.ProdBranch.semA σ (Prod.L.choice _ _ _) = _ at h
    simp only [Cleap.Std.ProdBranch.semA] at h
    split at h
    · rename_i k _
      rcases k with _ | _ | k
      · change Cleap.Std.ProdBranch.semA σ (.guard _ _ (.mk Cleap.Std.N.L.zero Cleap.Std.N.L.zero)) = _ at h
        simp only [Cleap.Std.ProdBranch.semA] at h
        split at h <;> cases h
      · change Cleap.Std.ProdBranch.semA σ (.guard _ _ (.mk Cleap.Std.N.L.zero.succ Cleap.Std.N.L.zero.succ)) = _ at h
        simp only [Cleap.Std.ProdBranch.semA] at h
        split at h <;> cases h
      · cases h
    · cases h

/-! ## T6: a choice with one alternative written by hand is not taken for a free pair (Y1) -/

/-- A hand program with the opening's shape and no source: the alternative may be anything. -/
def hand (n : Nat) (s : KicsLean.Supply) : Prod.L Cleap.Std.N.L Cleap.Std.N.L :=
  match n with
  | 0 => .choice (.prog s) [2] fun _ => .cut
  | _ + 1 => .choice (.prog s) [2] fun _ => .mk .zero .zero

/-- One alternative without two fields. -/
def handUnit (_ : Nat) (s : KicsLean.Supply) : Prod.L Cleap.Std.N.L Cleap.Std.N.L :=
  .choice (.prog s) [0] fun _ => .mk .zero .zero

/-- One alternative and no cut at fuel 0. -/
def handEarly (_ : Nat) (s : KicsLean.Supply) : Prod.L Cleap.Std.N.L Cleap.Std.N.L :=
  .choice (.prog s) [2] fun _ => .mk .zero .zero

/-- Two alternatives: a real choice. -/
def handReal (_ : Nat) (s : KicsLean.Supply) : Prod.L Cleap.Std.N.L Cleap.Std.N.L :=
  .choice (.prog s) [0, 0] fun _ => .mk .zero .zero

/--
error: #logic_pair_source: a choice with one alternative on each of [[]]: a program alone doesn't say that it opens an unknown pair, so its alternative may not be taken for the pair (step G15.1)
-/
#guard_msgs in
#logic_pair_shape hand

/--
error: #logic_pair_source: a choice with one alternative on [] that does not have a pair's two fields: it is not the opening of an unknown pair (step G15.1)
-/
#guard_msgs in
#logic_pair_shape handUnit

/--
error: #logic_pair_source: a program below a choice with one alternative that is not cut there at fuel 0 (`Prod.L.mk`): it is not a `match` on an unknown pair (step G15.1)
-/
#guard_msgs in
#logic_pair_shape handEarly

/--
error: #logic_pair_source: a pair below a choice (the choice comes before the pair)
-/
#guard_msgs in
#logic_pair_shape handReal

/-! ## Axioms -/

/--
info: 'Cleap.Bridge.G15Open.opened_value' depends on axioms: [propext]
-/
#guard_msgs in #print axioms Cleap.Bridge.G15Open.opened_value
/--
info: 'Cleap.Bridge.G15Open.opened_result' depends on axioms: [propext]
-/
#guard_msgs in #print axioms Cleap.Bridge.G15Open.opened_result
/--
info: 'Cleap.Bridge.G15Open.unknown_opens' depends on axioms: [propext]
-/
#guard_msgs in #print axioms Cleap.Bridge.G15Open.unknown_opens
/--
info: 'Cleap.Bridge.SourceLevelA.opened_result_rule' depends on axioms: [propext]
-/
#guard_msgs in #print axioms Cleap.Bridge.SourceLevelA.opened_result_rule
/--
info: 'Cleap.Bridge.Graph.graphCovers_of_tele_fuel' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in #print axioms Cleap.Bridge.Graph.graphCovers_of_tele_fuel
/--
info: 'Cleap.Bridge.G15Pairs.swapped.correct' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in #print axioms Cleap.Bridge.G15Pairs.swapped.correct
/--
info: 'Cleap.Bridge.G15Pairs.swapped.graph_iff' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in #print axioms Cleap.Bridge.G15Pairs.swapped.graph_iff
/--
info: 'Cleap.Bridge.G15Pairs.noGuard.correct' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in #print axioms Cleap.Bridge.G15Pairs.noGuard.correct
/--
info: 'Cleap.Bridge.G15Open.FS.rebuilt' depends on axioms: [propext]
-/
#guard_msgs in #print axioms Cleap.Bridge.G15Open.FS.rebuilt
/--
info: 'Cleap.Bridge.G15Open.FC.rebuilt' depends on axioms: [propext]
-/
#guard_msgs in #print axioms Cleap.Bridge.G15Open.FC.rebuilt

end Cleap.Bridge.G15Pairs
