import Cleap.Bridge.GraphGenPair
import Audit.RegistrationCheck
import Cleap.Bridge.E8Rollback

/-!
# Cleap.Bridge.U2Tests: the readable graph with numerals and a private unknown (step U2)

doc/TASK-U2.md. `q.graph_iff` (step U1.4) is extended item by item (`Cleap.Bridge.GraphRead`:
`TRead`, `read_guard`, `read_let`, `read_leaf`, `read_free`, `point_elim`).

* **U2.1, U2.2 (E1).** Numerals and the successor in results and in local bindings an atom reads:
  `succNum`, `numRes`, `succBound`.
* **U2.3 (E2).** One private number unknown, as an existential (`succPriv`).
* **U2.4 (E3, E4).** The existential removed when the unknown is the result (the one-point rule):
  the milestone query `ms` (`x ≤ v ∧ v ≤ 3`) and G5's query `leU2` (`x ≤ v`), on numbers; both
  claims read through the equivalence.
* **T1.** The successor of `⊥` is observable: a scratch evaluator mapping `succ ⊥` to `⊥` loses
  `succ ⊥`; `dev` keeps it. A local binding of something that is not a value: refused by name.
* **T2.** A scratch `dev` with a `free` case (one approximant for the unknown) is refuted by G5's two
  answers at `x = 2`.
* **T3.** A private unknown outside D6's shape (not the result; two atoms with coefficients 2 and
  3): the existential form, labelled.
* **T4.** Unsupported syntax (a choice): refused, the claims stay over the source term, no read
  theorem.
* **Registration, rollback.** The claims read on numbers are recorded, and rolled back on failure.
-/

namespace Cleap.Bridge.U2Tests

open KicsLean Cleap.Bridge Cleap.Bridge.Graph
open Cleap.Bridge.GraphRead (PD PEnv dev TRead)
open Cleap.Source (Val Total Derives Le Env Tm Var)
open Cleap.Std (N)

/-! ## U2.4, E3: the milestone query -/

/-- **The milestone query**: public `x`, private `y`, `x ≤ y`, `y ≤ 3`, returning `y`. -/
@[logic] def ms : N := let x : N := free; let y : N := free; atom!(x ≤ y) &> atom!(y ≤ 3) &> y

/--
info: #logic_graph Cleap.Bridge.U2Tests.ms: public input x : N; private bindings: free y
observation: the result, of type N
ms.graph: the graph, relating each public input to the results it admits
ms.graph_iff: at the input x, the number v is in the graph exactly when x ≤ v ∧ v ≤ 3 (on numbers: the private unknown is the result, removed by the one-point rule)
ms.exists_iff: at the input x, a result exists exactly when x ≤ 3 (the selection law: the guards at the lower endpoint of the private unknown's interval); ms.endpoint_mem: there the result x is one
-/
#guard_msgs in #logic_graph ms public x

/-- **E3**: the generated readable graph, on total numbers. -/
example : type_of% @ms.graph_iff = ∀ (x v : Nat),
    selGraph ms.sel ms.body (Val.ofNat x, ()) (Val.ofNat v) ↔ x ≤ v ∧ v ≤ 3 := rfl

/--
info: #logic_graph_sound Cleap.Bridge.U2Tests.ms:
  ms.soundAt: at each public input, every result the search represents is in the graph; it holds at every schedule
  ms.soundAtRead: the same, read through ms.graph_iff
-/
#guard_msgs in #logic_graph_sound ms

/--
info: #logic_graph_covers Cleap.Bridge.U2Tests.ms at `Cleap.Bridge.defaultSchedule`:
  ms.coversAt: at each public input, every result in the graph is represented, assuming the schedule's resource growth and its solver's progress along a leaf
  ms.coversAtRead: the same, read through ms.graph_iff
-/
#guard_msgs in #logic_graph_covers ms

/-- **E3, soundness read**: a represented value is a number `n` with `x ≤ n ≤ 3`. -/
example : type_of% @ms.soundAtRead = ∀ (x : Nat) (σ : Valuation) (v : Val .nat),
    PVal.gval (σ (.prog ms.pub)) = Val.ofNat x → CandRep ms.ctx ms.L scalarView σ v →
    ∃ n, v = Val.ofNat n ∧ x ≤ n ∧ n ≤ 3 := rfl

/-- **E3, coverage read**: every number `v` with `x ≤ v ≤ 3` is represented. -/
example : type_of% @ms.coversAtRead = ∀ (x v : Nat), x ≤ v ∧ v ≤ 3 →
    ∃ σ, Dom ms.ctx (iface ms.pub) σ ∧ σ (.prog ms.pub) = KicsLean.num x ∧
      LateRep ms.ctx defaultSchedule ms.L scalarView σ (Val.ofNat v) := rfl

/-- The underlying claims stay exposed (D7), unchanged. -/
example : type_of% @ms.soundAt = ∀ (x : Nat) (σ : Valuation) (v : Val .nat),
    PVal.gval (σ (.prog ms.pub)) = Val.ofNat x → CandRep ms.ctx ms.L scalarView σ v →
    numGraph ms.body x v := rfl

/-- A use: at `x = 2`, the result 3 is covered and 4 is not in the graph. -/
example : ∃ σ, Dom ms.ctx (iface ms.pub) σ ∧ σ (.prog ms.pub) = KicsLean.num 2 ∧
    LateRep ms.ctx defaultSchedule ms.L scalarView σ (Val.ofNat 3) :=
  ms.coversAtRead 2 3 ⟨by decide, by decide⟩

example : ¬ selGraph ms.sel ms.body (Val.ofNat 2, ()) (Val.ofNat 4) := fun h =>
  absurd ((ms.graph_iff 2 4).mp h).2 (by decide)

/--
info: 'Cleap.Bridge.U2Tests.ms.graph_iff' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in #print axioms ms.graph_iff

/--
info: 'Cleap.Bridge.U2Tests.ms.soundAtRead' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in #print axioms ms.soundAtRead

/--
info: 'Cleap.Bridge.U2Tests.ms.coversAtRead' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in #print axioms ms.coversAtRead

/-! ## U2.4, E4: G5's query -/

/-- G5's query (`Cleap/Bridge/G5Query.lean`'s `le`): `y` where `x ≤ y`. -/
@[logic] def leU2 : N := let x : N := free; let y : N := free; atom!(x ≤ y) &> y

#guard_msgs (drop info) in #logic_graph leU2 public x

/-- **E4.** -/
example : type_of% @leU2.graph_iff = ∀ (x v : Nat),
    selGraph leU2.sel leU2.body (Val.ofNat x, ()) (Val.ofNat v) ↔ x ≤ v := rfl

set_option linter.unusedVariables false in
/-- The degenerate case of D6: the private unknown returned with no atom (`ConjE []` is `True`). -/
@[logic] def onlyPriv : N := let x : N := free; let y : N := free; y

/--
info: #logic_graph Cleap.Bridge.U2Tests.onlyPriv: public input x : N; private bindings: free y
observation: the result, of type N
onlyPriv.graph: the graph, relating each public input to the results it admits
onlyPriv.graph_iff: at the input x, the number v is in the graph exactly when True (on numbers: the private unknown is the result, removed by the one-point rule)
onlyPriv.exists_iff: at the input x, a result exists at every input (the guards hold at the lower endpoint of the private unknown's interval whatever the input); onlyPriv.endpoint_mem: there the result 0 is one
-/
#guard_msgs in #logic_graph onlyPriv public x

example : type_of% @onlyPriv.graph_iff = ∀ (x v : Nat),
    selGraph onlyPriv.sel onlyPriv.body (Val.ofNat x, ()) (Val.ofNat v) ↔ True := rfl

/-- Two private unknowns: read since step M5.1, as nested existentials (refused by name before). -/
@[logic] def twoPriv : N :=
  let x : N := free; let y : N := free; let z : N := free; atom!(x ≤ y + z) &> y

/--
info: #logic_graph Cleap.Bridge.U2Tests.twoPriv: public input x : N; private bindings: free y, z
observation: the result, of type N
twoPriv.graph: the graph, relating each public input to the results it admits
twoPriv.graph_iff: at the input x, the number v is in the graph exactly when ∃ y z, x ≤ y + z ∧ v = y (on numbers: nested existentials in binding order, one per private binder: y, z; step G9.1)
-/
#guard_msgs in #logic_graph twoPriv public x

/-! ## U2.1, U2.2 (E1): numerals and the successor -/

/-- A numeral as the result. -/
@[logic] def numRes : N := let x : N := free; atom!(x ≤ 5) &> N.succ (N.succ (N.succ N.zero))

/--
info: #logic_graph Cleap.Bridge.U2Tests.numRes: public input x : N; private bindings: none
observation: the result, of type N
numRes.graph: the graph, relating each public input to the results it admits
numRes.graph_iff: at the input x, the result v is in the graph exactly when x ≤ 5 ∧ v = Val.ofNat 3
-/
#guard_msgs in #logic_graph numRes public x

example : type_of% @numRes.graph_iff = ∀ (x : Nat) (v : Val .nat),
    selGraph numRes.sel numRes.body (Val.ofNat x, ()) v ↔ x ≤ 5 ∧ v = Val.ofNat 3 := rfl

/-- The successor of an input as the result. -/
@[logic] def succNum : N := let x : N := free; let y : N := free; atom!(x + 1 ≤ y) &> N.succ (N.succ y)

#guard_msgs (drop info) in #logic_graph succNum public x y

example : type_of% @succNum.graph_iff = ∀ (x y : Nat) (v : Val .nat),
    selGraph succNum.sel succNum.body (Val.ofNat x, Val.ofNat y, ()) v ↔
      x + 1 ≤ y ∧ v = Val.ofNat (y + 2) := rfl

/-- The successor bound locally and read by an atom (the reader binds an operand by `let`). -/
@[logic] def succBound : N := let x : N := free; let t : N := N.succ x; atom!(t ≤ 5) &> t

#guard_msgs (drop info) in #logic_graph succBound public x

example : type_of% @succBound.graph_iff = ∀ (x : Nat) (v : Val .nat),
    selGraph succBound.sel succBound.body (Val.ofNat x, ()) v ↔
      x + 1 ≤ 5 ∧ v = Val.ofNat (x + 1) := rfl

/-! ## U2.3 (E2): a private unknown that is not the result, as an existential -/

/-- The successor of the private unknown: read (the unknown is a number in the reading, D5). Since
step U3 this is D1's shape, and the shift law removes the unknown (re-pinned: doc/trace/U3.md; the
existential form is still `twoCoef`'s, below). -/
@[logic] def succPriv : N := let x : N := free; let y : N := free; atom!(x ≤ y) &> N.succ y

/--
info: #logic_graph Cleap.Bridge.U2Tests.succPriv: public input x : N; private bindings: free y
observation: the result, of type N
succPriv.graph: the graph, relating each public input to the results it admits
succPriv.graph_iff: at the input x, the number v is in the graph exactly when 1 ≤ v ∧ x ≤ v - 1 (on numbers: the result is the private unknown plus 1, removed by the shift law; the lower bound 1 ≤ v is part of the graph)
succPriv.exists_iff: at the input x, a result exists at every input (the guards hold at the lower endpoint of the private unknown's interval whatever the input); succPriv.endpoint_mem: there the result x + 1 is one
-/
#guard_msgs in #logic_graph succPriv public x

example : type_of% @succPriv.graph_iff = ∀ (x v : Nat),
    selGraph succPriv.sel succPriv.body (Val.ofNat x, ()) (Val.ofNat v) ↔ 1 ≤ v ∧ x ≤ v - 1 := rfl

#guard_msgs (drop info) in #logic_graph_sound succPriv

/-- Soundness read through the shift form (step U3). -/
example : type_of% @succPriv.soundAtRead = ∀ (x : Nat) (σ : Valuation) (v : Val .nat),
    PVal.gval (σ (.prog succPriv.pub)) = Val.ofNat x →
    CandRep succPriv.ctx succPriv.L scalarView σ v → ∃ n, v = Val.ofNat n ∧ 1 ≤ n ∧ x ≤ n - 1 := rfl

/-! ## T1: the successor of `⊥` is an observation -/

/-- A scratch evaluator of the successor that maps `succ ⊥` to `⊥` (the rejected design). -/
def succZ : PD .nat → PD .nat
  | .num n => .num (n + 1)
  | _ => .bot

/-- `succ x` with `x` bound to `⊥` derives `succ ⊥` ... -/
theorem succ_bot_derived :
    Derives (.cons .bot .nil) (.succ (.var .here) : Tm [.nat] .nat) (.succ .bot) :=
  .succ (.var Le.bot)

/-- ... which the scratch evaluator loses: `succ ⊥` is not below its reading. -/
theorem succZ_loses : ¬ (Val.succ .bot ⊑ (succZ (PD.bot)).enc) := fun h => by cases h

/-- `dev` keeps it (`PD.suc`): the reading of `succ x` at `x := ⊥` is `succ ⊥`. -/
example : (dev (.succ (.var .here) : Tm [.nat] .nat) (.cons .bot .nil)).enc = .succ .bot := rfl

example : Derives (PEnv.cons (PD.bot : PD .nat) .nil).enc (.succ (.var .here) : Tm [.nat] .nat)
    (.succ .bot) ↔ Val.succ .bot ⊑ (dev (.succ (.var .here)) (.cons .bot .nil)).enc :=
  Cleap.Bridge.GraphRead.derives_iff_dev _ rfl _ _

/-- A local binding of a guarded term (not a value of the inputs): refused by name. -/
@[logic] def bindGuard : N := let x : N := free; let z : N := (atom!(x ≤ 2) &> x); N.succ z

/--
info: #logic_graph Cleap.Bridge.U2Tests.bindGuard: public input x : N; private bindings: other z
observation: the result, of type N
bindGuard.graph: the graph, relating each public input to the results it admits
Cleap.Bridge.U2Tests.bindGuard.graph_iff: not generated: the body is not a guard of atoms over the public input with a result built from it (a local binding of something that is not a value of the inputs (a result that is not built from the inputs (`guard`))); the claims stay over the source term
-/
#guard_msgs in #logic_graph bindGuard public x

/-! ## T2: no single approximant for a private unknown -/

/-- G5's two answers at `x = 2`, 2 and 3, refute any reading of `free` as one approximant `d`. -/
theorem no_free_dev : ¬ ∃ d : PD .nat, ∀ v, numGraph leU2.body 2 v ↔ (Total v ∧ v ⊑ d.enc) := by
  rintro ⟨d, hd⟩
  have h2 : numGraph leU2.body 2 (Val.ofNat 2) :=
    ⟨Total.ofNat 2, Derives.let_ (u := Val.ofNat 2) Derives.free
      (.guard (.atom rfl rfl) (Derives.var (Le.refl _)))⟩
  have h3 : numGraph leU2.body 2 (Val.ofNat 3) :=
    ⟨Total.ofNat 3, Derives.let_ (u := Val.ofNat 3) Derives.free
      (.guard (.atom rfl rfl) (Derives.var (Le.refl _)))⟩
  have e2 := (Total.ofNat 2).le_eq ((hd _).mp h2).2
  have e3 := (Total.ofNat 3).le_eq ((hd _).mp h3).2
  exact absurd (e2.trans e3.symm) (by decide)

/-! ## T3: outside D6's shape, the existential form, labelled -/

/-- The private unknown is not the result, in two atoms with coefficients 2 and 3. -/
@[logic] def twoCoef : N :=
  let x : N := free; let y : N := free; atom!(x ≤ 2 * y) &> atom!(3 * y ≤ x + 6) &> x

/--
info: #logic_graph Cleap.Bridge.U2Tests.twoCoef: public input x : N; private bindings: free y
observation: the result, of type N
twoCoef.graph: the graph, relating each public input to the results it admits
twoCoef.graph_iff: at the input x, the result v is in the graph exactly when ∃ y, x ≤ 2 * y ∧ 3 * y ≤ x + 6 ∧ v = Val.ofNat x (the existential form: the private unknown is not the result, so it stays quantified)
-/
#guard_msgs in #logic_graph twoCoef public x

/-! ## T4: unsupported syntax, refused; the claims over the source term -/

/-- A local binding of a choice between guarded terms. (Until step G13 the choice was the body, which is
read now: `Cleap.Bridge.G13Graph`.) -/
@[logic] def withChoice : N := let x : N := free
  let r : N := (atom!(x ≤ 0) &> x) <|> (atom!(x = 1) &> x); r

/--
info: #logic_graph Cleap.Bridge.U2Tests.withChoice: public input x : N; private bindings: choice r (1 root)
observation: the result, of type N
withChoice.graph: the graph, relating each public input to the results it admits
Cleap.Bridge.U2Tests.withChoice.graph_iff: not generated: the body is not a guard of atoms over the public input with a result built from it (a shared choice whose alternatives are not numbers of the inputs (step G10.2)); the claims stay over the source term
-/
#guard_msgs in #logic_graph withChoice public x

/--
info: #logic_graph_sound Cleap.Bridge.U2Tests.withChoice:
  withChoice.soundAt: at each public input, every result the search represents is in the graph; it holds at every schedule
-/
#guard_msgs in #logic_graph_sound withChoice

open Lean in
run_meta do
  for n in [`Cleap.Bridge.U2Tests.withChoice.graph_iff,
      `Cleap.Bridge.U2Tests.withChoice.soundAtRead] do
    if (← getEnv).contains n then throwError "T4: `{n}` must not exist"

example : type_of% @withChoice.soundAt = ∀ (x : Nat) (σ : Valuation) (v : Val .nat),
    PVal.gval (σ (.prog withChoice.pub)) = Val.ofNat x →
    CandRep withChoice.ctx withChoice.L scalarView σ v → numGraph withChoice.body x v := rfl

/-! ## Registration and rollback: the claims read on numbers -/

/-- A query in D6's shape, for the fixtures. -/
@[logic] def regM : N := let x : N := free; let y : N := free; atom!(x ≤ y) &> atom!(y ≤ 4) &> y

/--
info: rollback: command `Cleap.Bridge.GraphGenPair.elabLogicGraph`: the injected kernel failure after its own work left nothing (no declaration, no recovery axiom, no extension entry); the retry under the same names adds 15 declarations
-/
#guard_msgs in
#e8_rollback command Cleap.Bridge.GraphGenPair.elabLogicGraph in
#logic_graph regM public x
/--
info: #logic_graph Cleap.Bridge.U2Tests.regM: public input x : N; private bindings: free y
observation: the result, of type N
regM.graph: the graph, relating each public input to the results it admits
regM.graph_iff: at the input x, the number v is in the graph exactly when x ≤ v ∧ v ≤ 4 (on numbers: the private unknown is the result, removed by the one-point rule)
regM.exists_iff: at the input x, a result exists exactly when x ≤ 4 (the selection law: the guards at the lower endpoint of the private unknown's interval); regM.endpoint_mem: there the result x is one
---
info: registration: command `Cleap.Bridge.GraphGenPair.elabLogicGraph`: recorded 14, types 0, source 0, auxiliaries 1, known 0, remainder 0
  recorded Cleap.Bridge.U2Tests.regM.T (Cleap.Meta.generatedExt)
  recorded Cleap.Bridge.U2Tests.regM.body (Cleap.Meta.generatedExt)
  recorded Cleap.Bridge.U2Tests.regM.endpoint_mem (Cleap.Meta.generatedProofExt)
  recorded Cleap.Bridge.U2Tests.regM.exists_iff (Cleap.Meta.generatedProofExt)
  recorded Cleap.Bridge.U2Tests.regM.graph (Cleap.Meta.generatedExt)
  recorded Cleap.Bridge.U2Tests.regM.graph_iff (Cleap.Meta.generatedProofExt)
  recorded Cleap.Bridge.U2Tests.regM.opened (Cleap.Meta.generatedProofExt)
  recorded Cleap.Bridge.U2Tests.regM.pub (Cleap.Meta.generatedExt)
  recorded Cleap.Bridge.U2Tests.regM.pubTyped (Cleap.Meta.generatedProofExt)
  recorded Cleap.Bridge.U2Tests.regM.pubs (Cleap.Meta.generatedExt)
  recorded Cleap.Bridge.U2Tests.regM.pubsNodup (Cleap.Meta.generatedProofExt)
  recorded Cleap.Bridge.U2Tests.regM.pubsTyped (Cleap.Meta.generatedProofExt)
  recorded Cleap.Bridge.U2Tests.regM.sel (Cleap.Meta.generatedExt)
  recorded Cleap.Bridge.U2Tests.regM.toRef_eq (Cleap.Meta.generatedProofExt)
  auxiliary private _proof_<n> (tactic lemma of Cleap.Bridge.U2Tests.regM.exists_iff)
-/
#guard_msgs in
#registration_check command Cleap.Bridge.GraphGenPair.elabLogicGraph in
#logic_graph regM public x
/--
info: rollback: command `Cleap.Bridge.GraphGenPair.elabLogicGraphSound`: the injected kernel failure after its own work left nothing (no declaration, no recovery axiom, no extension entry); the retry under the same names adds 5 declarations
-/
#guard_msgs in
#e8_rollback command Cleap.Bridge.GraphGenPair.elabLogicGraphSound in
#logic_graph_sound regM
/--
info: #logic_graph_sound Cleap.Bridge.U2Tests.regM:
  regM.soundAt: at each public input, every result the search represents is in the graph; it holds at every schedule
  regM.soundAtRead: the same, read through regM.graph_iff
---
info: registration: command `Cleap.Bridge.GraphGenPair.elabLogicGraphSound`: recorded 5, types 0, source 0, auxiliaries 0, known 0, remainder 0
  recorded Cleap.Bridge.U2Tests.regM.graphSound (Cleap.Meta.generatedProofExt)
  recorded Cleap.Bridge.U2Tests.regM.snd (Cleap.Meta.generatedProofExt)
  recorded Cleap.Bridge.U2Tests.regM.sndAt (Cleap.Meta.generatedProofExt)
  recorded Cleap.Bridge.U2Tests.regM.soundAt (Cleap.Meta.generatedProofExt)
  recorded Cleap.Bridge.U2Tests.regM.soundAtRead (Cleap.Meta.generatedProofExt)
-/
#guard_msgs in
#registration_check command Cleap.Bridge.GraphGenPair.elabLogicGraphSound in
#logic_graph_sound regM
/--
info: rollback: command `Cleap.Bridge.GraphGenPair.elabLogicGraphCovers`: the injected kernel failure after its own work left nothing (no declaration, no recovery axiom, no extension entry); the retry under the same names adds 5 declarations
-/
#guard_msgs in
#e8_rollback command Cleap.Bridge.GraphGenPair.elabLogicGraphCovers in
#logic_graph_covers regM
/--
info: #logic_graph_covers Cleap.Bridge.U2Tests.regM at `Cleap.Bridge.defaultSchedule`:
  regM.coversAt: at each public input, every result in the graph is represented, assuming the schedule's resource growth and its solver's progress along a leaf
  regM.coversAtRead: the same, read through regM.graph_iff
---
info: registration: command `Cleap.Bridge.GraphGenPair.elabLogicGraphCovers`: recorded 5, types 0, source 0, auxiliaries 0, known 0, remainder 0
  recorded Cleap.Bridge.U2Tests.regM.cmpAt (Cleap.Meta.generatedProofExt)
  recorded Cleap.Bridge.U2Tests.regM.cmpF (Cleap.Meta.generatedProofExt)
  recorded Cleap.Bridge.U2Tests.regM.coversAt (Cleap.Meta.generatedProofExt)
  recorded Cleap.Bridge.U2Tests.regM.coversAtRead (Cleap.Meta.generatedProofExt)
  recorded Cleap.Bridge.U2Tests.regM.graphCovers (Cleap.Meta.generatedProofExt)
-/
#guard_msgs in
#registration_check command Cleap.Bridge.GraphGenPair.elabLogicGraphCovers in
#logic_graph_covers regM

end Cleap.Bridge.U2Tests
