import Cleap.Bridge.M1Client
import Cleap.Bridge.M2Client
import Cleap.Bridge.E9Tests

/-!
# Cleap.Bridge.R4Tests: every supported selection; one route (step R4)

doc/TASK-R4.md; Fable's ruling 1 on R4 (`/mnt/project-files/r4/fable-ruling.md`).

* **T1 (R4.1, S1).** `second` (one public number after a private one) and `twoPub` (two public
  numbers, no private unknown) through both commands, at asymmetric inputs; the source with
  `twoPub`'s binders exchanged is another graph, differing at `(1, 3)`.
* **A1 (R4.2, S4).** Step M1's realisation (the hole binder `holeB N.L`) beside the selection route
  (`numB`): the decoders agree on typed admissible valuations (`Graph.holeB_numB_dec`), both read
  totals back, the realisers agree (`Graph.holeB_numB_set`); for `bounded`, the old query and the
  generated one have the same evidence on the domain and the same status at every request.
* **T2.** A malformed root: `⊥` under one decoder, a successor of `⊥` under the other, outside the
  typed admissible domain, where A1 claims nothing.
* **T7 (S2, S3).** A duplicate name, an unknown name, no public binder: three messages.
* **T3 (R4.3, S5-S7).** The mutant returning `lo`: at `(1, 3)` the value 2 is outside the image
  (`outsideImage`); at `(3, 1)` the value 3 is excluded by absence (`letFree(guardJoint)`).
* **T4.** R3's `let y := free; guard (y = 0); 1`: 1 is excluded by neither value rule.
* **T5 (R4.4, S8, S9).** `between` with no witness supplied: `any (1, 3)` answers with the
  generated witness 1, labelled generated; `any (3, 1)` certifies absence; a wrong witness (4 at
  `(1, 3)`) cannot be supplied: no such `Witness` exists. A3 is the generated
  `between.witness?_complete`.
* **R4.5 (S10, A4).** `admCertS`, the search with one summary per chain of leading guards, returns
  what `admCert?` returns (`AbsRules.admCertS_eq`); step A1's root checker uses `rootCertS?` (the compatibility
  path; the command's search is step A4's, Fable's ruling 3). T6: models of the atom inspections of
  both searches on that path, before and after (counts in REPORT-R4).
* **R4.6 (S11).** The status keeps one tree per root (`listingOf`, `firstPerRoot_nodup`,
  `firstPerRoot_roots`): the mutant at `(3, 1)`, value 2, lists `letFree` and `outsideImage`.
* **The successor** (S7): `let y := free; guard (y ≤ 2); succ y` at 0 (outside), 4 (preimage 3, the
  guard fails), 2 (a result). Value rules where the reader reads nothing certify no value, and the command says so by name
  (Fable's fallback: the refusal tripped step A4's tables).
-/

open Cleap.Std (N)
open KicsLean (Valuation)
open Cleap.Source (Val Total Derives Env)
open Cleap.Bridge.Graph (selGraph holeB numB iface)
open Cleap.Bridge.NegTable
open Cleap.Bridge.M1Client

namespace Cleap.Bridge.R4Tests

/-! ## T1: the shapes step M1 refused, through both commands -/

@[logic] def second : N := let a : N := free; let x : N := free; atom!(a ≤ x) &> x

#guard_msgs (drop info) in
#logic_graph second public x
#guard_msgs (drop info) in
#logic_graph_sound second
#guard_msgs (drop info) in
#logic_graph_covers second
#guard_msgs (drop info) in
#logic_neg_table second rules [guardAtom, letFree, valueGuard, outsideImage]

/--
info: second.graph_iff : ∀ (x : Nat) (v : Val Source.Ty.nat),
  selGraph second.sel second.body (Val.ofNat x, ()) v ↔ ∃ a, a ≤ x ∧ v = Val.ofNat x
-/
#guard_msgs in
#check @second.graph_iff

@[logic] def twoPub : N := let x : N := free; let w : N := free; atom!(x ≤ w) &> w

#guard_msgs (drop info) in
#logic_graph twoPub public x w
#guard_msgs (drop info) in
#logic_graph_sound twoPub
#guard_msgs (drop info) in
#logic_graph_covers twoPub
#guard_msgs (drop info) in
#logic_neg_table twoPub rules [guardAtom, letFree]

/-- The source with the two binders exchanged. -/
@[logic] def twoPubS : N := let w : N := free; let x : N := free; atom!(x ≤ w) &> w

#guard_msgs (drop info) in
#logic_graph twoPubS public w x

def run2 : RunReport twoPub.ctx twoPub.L := ⟨0, Cleap.Bridge.defaultSchedule, 2⟩

/-- At `(1, 3)` (`x = 1`, `w = 3`) `twoPub` has 3; the exchanged source (`w = 1`, `x = 3`) has
nothing: a swap is never silent. -/
theorem t1_swap : selGraph twoPub.sel twoPub.body (.ofNat 1, .ofNat 3, ()) (.ofNat 3) ∧
    ∀ v, ¬ selGraph twoPubS.sel twoPubS.body (.ofNat 1, .ofNat 3, ()) v := by
  refine ⟨(twoPub.graph_iff 1 3 (.ofNat 3)).mpr ⟨by decide, rfl⟩, fun v hv => ?_⟩
  have h := ((twoPubS.graph_iff 1 3 v).mp hv).1
  omega

/-- The negative side at the asymmetric inputs: at `(3, 1)` the guard fails (`guardAtom`); at
`(1, 3)` the value 2 is not certified. -/
theorem t1_replies :
    (twoPub.replyAny (Request.any (twoPub.input 3 1)) run2).outcome.status = .absent (.inl .guardAtom) ∧
    (twoPub.reply (Request.value (twoPub.input 1 3) (.ofNat 2)) run2).outcome.status = .noRule :=
  ⟨by decide +kernel, by decide +kernel⟩

/-! ## A1: step M1's realisation beside the selection route -/

/-- Step M1's negative query for `bounded`, as its generator built it until step R4.2: one free
number at the public root, read by the hole binder. -/
noncomputable def oldBounded : NegQuery [.nat] .nat :=
  NegQuery.ofBinder
    { S := bounded.ctx, X := iface bounded.pub,
      env := fun _ σ => Env.cons ((holeB Cleap.Std.N.L (a := .nat) bounded.pub).dec σ) Env.nil,
      envReads := Cleap.Bridge.Graph.envReads_real
        (Cleap.Bridge.PairEnvKit.Real.free (α := Cleap.Std.N.L) Cleap.Bridge.PairEnvKit.Real.nil
          bounded.pub) (by decide),
      body := bounded.body,
      real := Cleap.Bridge.PairEnvKit.Real.free (α := Cleap.Std.N.L) Cleap.Bridge.PairEnvKit.Real.nil
        bounded.pub,
      real_typed := by decide, real_nodup := by decide, env_real := fun _ => rfl,
      b := holeB Cleap.Std.N.L (a := .nat) bounded.pub, env_dec := fun _ => rfl,
      typed := bounded.pubTyped,
      exhaustive := some ⟨Cleap.Bridge.Graph.holeB_exhaustive Cleap.Std.N.L bounded.pub⟩ }

/-- The two environments agree on the domain (A1 (i)). -/
theorem a1_env (ρ : Valuation) (hρ : oldBounded.dom ρ) :
    oldBounded.env 0 ρ = bounded.negQuery.env 0 ρ :=
  congrArg (Env.cons · Env.nil) (Cleap.Bridge.Graph.holeB_numB_dec bounded.pubTyped hρ.1)

/-- The same declared evidence on the domain (A1 (iv)). -/
theorem a1_tableEv {ρ : Valuation} (hρ : oldBounded.dom ρ) (v : Val .nat) :
    oldBounded.tableEv Cleap.Bridge.ValRule.libXV bounded.negTable ρ v ↔
      bounded.negQuery.tableEv Cleap.Bridge.ValRule.libXV bounded.negTable ρ v :=
  tableEv_congr bounded.negTable oldBounded bounded.negQuery rfl a1_env hρ v

/-- The same status at every value request and every absence request (A1 (iv)). -/
theorem a1_status (req : Request bounded.negQuery.body) (areq : AnyRequest bounded.negQuery.body) :
    (bounded.reply req full).outcome.status =
      (reply bounded.negChecker oldBounded bounded.negTable req full).outcome.status ∧
    (bounded.replyAny areq full).outcome.status =
      (replyAny bounded.negChecker oldBounded bounded.negTable areq full bounded.witness?).outcome.status :=
  ⟨reply_status_eq _ _ bounded.negQuery oldBounded rfl rfl req full full,
   replyAny_status_eq _ _ bounded.negQuery oldBounded rfl rfl areq full full bounded.witness?⟩

/-! ## T2: a malformed root, outside the domain -/

/-- A valuation whose root holds a successor of a term that is no number. -/
def bad : Valuation := Valuation.ofRoots fun _ => .app 1 [.app 7 []]

/-- The two decoders differ there. -/
example : (holeB Cleap.Std.N.L (a := .nat) [0]).dec bad = .bot := by decide +kernel
example : (numB [0]).dec bad = .succ .bot := by decide +kernel

/-- It is not admissible in `bounded`'s context, so A1 claims nothing there. -/
example : ¬ KicsLean.Admissible bounded.ctx bad := fun h => by
  obtain ⟨m, hm⟩ := Cleap.Bridge.Graph.numeral_of_admissible bounded.pubTyped h
  have h' : (KicsLean.GTerm.app 1 [.app 7 []]) = Cleap.Std.gn m := hm
  rcases m with _ | _ | k <;> simp [Cleap.Std.gn, KicsLean.num] at h'

/-! ## T7: names -/

@[logic] def pq : N := let x : N := free; let y : N := free; atom!(x ≤ y) &> y

/--
error: #logic_graph: `x` is named twice as public
-/
#guard_msgs in
#logic_graph pq public x x

/--
error: #logic_graph: `z` is not a leading unknown of `Cleap.Bridge.R4Tests.pq` (a binder `let z := free` before anything else); its leading unknowns are [x,
 y]
-/
#guard_msgs in
#logic_graph pq public z

/--
error: #logic_graph: name the public binders: `#logic_graph Cleap.Bridge.R4Tests.pq public x …`, each one of the leading unknowns [x,
 y] (position decides nothing); a request with no public binder is a closed request, which this command does not serve
-/
#guard_msgs in
#logic_graph pq

/-! ## T3 (R4.3, S5-S7): the mutant returning `lo`, two reasons -/

@[logic] def mutLo : N :=
  let lo : N := free; let hi : N := free; let y : N := free; atom!(lo ≤ y) &> atom!(y ≤ hi) &> lo

#guard_msgs (drop info) in
#logic_graph mutLo public lo hi
#guard_msgs (drop info) in
#logic_neg_table mutLo rules [guardAtom, letFree, valueGuard, outsideImage]

def run3 : RunReport mutLo.ctx mutLo.L := ⟨0, Cleap.Bridge.defaultSchedule, 2⟩

def m13v2 : Request mutLo.negQuery.body := Request.value (mutLo.input 1 3) (.ofNat 2)
def m31v3 : Request mutLo.negQuery.body := Request.value (mutLo.input 3 1) (.ofNat 3)
def m31v2 : Request mutLo.negQuery.body := Request.value (mutLo.input 3 1) (.ofNat 2)
def m13v1 : Request mutLo.negQuery.body := Request.value (mutLo.input 1 3) (.ofNat 1)

/--
info: certified: this value is excluded, by the rule outsideImage (tree outsideImage; witnessed at the canonical valuation of the input)
cuts of the round, beside the outcome: none
-/
#guard_msgs in
#logic_neg_show mutLo.reply m13v2 run3
/--
info: certified: no result at this input, by the rule letFree (tree letFree(guardJoint); witnessed at the canonical valuation of the input); uses library rules not enabled at the root: guardJoint (a table selects roots; subproofs come from the library)
cuts of the round, beside the outcome: none
-/
#guard_msgs in
#logic_neg_show mutLo.reply m31v3 run3
/--
info: certified: no result at this input, by the rule letFree (tree letFree(guardJoint); witnessed at the canonical valuation of the input); uses library rules not enabled at the root: guardJoint (a table selects roots; subproofs come from the library)
cuts of the round, beside the outcome: none
-/
#guard_msgs in
#logic_neg_show mutLo.reply m31v2 run3
/--
info: unanswered: no rule of the table applies (the checker is exact for the table at this input)
cuts of the round, beside the outcome: none
-/
#guard_msgs in
#logic_neg_show mutLo.reply m13v1 run3

/-- **T3** (S6): two reasons, two certificates: at `(1, 3)` the value 2 satisfies the bounds and is
outside the image (the result is `lo = 1`); at `(3, 1)` the value 3 is excluded by absence. -/
theorem t3 : (mutLo.reply m13v2 run3).outcome.status = .certified (.inr .outsideImage) .notAsked ∧
    (mutLo.reply m31v3 run3).outcome.status = .certified (.inl (.letFree .guardJoint)) .notAsked :=
  ⟨by decide +kernel, by decide +kernel⟩

/-! ## T4: a constant result is not inverted (R3's regression, against S5's rule) -/

/-- `let y := free; guard (y = 0); 1` (R3's T3). -/
def t4e : Cleap.Source.Tm [] .nat := .let_ .free (.guard (.atom .eq [(1, .here)] 0) (.succ .nzero))

/-- **T4**: neither value rule excludes 1: the image reader reads `1` as a constant equal to the
value (`any`), so no preimage is fixed and nothing is outside. -/
theorem t4 : Cleap.Bridge.ValRule.pre? Env.nil (.guard (.atom .eq [(1, .here)] 0) (.succ .nzero))
      (.ofNat 1) = some .any ∧
    Cleap.Bridge.ValRule.valGuard Env.nil t4e (.ofNat 1) = false ∧
    Cleap.Bridge.ValRule.outImage Env.nil t4e (.ofNat 1) = false := by decide

/-! ## The successor (S7, by U3's shift law) -/

/-- `let y := free; guard (y ≤ 2); succ y`. -/
def succE : Cleap.Source.Tm [] .nat :=
  .let_ .free (.guard (.atom .le [(1, .here)] (-2)) (.succ (.var .here)))

/-- 0 is outside the image of the successor; 4 has the preimage 3, where the guard fails; 2 has
the preimage 1, where it holds, and is a result. -/
example : Cleap.Bridge.ValRule.outImage Env.nil succE (.ofNat 0) = true ∧
    Cleap.Bridge.ValRule.valGuard Env.nil succE (.ofNat 4) = true ∧
    Cleap.Bridge.ValRule.valGuard Env.nil succE (.ofNat 2) = false ∧
    Cleap.Bridge.ValRule.outImage Env.nil succE (.ofNat 2) = false := by decide

/-! ## Value rules where the reader reads nothing: named in the message, no value certified -/

@[logic] def twoPubV : N := let x : N := free; let w : N := free; atom!(x ≤ w) &> w

#guard_msgs (drop info) in
#logic_graph twoPubV public x w

/--
info: #logic_neg_table Cleap.Bridge.R4Tests.twoPubV: rules [letFree,
 outsideImage] (declared roots; the specification's negative evidence is "an admissible certificate whose root is in the table holds at the input")
a table selects roots: subproofs come from the library's rules ([guardAtom,
 guardProjAtom,
 guardProj,
 fail,
 choice,
 guardJoint,
 guardBody,
 letFree,
 letCases,
 caseZero,
 caseSucc,
 pairFst,
 pairSnd,
 freeN,
 parity,
 valueGuard,
 outsideImage]), enabled or not
checker: the extended library's search, directed by the enabled roots in table order (step A4); exact for the table at an input where every enabled root's search is (guardAtom, guardProjAtom, guardProj, fail, guardJoint, letFree, valueGuard, outsideImage; freeN where every peeled body has at most two leading atoms, step A5); a reply names the enabled searches not exact at its input
read from the graph's record: the selection Cleap.Bridge.R4Tests.twoPubV.pubs and the opened body Cleap.Bridge.R4Tests.twoPubV.body (the query is built from them, NegQuery.ofNumSel: each public value on its root, the environment the positive side's)
witness: Cleap.Bridge.R4Tests.twoPubV.witness?, from the source's selection law, which does not apply to this body (it reads `let y := free; atoms; R` over one private number); generates nothing, so Cleap.Bridge.R4Tests.twoPubV.witness?_complete is not emitted
value rules: [outsideImage] read the result through the image of the private unknown (`let y := free; guards; R`, with R the unknown, a public variable, zero or a successor of such); the body of `Cleap.Bridge.R4Tests.twoPubV` has another shape, so they certify no value here
claims: Cleap.Bridge.R4Tests.twoPubV.negSound (negSound), Cleap.Bridge.R4Tests.twoPubV.negCoversRules (coversRules), registered against Cleap.Bridge.R4Tests.twoPubV.negSpec, about the run Cleap.Bridge.R4Tests.twoPubV.negRun; refComplete is not registered (not proved for this table)
added: [Cleap.Bridge.R4Tests.twoPubV.negChecker,
 Cleap.Bridge.R4Tests.twoPubV.negQuery,
 Cleap.Bridge.R4Tests.twoPubV.negTable,
 Cleap.Bridge.R4Tests.twoPubV.negSpec,
 Cleap.Bridge.R4Tests.twoPubV.negRules,
 Cleap.Bridge.R4Tests.twoPubV.negRun,
 Cleap.Bridge.R4Tests.twoPubV.negSound,
 Cleap.Bridge.R4Tests.twoPubV.negCoversRules,
 Cleap.Bridge.R4Tests.twoPubV.reply,
 Cleap.Bridge.R4Tests.twoPubV.replyAny,
 Cleap.Bridge.R4Tests.twoPubV.witness?,
 Cleap.Bridge.R4Tests.twoPubV.input,
 Cleap.Bridge.R4Tests.twoPubV.input_env]
-/
#guard_msgs in
#logic_neg_table twoPubV rules [letFree, outsideImage]

/-! ## T5 (R4.4): a generated witness, labelled -/

open Cleap.Bridge.M2Client in
/-- **T5**: no witness supplied; at `(1, 3)` the generated one, 1, labelled generated; at `(3, 1)`
absence. -/
theorem t5 : (between.replyAny (Request.any (between.input 1 3)) M2Client.full).outcome.status =
      .hasResult (.ofNat 1) .generated ∧
    (between.replyAny (Request.any (between.input 3 1)) M2Client.full).outcome.status =
      .absent (.inl (.letFree .guardJoint)) :=
  ⟨by decide +kernel, by decide +kernel⟩

open Cleap.Bridge.M2Client in
/-- **T5**: a supplied witness is checked by its type: 4 at `(1, 3)` cannot be supplied. -/
theorem t5_wrong : ¬ ∃ w : Witness between.negQuery.body (between.input 1 3), w.v = .ofNat 4 := by
  rintro ⟨w, hw⟩
  have hm := w.mem
  rw [hw] at hm
  exact Cleap.Bridge.ValRule.valGuard_excl (by decide +kernel) (Total.ofNat 4) hm

open Cleap.Bridge.M2Client in
/-- A3, generated: at a total input the source returns nothing exactly when there is no result. -/
example := @between.witness?_complete

/-! ## R4.5 (S10, A4): one summary per chain; T6, the inspections -/

/-- A4, at every term: the summarised search is the present one. -/
example {Γ : Cleap.Source.Ctx} {a : Cleap.Source.Ty} (ρ : Env Γ) (e : Cleap.Source.Tm Γ a) :
    AbsRules.admCertS ρ false e = AbsRules.admCert? ρ e :=
  AbsRules.admCertS_eq e ρ false (fun h => nomatch h)

/-- The prefix of a chain one scan inspects: up to and including the first false atom. -/
def scanLen : List Bool → Nat
  | [] => 0
  | f :: fs => if f then 1 else 1 + scanLen fs

/-- **A model of `admCert?`'s atom inspections** on a chain of leading atoms (`true`: the atom is
false): at each guard the head (`guardHead?`), then the whole chain from the head (`jointFalse`),
then, where every atom holds, the next guard. -/
def oldInsp : List Bool → Nat
  | [] => 0
  | f :: fs => if f then 1 else 1 + scanLen (f :: fs) + (if fs.any id then 0 else oldInsp fs)

/-- **A model of `admCertS`'s**: one scan of the chain; below it, nothing (`known`). -/
def newInsp (fs : List Bool) : Nat := scanLen fs

/-- One root request (`guardBody`: the subproof search on the chain below the head) and a full
listing (`guardAtom`, `guardJoint`, `guardBody`), before and after. -/
def rootOld (fs : List Bool) : Nat := oldInsp fs.tail
def rootNew (fs : List Bool) : Nat := newInsp fs.tail
def listOld (fs : List Bool) : Nat := 1 + scanLen fs + rootOld fs
def listNew (fs : List Bool) : Nat := 1 + scanLen fs + rootNew fs

/-- T6 for five atoms: all true; the first false; the last false. Columns: search before, after;
one root request before, after; a full listing before, after. -/
def t6 : List (List Nat) :=
  [[false, false, false, false, false], [true, false, false, false, false],
    [false, false, false, false, true]].map fun fs =>
      [oldInsp fs, newInsp fs, rootOld fs, rootNew fs, listOld fs, listNew fs]

/--
info: [[20, 5, 14, 4, 20, 10], [1, 1, 14, 4, 16, 6], [6, 5, 5, 4, 11, 10]]
-/
#guard_msgs in
#eval t6

/-! ## R4.6 (S11): one tree per root, in the status -/

def m31v2all : Request mutLo.negQuery.body :=
  Request.value (mutLo.input 3 1) (.ofNat 2) (listAll := true)

/--
info: certified: no result at this input, by the rule letFree (tree letFree(guardJoint); witnessed at the canonical valuation of the input); uses library rules not enabled at the root: guardJoint (a table selects roots; subproofs come from the library)
rules of the table that apply (exact listing): letFree, outsideImage
cuts of the round, beside the outcome: none
-/
#guard_msgs in
#logic_neg_show mutLo.reply m31v2all run3

/-! ## Axioms (acceptance 2: no classical axiom) -/

/--
info: 'Cleap.Bridge.R4Tests.t1_swap' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in #print axioms t1_swap
/--
info: 'Cleap.Bridge.R4Tests.t1_replies' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in #print axioms t1_replies
/--
info: 'Cleap.Bridge.R4Tests.a1_status' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in #print axioms a1_status
/--
info: 'Cleap.Bridge.R4Tests.t3' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in #print axioms t3
/--
info: 'Cleap.Bridge.R4Tests.t4' does not depend on any axioms
-/
#guard_msgs in #print axioms t4
/--
info: 'Cleap.Bridge.R4Tests.t5' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in #print axioms t5
/--
info: 'Cleap.Bridge.R4Tests.t5_wrong' depends on axioms: [propext]
-/
#guard_msgs in #print axioms t5_wrong
/--
info: 'Cleap.Bridge.ValRule.pre?_sound' depends on axioms: [propext]
-/
#guard_msgs in #print axioms Cleap.Bridge.ValRule.pre?_sound
/--
info: 'Cleap.Bridge.ValRule.outImage_excl' depends on axioms: [propext]
-/
#guard_msgs in #print axioms Cleap.Bridge.ValRule.outImage_excl
/--
info: 'Cleap.Bridge.WitnessLaw.witness?_complete' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in #print axioms Cleap.Bridge.WitnessLaw.witness?_complete
/--
info: 'Cleap.Bridge.AbsRules.admCertS_eq' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in #print axioms Cleap.Bridge.AbsRules.admCertS_eq
/--
info: 'Cleap.Bridge.NegTable.firstPerRoot_roots' depends on axioms: [propext]
-/
#guard_msgs in #print axioms Cleap.Bridge.NegTable.firstPerRoot_roots

end Cleap.Bridge.R4Tests
