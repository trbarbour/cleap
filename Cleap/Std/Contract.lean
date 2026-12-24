import Cleap.Category
library_module generator
/-!
# Cleap.Std.Contract: the owners' capability contracts (step E6.3)

doc/TASK-E6.md Q5–Q7; doc/DESIGN.md D42. An owned lift is checked against **a contract of
capabilities**: per capability, the runtime classes whose instances on the lift provide it, the
operations it supports (fields of those classes), the hypotheses an instance may place on the field
types (the classes of its instance arguments), and the facts the owner proves beside the instances.

The check (`Audit/Contract.lean`, run by `Cleap/Bridge/E6Contract.lean`) reports a capability of the
table with no instance, an instance of the owner's with no row, an instance whose hypotheses on the
fields are not its row's, an operation that is no field of its row's classes, a fact that is not
declared, and (step E7.3) two instances of one class whose heads overlap and that the row doesn't
declare as a specialisation. A lift derived by `deriving Lifted` with a comparable shape is a reference test only
(`#owner_contract_reference`): equality of instance lists would enshrine accidental instances and
demand unsupported ones (D42).

Pure data: the names are written as names (not resolved here), so this module imports nothing and the
check, not the compiler, says whether each name exists.

The product's rows follow Q6: branching, the demand bound, the generator's facts, projections,
legality and joint meaning, after the rows every lift has (terms, lifting, meaning, typing, order,
scope). The demand bound is one row: step P12 folded `DemandBound.Scoped` into `DemandBound`.
-/

namespace Cleap.Std.Contract

/-- **An intentional specialisation** (step E7.3, doc/TASK-E7.md M3; step E8.5, doc/TASK-E8.md H8):
two instances of one class in a row whose heads overlap, declared on purpose. Undeclared, two
providers for an overlapping head fail the contract check (C7): which one a client gets would depend
on priority and order of declaration. Declared, the exception must carry its evidence, or it fails
(C9): the declaration alone documents an overlap but shows neither the direction of the
specialisation, nor which instance a client actually gets, nor that the two agree. -/
structure Specialisation where
  /-- The more general instance. -/
  general : Lean.Name
  /-- The instance that specialises it, the intended provider at its own head. -/
  special : Lean.Name
  /-- Why both are kept. -/
  reason : String
  /-- **The minimal client**: a definition, in a module that imports the providers' modules and
  nothing else of the project, whose value is the class at the special instance's head as instance
  resolution gives it there (`inferInstance`). Elaboration of that module chose the provider; the
  check reads the choice off the value: it must be `special`. -/
  client : Option Lean.Name := none
  /-- **The test under the combined imports**: the same kind of definition, in a module that imports
  the client's module and the providers' modules together with the rest; again `special`. -/
  combined : Option Lean.Name := none
  /-- **Agreement**: where the two providers' executable operations (data fields) differ at the
  special head, the explicit choice at the use, or a theorem that the special instance preserves
  the general one's results. Not needed where every data field agrees definitionally. -/
  agreement : Option Lean.Name := none
  deriving Repr, Inhabited

/-- One capability of an owned lift. -/
structure Row where
  /-- The capability, as D42 and the brief name it. -/
  capability : String
  /-- The runtime classes whose instances on the lift provide it. -/
  classes : List Lean.Name
  /-- The operations it supports: fields (projections) of the row's classes. -/
  operations : List Lean.Name := []
  /-- Hypotheses on the fields: the classes an instance of the row may take as instance arguments. -/
  fieldHyps : List Lean.Name := []
  /-- Facts the owner proves or defines beside the instances. -/
  facts : List Lean.Name := []
  /-- Pairs of the row's instances with overlapping heads, kept on purpose (step E7.3, C7, C8). -/
  specialisations : List Specialisation := []
  deriving Repr, Inhabited

/-- The contract of one owned lift. -/
structure LiftContract where
  /-- The lifted type, such as `Prod.L`. -/
  lift : Lean.Name
  /-- The owner's public module (`Cleap.Meta.liftOwners`). -/
  owner : Lean.Name
  rows : List Row
  deriving Repr, Inhabited

/-- The hypotheses every runtime instance of a product may take: the field types' own instances. -/
def prodBase : List Lean.Name :=
  [`KicsLean.NonDet, `KicsLean.Normalize, `KicsLean.Semantics, `KicsLean.Simulates,
   `KicsLean.TermTyping, `KicsLean.BranchTerm]

/-- **The product's contract** (Q6). -/
def prod : LiftContract where
  lift := `Prod.L
  owner := `Cleap.Std.Prod
  rows := [
    { capability := "terms"
      classes := [`KicsLean.NonDet, `KicsLean.Normalize]
      operations := [`KicsLean.NonDet.choice, `KicsLean.NonDet.fail, `KicsLean.NonDet.hole,
        `KicsLean.NonDet.guard, `KicsLean.NonDet.cut, `KicsLean.Normalize.probe]
      fieldHyps := [`KicsLean.NonDet, `KicsLean.Normalize] },
    { capability := "lifting"
      classes := [`Cleap.Lifted]
      operations := [`Cleap.Lifted.embed]
      fieldHyps := [`Cleap.Lifted] },
    { capability := "meaning"
      classes := [`KicsLean.Semantics, `KicsLean.Simulates, `KicsLean.Agrees]
      operations := [`KicsLean.Semantics.decode, `KicsLean.Semantics.sem,
        `KicsLean.Simulates.simulate, `KicsLean.Agrees.agree]
      fieldHyps := [`KicsLean.NonDet, `KicsLean.Normalize, `KicsLean.Semantics, `KicsLean.Simulates] },
    { capability := "typing"
      classes := [`KicsLean.TermTyping, `KicsLean.TypedShape]
      operations := [`KicsLean.TermTyping.typeCode, `KicsLean.TermTyping.Typed,
        `KicsLean.TypedShape.choice_typed]
      fieldHyps := [`KicsLean.NonDet, `KicsLean.Normalize, `KicsLean.Semantics, `KicsLean.TermTyping] },
    { capability := "order"
      classes := [`KicsLean.ApproxOrder, `KicsLean.ApproxRefl, `KicsLean.MonoTarget]
      operations := [`KicsLean.ApproxOrder.le, `KicsLean.ApproxRefl.refl, `KicsLean.MonoTarget.choice_le]
      fieldHyps := [`KicsLean.ApproxOrder, `KicsLean.ApproxRefl] },
    { capability := "scope"
      classes := [`KicsLean.ScopeShape, `Cleap.HoleSW]
      operations := [`KicsLean.ScopeShape.SW, `KicsLean.ScopeShape.weaken, `Cleap.HoleSW.hole_sw]
      fieldHyps := [`KicsLean.NonDet, `KicsLean.ScopeShape] },
    { capability := "branching"
      classes := [`KicsLean.BranchProbe, `KicsLean.BranchTerm, `KicsLean.AltShape,
        `KicsLean.LawfulAlts, `KicsLean.LawfulBProbe]
      operations := [`KicsLean.BranchProbe.bprobe, `KicsLean.BranchTerm.bprobe,
        `KicsLean.BranchTerm.erase, `KicsLean.BranchTerm.realize, `KicsLean.BranchTerm.semA,
        `KicsLean.AltShape.AW, `KicsLean.LawfulAlts.need_le, `KicsLean.LawfulBProbe.bprobe_approx]
      fieldHyps := prodBase ++ [`KicsLean.BranchProbe, `KicsLean.AltShape, `KicsLean.LawfulAlts,
        `KicsLean.ApproxOrder, `KicsLean.LawfulBProbe] },
    { capability := "demand bound"
      classes := [`KicsLean.DemandBound]
      operations := [`KicsLean.DemandBound.posts, `KicsLean.DemandBound.roots,
        `KicsLean.DemandBound.need_root, `KicsLean.DemandBound.posts_mem]
      fieldHyps := prodBase ++ [`KicsLean.DemandBound] },
    { capability := "generator facts"
      classes := [`KicsLean.KeyShape]
      operations := [`KicsLean.KeyShape.posts]
      fieldHyps := [`KicsLean.NonDet, `KicsLean.KeyShape]
      facts := [`Cleap.Std.ProdGen.good_of_sw, `Cleap.Std.ProdGen.kposts, `Cleap.Std.ProdGen.mk_keys,
        `Cleap.Std.ProdGen.hole_keys, `Cleap.Std.ProdGen.posts_eq] },
    { capability := "projections"
      classes := []
      facts := [`Prod.L.fstP, `Prod.L.sndP, `Cleap.Std.ProdProjSem.fstP_hole_semA,
        `Cleap.Std.ProdProjSem.sndP_hole_semA, `Cleap.Std.ProdProjSem.hole_fields] },
    { capability := "legality"
      classes := [`KicsLean.LegalShape, `KicsLean.LegalProbe, `KicsLean.LegalHole]
      operations := [`KicsLean.LegalShape.LG, `KicsLean.LegalShape.weaken, `KicsLean.LegalProbe.probe,
        `KicsLean.LegalHole.hole]
      fieldHyps := prodBase ++ [`KicsLean.LegalShape, `KicsLean.LegalProbe, `KicsLean.LegalHole] },
    { capability := "joint meaning"
      classes := [`KicsLean.JointSem, `KicsLean.LawfulJoint]
      operations := [`KicsLean.JointSem.semA, `KicsLean.LawfulJoint.semA_eq]
      fieldHyps := prodBase
      facts := [`Cleap.Std.ProdJoint.sem, `Cleap.Std.ProdJoint.JointInstance,
        `Cleap.Std.ProdJoint.joint_instance, `Cleap.Std.ProdProjSem.hole_semA_iff] },
    -- Step C6.1 (doc/TASK-C6.md K1): what a counted capsule asks of the type, and nothing else does.
    { capability := "counting", classes := [`KicsLean.OpenSteps],
      operations := [`KicsLean.OpenSteps.probe_open],
      fieldHyps := [`KicsLean.NonDet, `KicsLean.Normalize, `KicsLean.OpenSteps] }
  ]

/-- **The lifted bits' contract** (Q5): the generated instances of `deriving Lifted` and their
connection, which the owner `Cleap.Std.Bool` exports. No field types, so no hypotheses. -/
def bool : LiftContract where
  lift := `Bool.L
  owner := `Cleap.Std.Bool
  rows := [
    { capability := "terms", classes := [`KicsLean.NonDet, `KicsLean.Normalize],
      operations := [`KicsLean.NonDet.choice, `KicsLean.Normalize.probe] },
    { capability := "lifting", classes := [`Cleap.Lifted, `KicsLean.Embed, `KicsLean.Known],
      operations := [`Cleap.Lifted.embed] },
    { capability := "meaning", classes := [`KicsLean.Semantics, `KicsLean.Simulates, `KicsLean.Agrees,
        `KicsLean.Completes, `KicsLean.LawfulProbe, `KicsLean.MonoSem, `KicsLean.KnownMono],
      operations := [`KicsLean.Semantics.sem, `KicsLean.Simulates.simulate] },
    { capability := "conservation", classes := [`KicsLean.Conserves, `KicsLean.ConservesScoped] },
    { capability := "typing", classes := [`KicsLean.TermTyping, `KicsLean.TypedShape],
      operations := [`KicsLean.TermTyping.typeCode] },
    { capability := "order", classes := [`KicsLean.ApproxOrder, `KicsLean.ApproxRefl, `KicsLean.MonoTarget],
      operations := [`KicsLean.ApproxOrder.le] },
    { capability := "unification", classes := [`KicsLean.Unify] },
    { capability := "scope", classes := [`KicsLean.ScopeShape, `Cleap.HoleSW, `KicsLean.KnownSW,
        `KicsLean.EmbedSW] },
    { capability := "branching", classes := [`KicsLean.BranchTerm, `KicsLean.AltShape,
        `KicsLean.LawfulAlts, `KicsLean.LawfulBProbe] },
    { capability := "demand bound", classes := [`KicsLean.DemandBound] },
    -- Step P15.3: the tier 2 combinators' key facts, by transport (`connectKeys`).
    { capability := "generator facts", classes := [`KicsLean.KeyShape, `KicsLean.KnownPosts,
        `KicsLean.EmbedPosts] },
    { capability := "legality", classes := [`KicsLean.LegalShape, `KicsLean.LegalProbe,
        `KicsLean.LegalHole] },
    { capability := "joint meaning", classes := [`KicsLean.JointSem, `KicsLean.LawfulJoint] },
    -- Step C6.1 (doc/TASK-C6.md K1): what a counted capsule asks of the type, and nothing else does.
    { capability := "counting", classes := [`KicsLean.OpenSteps],
      operations := [`KicsLean.OpenSteps.probe_open] }
  ]

/-- **The lifted numbers' contract** (step E11.1, doc/TASK-E11.md D1): the instances `deriving Lifted`
emits for `Cleap.Std.N` and their connection to the runtime, which the owner `Cleap.Std.Peano` exports,
and the owner's hole freedom (D3: adopted from a test, for the count gate). No field types, so no
hypotheses. The bridge part (`Cleap.Bridge.PeanoBridge`) holds instances of bridge classes, which no
row lists: the owner scan checks where they come from, and a contract lists runtime capabilities. -/
def nat : LiftContract where
  lift := `Cleap.Std.N.L
  owner := `Cleap.Std.Peano
  rows := [
    { capability := "terms", classes := [`KicsLean.NonDet, `KicsLean.Normalize],
      operations := [`KicsLean.NonDet.choice, `KicsLean.Normalize.probe] },
    { capability := "lifting", classes := [`Cleap.Lifted, `KicsLean.Embed, `KicsLean.Known],
      operations := [`Cleap.Lifted.embed] },
    { capability := "meaning", classes := [`KicsLean.Semantics, `KicsLean.Simulates, `KicsLean.Agrees,
        `KicsLean.Completes, `KicsLean.LawfulProbe, `KicsLean.MonoSem, `KicsLean.KnownMono],
      operations := [`KicsLean.Semantics.sem, `KicsLean.Simulates.simulate] },
    { capability := "conservation", classes := [`KicsLean.Conserves, `KicsLean.ConservesScoped] },
    { capability := "typing", classes := [`KicsLean.TermTyping, `KicsLean.TypedShape],
      operations := [`KicsLean.TermTyping.typeCode] },
    { capability := "order", classes := [`KicsLean.ApproxOrder, `KicsLean.ApproxRefl, `KicsLean.MonoTarget],
      operations := [`KicsLean.ApproxOrder.le] },
    { capability := "unification", classes := [`KicsLean.Unify] },
    { capability := "scope", classes := [`KicsLean.ScopeShape, `Cleap.HoleSW, `KicsLean.KnownSW,
        `KicsLean.EmbedSW] },
    { capability := "branching", classes := [`KicsLean.BranchTerm, `KicsLean.AltShape,
        `KicsLean.LawfulAlts, `KicsLean.LawfulBProbe] },
    { capability := "demand bound", classes := [`KicsLean.DemandBound] },
    { capability := "generator facts", classes := [`KicsLean.KeyShape, `KicsLean.KnownPosts,
        `KicsLean.EmbedPosts] },
    { capability := "legality", classes := [`KicsLean.LegalShape, `KicsLean.LegalProbe,
        `KicsLean.LegalHole] },
    { capability := "joint meaning", classes := [`KicsLean.JointSem, `KicsLean.LawfulJoint] },
    -- D3: the count gate's hole freedom, adopted from `Cleap.Tests.CapsuleCount`.
    { capability := "hole freedom", classes := [`KicsLean.HoleFree],
      operations := [`KicsLean.HoleFree.holeFree],
      facts := [`Cleap.Std.N.L.NoVar, `Cleap.Std.N.L.NoVar.not_hole, `Cleap.Std.N.L.NoVar.not_guard] },
    -- Step C6.1 (doc/TASK-C6.md K1): what a counted capsule asks of the type, and nothing else does.
    { capability := "counting", classes := [`KicsLean.OpenSteps],
      operations := [`KicsLean.OpenSteps.probe_open] }
  ]

/-- The contracts of every owned lift (`Cleap.Meta.liftOwners`, step P2.1, E3, E11), by name. -/
def named : List (Lean.Name × LiftContract) :=
  [(`Cleap.Std.Contract.prod, prod), (`Cleap.Std.Contract.bool, bool),
   (`Cleap.Std.Contract.nat, nat)]

/-- The contracts of every owned lift. -/
def all : List LiftContract := named.map (·.2)

end Cleap.Std.Contract
