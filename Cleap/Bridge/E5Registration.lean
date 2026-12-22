import Cleap.Bridge.PairGenReg
import Cleap.Bridge.B5Tests
import Cleap.Meta.Body
import Cleap.Meta.CountGate
import Cleap.Tests.CapsuleCount
import Audit.RegistrationCheck
import Cleap.Meta.PairTarget
import Cleap.Bridge.RecSupply
-- Every generator module of the library list, so that `#registration_complete` (run in
-- `Cleap/Bridge/E9Tests.lean`, which imports this module) enumerates all entry points (J3).
import Cleap.Bridge.CaseRecIndexed
import Cleap.Bridge.FaithfulProd
import Cleap.Bridge.CoverJoint
import Cleap.Bridge.PairResultRun
import Cleap.Bridge.PairSource
import Cleap.Bridge.PairSourceLemma
import Cleap.Bridge.ReachSupp
import Cleap.Bridge.Regions
import Cleap.Bridge.SourceTrees
import Cleap.Bridge.StableIdentity
import Cleap.Std.Contract
import Cleap.Bridge.GraphGenPair
import Cleap.Bridge.NEG3Complement
import Cleap.Bridge.E8Rollback
import Cleap.Bridge.NEG4Absence
import Cleap.Bridge.Printer
import Cleap.Bridge.ChoiceBind
import Cleap.Bridge.ChoicePick
import Cleap.Bridge.GraphDecide
import Cleap.Bridge.G12Claims
-- These tests pin the long reports (step U1.3: the short mode is the default).
set_option cleap.messages.long true

open Cleap.Std (N)
open Cleap.Std.N
open KicsLean

set_option guard_msgs.diff false

namespace Cleap.Bridge.E5Registration

/-! ## The lifter, the connection, and the per-type generators -/

inductive Col where | r | g

/--
info: rollback: deriving `Cleap.Lifted`: the injected kernel failure after its own work left nothing (no declaration, no recovery axiom, no extension entry); the retry under the same names adds 331 declarations
-/
#guard_msgs in
#e8_rollback deriving Cleap.Lifted in
deriving instance Cleap.Lifted for Col

/--
info: registration: deriving handler `Cleap.Lifted`: recorded 109, types 6, source 0, auxiliaries 216, known 0, remainder 0
  recorded Cleap.Bridge.E5Registration.Col.L.TY_of_typed (Cleap.Meta.generatedProofExt)
  recorded Cleap.Bridge.E5Registration.Col.L.approx_refl (Cleap.Meta.generatedProofExt)
  recorded Cleap.Bridge.E5Registration.Col.L.branch (Cleap.Meta.generatedExt)
  recorded Cleap.Bridge.E5Registration.Col.L.choice? (Cleap.Meta.generatedExt)
  recorded Cleap.Bridge.E5Registration.Col.L.embed (Cleap.Meta.generatedExt)
  recorded Cleap.Bridge.E5Registration.Col.L.embed_sw (Cleap.Meta.generatedProofExt)
  recorded Cleap.Bridge.E5Registration.Col.L.embed_toRef (Cleap.Meta.generatedProofExt)
  recorded Cleap.Bridge.E5Registration.Col.L.g_aw (Cleap.Meta.generatedProofExt)
  recorded Cleap.Bridge.E5Registration.Col.L.g_good (Cleap.Meta.generatedProofExt)
  recorded Cleap.Bridge.E5Registration.Col.L.g_keys (Cleap.Meta.generatedProofExt)
  recorded Cleap.Bridge.E5Registration.Col.L.g_lg (Cleap.Meta.generatedProofExt)
  recorded Cleap.Bridge.E5Registration.Col.L.g_typed (Cleap.Meta.generatedProofExt)
  recorded Cleap.Bridge.E5Registration.Col.L.good_untyped (Cleap.Meta.generatedProofExt)
  recorded Cleap.Bridge.E5Registration.Col.L.hole_aw (Cleap.Meta.generatedProofExt)
  recorded Cleap.Bridge.E5Registration.Col.L.hole_good (Cleap.Meta.generatedProofExt)
  recorded Cleap.Bridge.E5Registration.Col.L.hole_keys (Cleap.Meta.generatedProofExt)
  recorded Cleap.Bridge.E5Registration.Col.L.hole_lg (Cleap.Meta.generatedProofExt)
  recorded Cleap.Bridge.E5Registration.Col.L.instAgrees (Cleap.Meta.generatedProofExt)
  recorded Cleap.Bridge.E5Registration.Col.L.instAltShape (Cleap.Meta.generatedProofExt)
  recorded Cleap.Bridge.E5Registration.Col.L.instApproxOrder (Cleap.Meta.generatedExt)
  recorded Cleap.Bridge.E5Registration.Col.L.instApproxRefl (Cleap.Meta.generatedProofExt)
  recorded Cleap.Bridge.E5Registration.Col.L.instBranchTerm (Cleap.Meta.generatedProofExt)
  recorded Cleap.Bridge.E5Registration.Col.L.instCompletes (Cleap.Meta.generatedProofExt)
  recorded Cleap.Bridge.E5Registration.Col.L.instConserves (Cleap.Meta.generatedProofExt)
  recorded Cleap.Bridge.E5Registration.Col.L.instConservesScoped (Cleap.Meta.generatedProofExt)
  recorded Cleap.Bridge.E5Registration.Col.L.instDemandBound (Cleap.Meta.generatedProofExt)
  recorded Cleap.Bridge.E5Registration.Col.L.instEmbed (Cleap.Meta.generatedExt)
  recorded Cleap.Bridge.E5Registration.Col.L.instEmbedPosts (Cleap.Meta.generatedProofExt)
  recorded Cleap.Bridge.E5Registration.Col.L.instEmbedSW (Cleap.Meta.generatedProofExt)
  recorded Cleap.Bridge.E5Registration.Col.L.instHoleSW (Cleap.Meta.generatedProofExt)
  recorded Cleap.Bridge.E5Registration.Col.L.instJointSem (Cleap.Meta.generatedExt)
  recorded Cleap.Bridge.E5Registration.Col.L.instKeyShape (Cleap.Meta.generatedProofExt)
  recorded Cleap.Bridge.E5Registration.Col.L.instKnown (Cleap.Meta.generatedExt)
  recorded Cleap.Bridge.E5Registration.Col.L.instKnownMono (Cleap.Meta.generatedProofExt)
  recorded Cleap.Bridge.E5Registration.Col.L.instKnownPosts (Cleap.Meta.generatedProofExt)
  recorded Cleap.Bridge.E5Registration.Col.L.instKnownSW (Cleap.Meta.generatedProofExt)
  recorded Cleap.Bridge.E5Registration.Col.L.instLawfulAlts (Cleap.Meta.generatedProofExt)
  recorded Cleap.Bridge.E5Registration.Col.L.instLawfulBProbe (Cleap.Meta.generatedProofExt)
  recorded Cleap.Bridge.E5Registration.Col.L.instLawfulJoint (Cleap.Meta.generatedProofExt)
  recorded Cleap.Bridge.E5Registration.Col.L.instLawfulProbe (Cleap.Meta.generatedProofExt)
  recorded Cleap.Bridge.E5Registration.Col.L.instLegalHole (Cleap.Meta.generatedProofExt)
  recorded Cleap.Bridge.E5Registration.Col.L.instLegalProbe (Cleap.Meta.generatedProofExt)
  recorded Cleap.Bridge.E5Registration.Col.L.instLegalShape (Cleap.Meta.generatedProofExt)
  recorded Cleap.Bridge.E5Registration.Col.L.instLifted (Cleap.Meta.generatedExt)
  recorded Cleap.Bridge.E5Registration.Col.L.instMonoSem (Cleap.Meta.generatedProofExt)
  recorded Cleap.Bridge.E5Registration.Col.L.instMonoTarget (Cleap.Meta.generatedProofExt)
  recorded Cleap.Bridge.E5Registration.Col.L.instNonDet (Cleap.Meta.generatedExt)
  recorded Cleap.Bridge.E5Registration.Col.L.instNormalize (Cleap.Meta.generatedExt)
  recorded Cleap.Bridge.E5Registration.Col.L.instScopeShape (Cleap.Meta.generatedProofExt)
  recorded Cleap.Bridge.E5Registration.Col.L.instSemantics (Cleap.Meta.generatedExt)
  recorded Cleap.Bridge.E5Registration.Col.L.instSimulates (Cleap.Meta.generatedProofExt)
  recorded Cleap.Bridge.E5Registration.Col.L.instTermTyping (Cleap.Meta.generatedProofExt)
  recorded Cleap.Bridge.E5Registration.Col.L.instTypedShape (Cleap.Meta.generatedProofExt)
  recorded Cleap.Bridge.E5Registration.Col.L.instUnify (Cleap.Meta.generatedExt)
  recorded Cleap.Bridge.E5Registration.Col.L.narrow (Cleap.Meta.generatedExt)
  recorded Cleap.Bridge.E5Registration.Col.L.narrow_aw (Cleap.Meta.generatedProofExt)
  recorded Cleap.Bridge.E5Registration.Col.L.narrow_eq (Cleap.Meta.generatedProofExt)
  recorded Cleap.Bridge.E5Registration.Col.L.narrow_good (Cleap.Meta.generatedProofExt)
  recorded Cleap.Bridge.E5Registration.Col.L.narrow_keys (Cleap.Meta.generatedProofExt)
  recorded Cleap.Bridge.E5Registration.Col.L.narrow_lg (Cleap.Meta.generatedProofExt)
  recorded Cleap.Bridge.E5Registration.Col.L.narrow_mono (Cleap.Meta.generatedProofExt)
  recorded Cleap.Bridge.E5Registration.Col.L.narrow_typed (Cleap.Meta.generatedProofExt)
  recorded Cleap.Bridge.E5Registration.Col.L.ofRef (Cleap.Meta.generatedExt)
  recorded Cleap.Bridge.E5Registration.Col.L.ofRef_TY (Cleap.Meta.generatedProofExt)
  recorded Cleap.Bridge.E5Registration.Col.L.ofRef_aw (Cleap.Meta.generatedProofExt)
  recorded Cleap.Bridge.E5Registration.Col.L.ofRef_good (Cleap.Meta.generatedProofExt)
  recorded Cleap.Bridge.E5Registration.Col.L.ofRef_keys (Cleap.Meta.generatedProofExt)
  recorded Cleap.Bridge.E5Registration.Col.L.ofRef_legal (Cleap.Meta.generatedProofExt)
  recorded Cleap.Bridge.E5Registration.Col.L.ofRef_lg (Cleap.Meta.generatedProofExt)
  recorded Cleap.Bridge.E5Registration.Col.L.ofRef_mono (Cleap.Meta.generatedProofExt)
  recorded Cleap.Bridge.E5Registration.Col.L.ofRef_sw (Cleap.Meta.generatedProofExt)
  recorded Cleap.Bridge.E5Registration.Col.L.ofRef_toRef (Cleap.Meta.generatedProofExt)
  recorded Cleap.Bridge.E5Registration.Col.L.ofRef_typed (Cleap.Meta.generatedProofExt)
  recorded Cleap.Bridge.E5Registration.Col.L.ofVal (Cleap.Meta.generatedExt)
  recorded Cleap.Bridge.E5Registration.Col.L.ofVal_toVal (Cleap.Meta.generatedProofExt)
  recorded Cleap.Bridge.E5Registration.Col.L.r_aw (Cleap.Meta.generatedProofExt)
  recorded Cleap.Bridge.E5Registration.Col.L.r_good (Cleap.Meta.generatedProofExt)
  recorded Cleap.Bridge.E5Registration.Col.L.r_keys (Cleap.Meta.generatedProofExt)
  recorded Cleap.Bridge.E5Registration.Col.L.r_lg (Cleap.Meta.generatedProofExt)
  recorded Cleap.Bridge.E5Registration.Col.L.r_typed (Cleap.Meta.generatedProofExt)
  recorded Cleap.Bridge.E5Registration.Col.L.refHom (Cleap.Meta.generatedProofExt)
  recorded Cleap.Bridge.E5Registration.Col.L.refHomC (Cleap.Meta.generatedProofExt)
  recorded Cleap.Bridge.E5Registration.Col.L.refIso (Cleap.Meta.generatedProofExt)
  recorded Cleap.Bridge.E5Registration.Col.L.refMaps (Cleap.Meta.generatedExt)
  recorded Cleap.Bridge.E5Registration.Col.L.toRef (Cleap.Meta.generatedExt)
  recorded Cleap.Bridge.E5Registration.Col.L.toRef_aw (Cleap.Meta.generatedProofExt)
  recorded Cleap.Bridge.E5Registration.Col.L.toRef_good (Cleap.Meta.generatedProofExt)
  recorded Cleap.Bridge.E5Registration.Col.L.toRef_keys (Cleap.Meta.generatedProofExt)
  recorded Cleap.Bridge.E5Registration.Col.L.toRef_legal (Cleap.Meta.generatedProofExt)
  recorded Cleap.Bridge.E5Registration.Col.L.toRef_lg (Cleap.Meta.generatedProofExt)
  recorded Cleap.Bridge.E5Registration.Col.L.toRef_mono (Cleap.Meta.generatedProofExt)
  recorded Cleap.Bridge.E5Registration.Col.L.toRef_narrow (Cleap.Meta.generatedProofExt)
  recorded Cleap.Bridge.E5Registration.Col.L.toRef_ofRef (Cleap.Meta.generatedProofExt)
  recorded Cleap.Bridge.E5Registration.Col.L.toRef_sw (Cleap.Meta.generatedProofExt)
  recorded Cleap.Bridge.E5Registration.Col.L.toRef_typed (Cleap.Meta.generatedProofExt)
  recorded Cleap.Bridge.E5Registration.Col.L.toVal (Cleap.Meta.generatedExt)
  recorded Cleap.Bridge.E5Registration.Col.L.toVal_ofVal (Cleap.Meta.generatedProofExt)
  recorded Cleap.Bridge.E5Registration.Col.L.unify_aw (Cleap.Meta.generatedProofExt)
  recorded Cleap.Bridge.E5Registration.Col.L.unify_good (Cleap.Meta.generatedProofExt)
  recorded Cleap.Bridge.E5Registration.Col.L.unify_keys (Cleap.Meta.generatedProofExt)
  recorded Cleap.Bridge.E5Registration.Col.L.unify_lg (Cleap.Meta.generatedProofExt)
  recorded Cleap.Bridge.E5Registration.Col.L.unify_mono (Cleap.Meta.generatedProofExt)
  recorded Cleap.Bridge.E5Registration.Col.L.unify_typed (Cleap.Meta.generatedProofExt)
  recorded Cleap.Bridge.E5Registration.Col.L.valIso (Cleap.Meta.generatedProofExt)
  recorded Cleap.Bridge.E5Registration.Col.L.AW.mono (Cleap.Meta.generatedProofExt)
  recorded Cleap.Bridge.E5Registration.Col.L.Legal.weaken (Cleap.Meta.generatedProofExt)
  recorded Cleap.Bridge.E5Registration.Col.L.SW.weaken (Cleap.Meta.generatedProofExt)
  recorded Cleap.Bridge.E5Registration.Col.L.TY.toRef (Cleap.Meta.generatedProofExt)
  recorded Cleap.Bridge.E5Registration.Col.L.TY.typed (Cleap.Meta.generatedProofExt)
  type Cleap.Bridge.E5Registration.Col.L
  type Cleap.Bridge.E5Registration.Col.L.AW
  type Cleap.Bridge.E5Registration.Col.L.Approx
  type Cleap.Bridge.E5Registration.Col.L.Legal
  type Cleap.Bridge.E5Registration.Col.L.SW
  type Cleap.Bridge.E5Registration.Col.L.TY
  auxiliary Cleap.Bridge.E5Registration.Col.L._sizeOf_1 (constructor fact of Cleap.Bridge.E5Registration.Col.L)
  auxiliary Cleap.Bridge.E5Registration.Col.L._sizeOf_inst (constructor fact of Cleap.Bridge.E5Registration.Col.L)
  auxiliary Cleap.Bridge.E5Registration.Col.L.below (recursor of Cleap.Bridge.E5Registration.Col.L)
  auxiliary Cleap.Bridge.E5Registration.Col.L.brecOn (recursor of Cleap.Bridge.E5Registration.Col.L)
  auxiliary Cleap.Bridge.E5Registration.Col.L.casesOn (recursor of Cleap.Bridge.E5Registration.Col.L)
  auxiliary Cleap.Bridge.E5Registration.Col.L.choice (constructor of Cleap.Bridge.E5Registration.Col.L)
  auxiliary Cleap.Bridge.E5Registration.Col.L.ctorElim (recursor of Cleap.Bridge.E5Registration.Col.L)
  auxiliary Cleap.Bridge.E5Registration.Col.L.ctorElimType (constructor fact of Cleap.Bridge.E5Registration.Col.L)
  auxiliary Cleap.Bridge.E5Registration.Col.L.ctorIdx (constructor fact of Cleap.Bridge.E5Registration.Col.L)
  auxiliary Cleap.Bridge.E5Registration.Col.L.cut (constructor of Cleap.Bridge.E5Registration.Col.L)
  auxiliary Cleap.Bridge.E5Registration.Col.L.fail (constructor of Cleap.Bridge.E5Registration.Col.L)
  auxiliary Cleap.Bridge.E5Registration.Col.L.g (constructor of Cleap.Bridge.E5Registration.Col.L)
  auxiliary Cleap.Bridge.E5Registration.Col.L.guard (constructor of Cleap.Bridge.E5Registration.Col.L)
  auxiliary Cleap.Bridge.E5Registration.Col.L.hole (constructor of Cleap.Bridge.E5Registration.Col.L)
  auxiliary Cleap.Bridge.E5Registration.Col.L.noConfusion (noConfusion of Cleap.Bridge.E5Registration.Col.L)
  auxiliary Cleap.Bridge.E5Registration.Col.L.noConfusionType (constructor fact of Cleap.Bridge.E5Registration.Col.L)
  auxiliary Cleap.Bridge.E5Registration.Col.L.r (constructor of Cleap.Bridge.E5Registration.Col.L)
  auxiliary Cleap.Bridge.E5Registration.Col.L.rec (recursor of Cleap.Bridge.E5Registration.Col.L)
  auxiliary Cleap.Bridge.E5Registration.Col.L.recOn (recursor of Cleap.Bridge.E5Registration.Col.L)
  auxiliary Cleap.Bridge.E5Registration.Col.L.AW.below (constructor fact of Cleap.Bridge.E5Registration.Col.L.AW)
  auxiliary Cleap.Bridge.E5Registration.Col.L.AW.brecOn (constructor fact of Cleap.Bridge.E5Registration.Col.L.AW)
  auxiliary Cleap.Bridge.E5Registration.Col.L.AW.casesOn (recursor of Cleap.Bridge.E5Registration.Col.L.AW)
  auxiliary Cleap.Bridge.E5Registration.Col.L.AW.choice (constructor of Cleap.Bridge.E5Registration.Col.L.AW)
  auxiliary Cleap.Bridge.E5Registration.Col.L.AW.cut (constructor of Cleap.Bridge.E5Registration.Col.L.AW)
  auxiliary Cleap.Bridge.E5Registration.Col.L.AW.fail (constructor of Cleap.Bridge.E5Registration.Col.L.AW)
  auxiliary Cleap.Bridge.E5Registration.Col.L.AW.g (constructor of Cleap.Bridge.E5Registration.Col.L.AW)
  auxiliary Cleap.Bridge.E5Registration.Col.L.AW.guard (constructor of Cleap.Bridge.E5Registration.Col.L.AW)
  auxiliary Cleap.Bridge.E5Registration.Col.L.AW.hole (constructor of Cleap.Bridge.E5Registration.Col.L.AW)
  auxiliary Cleap.Bridge.E5Registration.Col.L.AW.r (constructor of Cleap.Bridge.E5Registration.Col.L.AW)
  auxiliary Cleap.Bridge.E5Registration.Col.L.AW.rec (recursor of Cleap.Bridge.E5Registration.Col.L.AW)
  auxiliary Cleap.Bridge.E5Registration.Col.L.AW.recOn (recursor of Cleap.Bridge.E5Registration.Col.L.AW)
  auxiliary Cleap.Bridge.E5Registration.Col.L.Approx.below (constructor fact of Cleap.Bridge.E5Registration.Col.L.Approx)
  auxiliary Cleap.Bridge.E5Registration.Col.L.Approx.brecOn (constructor fact of Cleap.Bridge.E5Registration.Col.L.Approx)
  auxiliary Cleap.Bridge.E5Registration.Col.L.Approx.casesOn (recursor of Cleap.Bridge.E5Registration.Col.L.Approx)
  auxiliary Cleap.Bridge.E5Registration.Col.L.Approx.choice (constructor of Cleap.Bridge.E5Registration.Col.L.Approx)
  auxiliary Cleap.Bridge.E5Registration.Col.L.Approx.cut (constructor of Cleap.Bridge.E5Registration.Col.L.Approx)
  auxiliary Cleap.Bridge.E5Registration.Col.L.Approx.fail (constructor of Cleap.Bridge.E5Registration.Col.L.Approx)
  auxiliary Cleap.Bridge.E5Registration.Col.L.Approx.g (constructor of Cleap.Bridge.E5Registration.Col.L.Approx)
  auxiliary Cleap.Bridge.E5Registration.Col.L.Approx.guard (constructor of Cleap.Bridge.E5Registration.Col.L.Approx)
  auxiliary Cleap.Bridge.E5Registration.Col.L.Approx.hole (constructor of Cleap.Bridge.E5Registration.Col.L.Approx)
  auxiliary Cleap.Bridge.E5Registration.Col.L.Approx.r (constructor of Cleap.Bridge.E5Registration.Col.L.Approx)
  auxiliary Cleap.Bridge.E5Registration.Col.L.Approx.rec (recursor of Cleap.Bridge.E5Registration.Col.L.Approx)
  auxiliary Cleap.Bridge.E5Registration.Col.L.Approx.recOn (recursor of Cleap.Bridge.E5Registration.Col.L.Approx)
  auxiliary Cleap.Bridge.E5Registration.Col.L.Legal.below (constructor fact of Cleap.Bridge.E5Registration.Col.L.Legal)
  auxiliary Cleap.Bridge.E5Registration.Col.L.Legal.bind (constructor of Cleap.Bridge.E5Registration.Col.L.Legal)
  auxiliary Cleap.Bridge.E5Registration.Col.L.Legal.brecOn (constructor fact of Cleap.Bridge.E5Registration.Col.L.Legal)
  auxiliary Cleap.Bridge.E5Registration.Col.L.Legal.casesOn (recursor of Cleap.Bridge.E5Registration.Col.L.Legal)
  auxiliary Cleap.Bridge.E5Registration.Col.L.Legal.choice (constructor of Cleap.Bridge.E5Registration.Col.L.Legal)
  auxiliary Cleap.Bridge.E5Registration.Col.L.Legal.cut (constructor of Cleap.Bridge.E5Registration.Col.L.Legal)
  auxiliary Cleap.Bridge.E5Registration.Col.L.Legal.fail (constructor of Cleap.Bridge.E5Registration.Col.L.Legal)
  auxiliary Cleap.Bridge.E5Registration.Col.L.Legal.g (constructor of Cleap.Bridge.E5Registration.Col.L.Legal)
  auxiliary Cleap.Bridge.E5Registration.Col.L.Legal.guard (constructor of Cleap.Bridge.E5Registration.Col.L.Legal)
  auxiliary Cleap.Bridge.E5Registration.Col.L.Legal.hole (constructor of Cleap.Bridge.E5Registration.Col.L.Legal)
  auxiliary Cleap.Bridge.E5Registration.Col.L.Legal.r (constructor of Cleap.Bridge.E5Registration.Col.L.Legal)
  auxiliary Cleap.Bridge.E5Registration.Col.L.Legal.rec (recursor of Cleap.Bridge.E5Registration.Col.L.Legal)
  auxiliary Cleap.Bridge.E5Registration.Col.L.Legal.recOn (recursor of Cleap.Bridge.E5Registration.Col.L.Legal)
  auxiliary Cleap.Bridge.E5Registration.Col.L.SW.below (constructor fact of Cleap.Bridge.E5Registration.Col.L.SW)
  auxiliary Cleap.Bridge.E5Registration.Col.L.SW.brecOn (constructor fact of Cleap.Bridge.E5Registration.Col.L.SW)
  auxiliary Cleap.Bridge.E5Registration.Col.L.SW.casesOn (recursor of Cleap.Bridge.E5Registration.Col.L.SW)
  auxiliary Cleap.Bridge.E5Registration.Col.L.SW.choice (constructor of Cleap.Bridge.E5Registration.Col.L.SW)
  auxiliary Cleap.Bridge.E5Registration.Col.L.SW.cut (constructor of Cleap.Bridge.E5Registration.Col.L.SW)
  auxiliary Cleap.Bridge.E5Registration.Col.L.SW.fail (constructor of Cleap.Bridge.E5Registration.Col.L.SW)
  auxiliary Cleap.Bridge.E5Registration.Col.L.SW.g (constructor of Cleap.Bridge.E5Registration.Col.L.SW)
  auxiliary Cleap.Bridge.E5Registration.Col.L.SW.guard (constructor of Cleap.Bridge.E5Registration.Col.L.SW)
  auxiliary Cleap.Bridge.E5Registration.Col.L.SW.hole (constructor of Cleap.Bridge.E5Registration.Col.L.SW)
  auxiliary Cleap.Bridge.E5Registration.Col.L.SW.r (constructor of Cleap.Bridge.E5Registration.Col.L.SW)
  auxiliary Cleap.Bridge.E5Registration.Col.L.SW.rec (recursor of Cleap.Bridge.E5Registration.Col.L.SW)
  auxiliary Cleap.Bridge.E5Registration.Col.L.SW.recOn (recursor of Cleap.Bridge.E5Registration.Col.L.SW)
  auxiliary Cleap.Bridge.E5Registration.Col.L.TY.below (constructor fact of Cleap.Bridge.E5Registration.Col.L.TY)
  auxiliary Cleap.Bridge.E5Registration.Col.L.TY.brecOn (constructor fact of Cleap.Bridge.E5Registration.Col.L.TY)
  auxiliary Cleap.Bridge.E5Registration.Col.L.TY.casesOn (recursor of Cleap.Bridge.E5Registration.Col.L.TY)
  auxiliary Cleap.Bridge.E5Registration.Col.L.TY.choice (constructor of Cleap.Bridge.E5Registration.Col.L.TY)
  auxiliary Cleap.Bridge.E5Registration.Col.L.TY.cut (constructor of Cleap.Bridge.E5Registration.Col.L.TY)
  auxiliary Cleap.Bridge.E5Registration.Col.L.TY.fail (constructor of Cleap.Bridge.E5Registration.Col.L.TY)
  auxiliary Cleap.Bridge.E5Registration.Col.L.TY.g (constructor of Cleap.Bridge.E5Registration.Col.L.TY)
  auxiliary Cleap.Bridge.E5Registration.Col.L.TY.guard (constructor of Cleap.Bridge.E5Registration.Col.L.TY)
  auxiliary Cleap.Bridge.E5Registration.Col.L.TY.hole (constructor of Cleap.Bridge.E5Registration.Col.L.TY)
  auxiliary Cleap.Bridge.E5Registration.Col.L.TY.r (constructor of Cleap.Bridge.E5Registration.Col.L.TY)
  auxiliary Cleap.Bridge.E5Registration.Col.L.TY.rec (recursor of Cleap.Bridge.E5Registration.Col.L.TY)
  auxiliary Cleap.Bridge.E5Registration.Col.L.TY.recOn (recursor of Cleap.Bridge.E5Registration.Col.L.TY)
  auxiliary Cleap.Bridge.E5Registration.Col.L.brecOn.eq (recursor part of Cleap.Bridge.E5Registration.Col.L.brecOn)
  auxiliary Cleap.Bridge.E5Registration.Col.L.brecOn.go (recursor part of Cleap.Bridge.E5Registration.Col.L.brecOn)
  auxiliary Cleap.Bridge.E5Registration.Col.L.choice.elim (recursor of Cleap.Bridge.E5Registration.Col.L.choice)
  auxiliary Cleap.Bridge.E5Registration.Col.L.choice.inj (constructor fact of Cleap.Bridge.E5Registration.Col.L.choice)
  auxiliary Cleap.Bridge.E5Registration.Col.L.choice.injEq (constructor fact of Cleap.Bridge.E5Registration.Col.L.choice)
  auxiliary Cleap.Bridge.E5Registration.Col.L.choice.noConfusion (noConfusion of Cleap.Bridge.E5Registration.Col.L.choice)
  auxiliary Cleap.Bridge.E5Registration.Col.L.choice.sizeOf_spec (constructor fact of Cleap.Bridge.E5Registration.Col.L.choice)
  auxiliary Cleap.Bridge.E5Registration.Col.L.choice?.match_1 (matcher of Cleap.Bridge.E5Registration.Col.L.choice?)
  auxiliary Cleap.Bridge.E5Registration.Col.L.cut.elim (recursor of Cleap.Bridge.E5Registration.Col.L.cut)
  auxiliary Cleap.Bridge.E5Registration.Col.L.cut.sizeOf_spec (constructor fact of Cleap.Bridge.E5Registration.Col.L.cut)
  auxiliary Cleap.Bridge.E5Registration.Col.L.embed.eq_1 (equation of Cleap.Bridge.E5Registration.Col.L.embed)
  auxiliary Cleap.Bridge.E5Registration.Col.L.embed.eq_2 (equation of Cleap.Bridge.E5Registration.Col.L.embed)
  auxiliary Cleap.Bridge.E5Registration.Col.L.embed.match_1 (matcher of Cleap.Bridge.E5Registration.Col.L.embed)
  auxiliary Cleap.Bridge.E5Registration.Col.L.fail.elim (recursor of Cleap.Bridge.E5Registration.Col.L.fail)
  auxiliary Cleap.Bridge.E5Registration.Col.L.fail.sizeOf_spec (constructor fact of Cleap.Bridge.E5Registration.Col.L.fail)
  auxiliary Cleap.Bridge.E5Registration.Col.L.g.elim (recursor of Cleap.Bridge.E5Registration.Col.L.g)
  auxiliary Cleap.Bridge.E5Registration.Col.L.g.sizeOf_spec (constructor fact of Cleap.Bridge.E5Registration.Col.L.g)
  auxiliary Cleap.Bridge.E5Registration.Col.L.guard.elim (recursor of Cleap.Bridge.E5Registration.Col.L.guard)
  auxiliary Cleap.Bridge.E5Registration.Col.L.guard.inj (constructor fact of Cleap.Bridge.E5Registration.Col.L.guard)
  auxiliary Cleap.Bridge.E5Registration.Col.L.guard.injEq (constructor fact of Cleap.Bridge.E5Registration.Col.L.guard)
  auxiliary Cleap.Bridge.E5Registration.Col.L.guard.noConfusion (noConfusion of Cleap.Bridge.E5Registration.Col.L.guard)
  auxiliary Cleap.Bridge.E5Registration.Col.L.guard.sizeOf_spec (constructor fact of Cleap.Bridge.E5Registration.Col.L.guard)
  auxiliary Cleap.Bridge.E5Registration.Col.L.hole.elim (recursor of Cleap.Bridge.E5Registration.Col.L.hole)
  auxiliary Cleap.Bridge.E5Registration.Col.L.hole.inj (constructor fact of Cleap.Bridge.E5Registration.Col.L.hole)
  auxiliary Cleap.Bridge.E5Registration.Col.L.hole.injEq (constructor fact of Cleap.Bridge.E5Registration.Col.L.hole)
  auxiliary Cleap.Bridge.E5Registration.Col.L.hole.noConfusion (noConfusion of Cleap.Bridge.E5Registration.Col.L.hole)
  auxiliary Cleap.Bridge.E5Registration.Col.L.hole.sizeOf_spec (constructor fact of Cleap.Bridge.E5Registration.Col.L.hole)
  auxiliary Cleap.Bridge.E5Registration.Col.L.instDemandBound._proof_1 (internal of Cleap.Bridge.E5Registration.Col.L.instDemandBound)
  auxiliary Cleap.Bridge.E5Registration.Col.L.instDemandBound._proof_2 (internal of Cleap.Bridge.E5Registration.Col.L.instDemandBound)
  auxiliary Cleap.Bridge.E5Registration.Col.L.instKeyShape._proof_1 (internal of Cleap.Bridge.E5Registration.Col.L.instKeyShape)
  auxiliary Cleap.Bridge.E5Registration.Col.L.instKeyShape._proof_2 (internal of Cleap.Bridge.E5Registration.Col.L.instKeyShape)
  auxiliary Cleap.Bridge.E5Registration.Col.L.instKeyShape._proof_3 (internal of Cleap.Bridge.E5Registration.Col.L.instKeyShape)
  auxiliary Cleap.Bridge.E5Registration.Col.L.instKeyShape._proof_4 (internal of Cleap.Bridge.E5Registration.Col.L.instKeyShape)
  auxiliary Cleap.Bridge.E5Registration.Col.L.instKeyShape._proof_5 (internal of Cleap.Bridge.E5Registration.Col.L.instKeyShape)
  auxiliary Cleap.Bridge.E5Registration.Col.L.narrow.match_1 (matcher of Cleap.Bridge.E5Registration.Col.L.narrow)
  auxiliary Cleap.Bridge.E5Registration.Col.L.ofRef._sunfold (compilation of Cleap.Bridge.E5Registration.Col.L.ofRef)
  auxiliary Cleap.Bridge.E5Registration.Col.L.ofRef._unsafe_rec (compilation of Cleap.Bridge.E5Registration.Col.L.ofRef)
  auxiliary Cleap.Bridge.E5Registration.Col.L.ofRef.eq_1 (equation of Cleap.Bridge.E5Registration.Col.L.ofRef)
  auxiliary Cleap.Bridge.E5Registration.Col.L.ofRef.eq_2 (equation of Cleap.Bridge.E5Registration.Col.L.ofRef)
  auxiliary Cleap.Bridge.E5Registration.Col.L.ofRef.eq_3 (equation of Cleap.Bridge.E5Registration.Col.L.ofRef)
  auxiliary Cleap.Bridge.E5Registration.Col.L.ofRef.eq_4 (equation of Cleap.Bridge.E5Registration.Col.L.ofRef)
  auxiliary Cleap.Bridge.E5Registration.Col.L.ofRef.eq_5 (equation of Cleap.Bridge.E5Registration.Col.L.ofRef)
  auxiliary Cleap.Bridge.E5Registration.Col.L.ofRef.eq_6 (equation of Cleap.Bridge.E5Registration.Col.L.ofRef)
  auxiliary Cleap.Bridge.E5Registration.Col.L.ofRef.eq_7 (equation of Cleap.Bridge.E5Registration.Col.L.ofRef)
  auxiliary Cleap.Bridge.E5Registration.Col.L.ofRef.eq_def (equation of Cleap.Bridge.E5Registration.Col.L.ofRef)
  auxiliary Cleap.Bridge.E5Registration.Col.L.ofRef.match_1 (matcher of Cleap.Bridge.E5Registration.Col.L.ofRef)
  auxiliary Cleap.Bridge.E5Registration.Col.L.ofVal.eq_1 (equation of Cleap.Bridge.E5Registration.Col.L.ofVal)
  auxiliary Cleap.Bridge.E5Registration.Col.L.ofVal.eq_2 (equation of Cleap.Bridge.E5Registration.Col.L.ofVal)
  auxiliary Cleap.Bridge.E5Registration.Col.L.ofVal.match_1 (matcher of Cleap.Bridge.E5Registration.Col.L.ofVal)
  auxiliary Cleap.Bridge.E5Registration.Col.L.r.elim (recursor of Cleap.Bridge.E5Registration.Col.L.r)
  auxiliary Cleap.Bridge.E5Registration.Col.L.r.sizeOf_spec (constructor fact of Cleap.Bridge.E5Registration.Col.L.r)
  auxiliary Cleap.Bridge.E5Registration.Col.L.toRef._sunfold (compilation of Cleap.Bridge.E5Registration.Col.L.toRef)
  auxiliary Cleap.Bridge.E5Registration.Col.L.toRef._unsafe_rec (compilation of Cleap.Bridge.E5Registration.Col.L.toRef)
  auxiliary Cleap.Bridge.E5Registration.Col.L.toRef.eq_1 (equation of Cleap.Bridge.E5Registration.Col.L.toRef)
  auxiliary Cleap.Bridge.E5Registration.Col.L.toRef.eq_2 (equation of Cleap.Bridge.E5Registration.Col.L.toRef)
  auxiliary Cleap.Bridge.E5Registration.Col.L.toRef.eq_3 (equation of Cleap.Bridge.E5Registration.Col.L.toRef)
  auxiliary Cleap.Bridge.E5Registration.Col.L.toRef.eq_4 (equation of Cleap.Bridge.E5Registration.Col.L.toRef)
  auxiliary Cleap.Bridge.E5Registration.Col.L.toRef.eq_5 (equation of Cleap.Bridge.E5Registration.Col.L.toRef)
  auxiliary Cleap.Bridge.E5Registration.Col.L.toRef.eq_6 (equation of Cleap.Bridge.E5Registration.Col.L.toRef)
  auxiliary Cleap.Bridge.E5Registration.Col.L.toRef.eq_7 (equation of Cleap.Bridge.E5Registration.Col.L.toRef)
  auxiliary Cleap.Bridge.E5Registration.Col.L.toRef.eq_def (equation of Cleap.Bridge.E5Registration.Col.L.toRef)
  auxiliary Cleap.Bridge.E5Registration.Col.L.toRef.match_1 (matcher of Cleap.Bridge.E5Registration.Col.L.toRef)
  auxiliary Cleap.Bridge.E5Registration.Col.L.toVal.eq_1 (equation of Cleap.Bridge.E5Registration.Col.L.toVal)
  auxiliary Cleap.Bridge.E5Registration.Col.L.toVal.eq_2 (equation of Cleap.Bridge.E5Registration.Col.L.toVal)
  auxiliary Cleap.Bridge.E5Registration.Col.L.AW.below.casesOn (recursor of Cleap.Bridge.E5Registration.Col.L.AW.below)
  auxiliary Cleap.Bridge.E5Registration.Col.L.AW.below.choice (constructor of Cleap.Bridge.E5Registration.Col.L.AW.below)
  auxiliary Cleap.Bridge.E5Registration.Col.L.AW.below.cut (constructor of Cleap.Bridge.E5Registration.Col.L.AW.below)
  auxiliary Cleap.Bridge.E5Registration.Col.L.AW.below.fail (constructor of Cleap.Bridge.E5Registration.Col.L.AW.below)
  auxiliary Cleap.Bridge.E5Registration.Col.L.AW.below.g (constructor of Cleap.Bridge.E5Registration.Col.L.AW.below)
  auxiliary Cleap.Bridge.E5Registration.Col.L.AW.below.guard (constructor of Cleap.Bridge.E5Registration.Col.L.AW.below)
  auxiliary Cleap.Bridge.E5Registration.Col.L.AW.below.hole (constructor of Cleap.Bridge.E5Registration.Col.L.AW.below)
  auxiliary Cleap.Bridge.E5Registration.Col.L.AW.below.r (constructor of Cleap.Bridge.E5Registration.Col.L.AW.below)
  auxiliary Cleap.Bridge.E5Registration.Col.L.AW.below.rec (recursor of Cleap.Bridge.E5Registration.Col.L.AW.below)
  auxiliary Cleap.Bridge.E5Registration.Col.L.Approx.below.casesOn (recursor of Cleap.Bridge.E5Registration.Col.L.Approx.below)
  auxiliary Cleap.Bridge.E5Registration.Col.L.Approx.below.choice (constructor of Cleap.Bridge.E5Registration.Col.L.Approx.below)
  auxiliary Cleap.Bridge.E5Registration.Col.L.Approx.below.cut (constructor of Cleap.Bridge.E5Registration.Col.L.Approx.below)
  auxiliary Cleap.Bridge.E5Registration.Col.L.Approx.below.fail (constructor of Cleap.Bridge.E5Registration.Col.L.Approx.below)
  auxiliary Cleap.Bridge.E5Registration.Col.L.Approx.below.g (constructor of Cleap.Bridge.E5Registration.Col.L.Approx.below)
  auxiliary Cleap.Bridge.E5Registration.Col.L.Approx.below.guard (constructor of Cleap.Bridge.E5Registration.Col.L.Approx.below)
  auxiliary Cleap.Bridge.E5Registration.Col.L.Approx.below.hole (constructor of Cleap.Bridge.E5Registration.Col.L.Approx.below)
  auxiliary Cleap.Bridge.E5Registration.Col.L.Approx.below.r (constructor of Cleap.Bridge.E5Registration.Col.L.Approx.below)
  auxiliary Cleap.Bridge.E5Registration.Col.L.Approx.below.rec (recursor of Cleap.Bridge.E5Registration.Col.L.Approx.below)
  auxiliary Cleap.Bridge.E5Registration.Col.L.Legal.below.bind (constructor of Cleap.Bridge.E5Registration.Col.L.Legal.below)
  auxiliary Cleap.Bridge.E5Registration.Col.L.Legal.below.casesOn (recursor of Cleap.Bridge.E5Registration.Col.L.Legal.below)
  auxiliary Cleap.Bridge.E5Registration.Col.L.Legal.below.choice (constructor of Cleap.Bridge.E5Registration.Col.L.Legal.below)
  auxiliary Cleap.Bridge.E5Registration.Col.L.Legal.below.cut (constructor of Cleap.Bridge.E5Registration.Col.L.Legal.below)
  auxiliary Cleap.Bridge.E5Registration.Col.L.Legal.below.fail (constructor of Cleap.Bridge.E5Registration.Col.L.Legal.below)
  auxiliary Cleap.Bridge.E5Registration.Col.L.Legal.below.g (constructor of Cleap.Bridge.E5Registration.Col.L.Legal.below)
  auxiliary Cleap.Bridge.E5Registration.Col.L.Legal.below.guard (constructor of Cleap.Bridge.E5Registration.Col.L.Legal.below)
  auxiliary Cleap.Bridge.E5Registration.Col.L.Legal.below.hole (constructor of Cleap.Bridge.E5Registration.Col.L.Legal.below)
  auxiliary Cleap.Bridge.E5Registration.Col.L.Legal.below.r (constructor of Cleap.Bridge.E5Registration.Col.L.Legal.below)
  auxiliary Cleap.Bridge.E5Registration.Col.L.Legal.below.rec (recursor of Cleap.Bridge.E5Registration.Col.L.Legal.below)
  auxiliary Cleap.Bridge.E5Registration.Col.L.SW.below.casesOn (recursor of Cleap.Bridge.E5Registration.Col.L.SW.below)
  auxiliary Cleap.Bridge.E5Registration.Col.L.SW.below.choice (constructor of Cleap.Bridge.E5Registration.Col.L.SW.below)
  auxiliary Cleap.Bridge.E5Registration.Col.L.SW.below.cut (constructor of Cleap.Bridge.E5Registration.Col.L.SW.below)
  auxiliary Cleap.Bridge.E5Registration.Col.L.SW.below.fail (constructor of Cleap.Bridge.E5Registration.Col.L.SW.below)
  auxiliary Cleap.Bridge.E5Registration.Col.L.SW.below.g (constructor of Cleap.Bridge.E5Registration.Col.L.SW.below)
  auxiliary Cleap.Bridge.E5Registration.Col.L.SW.below.guard (constructor of Cleap.Bridge.E5Registration.Col.L.SW.below)
  auxiliary Cleap.Bridge.E5Registration.Col.L.SW.below.hole (constructor of Cleap.Bridge.E5Registration.Col.L.SW.below)
  auxiliary Cleap.Bridge.E5Registration.Col.L.SW.below.r (constructor of Cleap.Bridge.E5Registration.Col.L.SW.below)
  auxiliary Cleap.Bridge.E5Registration.Col.L.SW.below.rec (recursor of Cleap.Bridge.E5Registration.Col.L.SW.below)
  auxiliary Cleap.Bridge.E5Registration.Col.L.TY.below.casesOn (recursor of Cleap.Bridge.E5Registration.Col.L.TY.below)
  auxiliary Cleap.Bridge.E5Registration.Col.L.TY.below.choice (constructor of Cleap.Bridge.E5Registration.Col.L.TY.below)
  auxiliary Cleap.Bridge.E5Registration.Col.L.TY.below.cut (constructor of Cleap.Bridge.E5Registration.Col.L.TY.below)
  auxiliary Cleap.Bridge.E5Registration.Col.L.TY.below.fail (constructor of Cleap.Bridge.E5Registration.Col.L.TY.below)
  auxiliary Cleap.Bridge.E5Registration.Col.L.TY.below.g (constructor of Cleap.Bridge.E5Registration.Col.L.TY.below)
  auxiliary Cleap.Bridge.E5Registration.Col.L.TY.below.guard (constructor of Cleap.Bridge.E5Registration.Col.L.TY.below)
  auxiliary Cleap.Bridge.E5Registration.Col.L.TY.below.hole (constructor of Cleap.Bridge.E5Registration.Col.L.TY.below)
  auxiliary Cleap.Bridge.E5Registration.Col.L.TY.below.r (constructor of Cleap.Bridge.E5Registration.Col.L.TY.below)
  auxiliary Cleap.Bridge.E5Registration.Col.L.TY.below.rec (recursor of Cleap.Bridge.E5Registration.Col.L.TY.below)
  auxiliary _private.Cleap.Bridge.E5Registration.0.Cleap.Bridge.E5Registration.Col.L.embed.match_1.eq_1 (matcher of Cleap.Bridge.E5Registration.Col.L.embed.match_1)
  auxiliary _private.Cleap.Bridge.E5Registration.0.Cleap.Bridge.E5Registration.Col.L.embed.match_1.eq_2 (matcher of Cleap.Bridge.E5Registration.Col.L.embed.match_1)
  auxiliary _private.Cleap.Bridge.E5Registration.0.Cleap.Bridge.E5Registration.Col.L.embed.match_1.splitter (matcher of Cleap.Bridge.E5Registration.Col.L.embed.match_1)
  auxiliary _private.Cleap.Bridge.E5Registration.0.Cleap.Bridge.E5Registration.Col.L.narrow.match_1.eq_1 (matcher of Cleap.Bridge.E5Registration.Col.L.narrow.match_1)
  auxiliary _private.Cleap.Bridge.E5Registration.0.Cleap.Bridge.E5Registration.Col.L.narrow.match_1.eq_2 (matcher of Cleap.Bridge.E5Registration.Col.L.narrow.match_1)
  auxiliary _private.Cleap.Bridge.E5Registration.0.Cleap.Bridge.E5Registration.Col.L.narrow.match_1.eq_3 (matcher of Cleap.Bridge.E5Registration.Col.L.narrow.match_1)
  auxiliary _private.Cleap.Bridge.E5Registration.0.Cleap.Bridge.E5Registration.Col.L.narrow.match_1.splitter (matcher of Cleap.Bridge.E5Registration.Col.L.narrow.match_1)
  auxiliary _private.Cleap.Bridge.E5Registration.0.Cleap.Bridge.E5Registration.Col.L.ofRef.match_1.eq_1 (matcher of Cleap.Bridge.E5Registration.Col.L.ofRef.match_1)
  auxiliary _private.Cleap.Bridge.E5Registration.0.Cleap.Bridge.E5Registration.Col.L.ofRef.match_1.eq_2 (matcher of Cleap.Bridge.E5Registration.Col.L.ofRef.match_1)
  auxiliary _private.Cleap.Bridge.E5Registration.0.Cleap.Bridge.E5Registration.Col.L.ofRef.match_1.eq_3 (matcher of Cleap.Bridge.E5Registration.Col.L.ofRef.match_1)
  auxiliary _private.Cleap.Bridge.E5Registration.0.Cleap.Bridge.E5Registration.Col.L.ofRef.match_1.eq_4 (matcher of Cleap.Bridge.E5Registration.Col.L.ofRef.match_1)
  auxiliary _private.Cleap.Bridge.E5Registration.0.Cleap.Bridge.E5Registration.Col.L.ofRef.match_1.eq_5 (matcher of Cleap.Bridge.E5Registration.Col.L.ofRef.match_1)
  auxiliary _private.Cleap.Bridge.E5Registration.0.Cleap.Bridge.E5Registration.Col.L.ofRef.match_1.eq_6 (matcher of Cleap.Bridge.E5Registration.Col.L.ofRef.match_1)
  auxiliary _private.Cleap.Bridge.E5Registration.0.Cleap.Bridge.E5Registration.Col.L.ofRef.match_1.eq_7 (matcher of Cleap.Bridge.E5Registration.Col.L.ofRef.match_1)
  auxiliary _private.Cleap.Bridge.E5Registration.0.Cleap.Bridge.E5Registration.Col.L.ofRef.match_1.splitter (matcher of Cleap.Bridge.E5Registration.Col.L.ofRef.match_1)
  auxiliary _private.Cleap.Bridge.E5Registration.0.Cleap.Bridge.E5Registration.Col.L.ofVal.match_1.eq_1 (matcher of Cleap.Bridge.E5Registration.Col.L.ofVal.match_1)
  auxiliary _private.Cleap.Bridge.E5Registration.0.Cleap.Bridge.E5Registration.Col.L.ofVal.match_1.eq_2 (matcher of Cleap.Bridge.E5Registration.Col.L.ofVal.match_1)
  auxiliary _private.Cleap.Bridge.E5Registration.0.Cleap.Bridge.E5Registration.Col.L.ofVal.match_1.splitter (matcher of Cleap.Bridge.E5Registration.Col.L.ofVal.match_1)
  auxiliary _private.Cleap.Bridge.E5Registration.0.Cleap.Bridge.E5Registration.Col.L.toRef.match_1.eq_1 (matcher of Cleap.Bridge.E5Registration.Col.L.toRef.match_1)
  auxiliary _private.Cleap.Bridge.E5Registration.0.Cleap.Bridge.E5Registration.Col.L.toRef.match_1.eq_2 (matcher of Cleap.Bridge.E5Registration.Col.L.toRef.match_1)
  auxiliary _private.Cleap.Bridge.E5Registration.0.Cleap.Bridge.E5Registration.Col.L.toRef.match_1.eq_3 (matcher of Cleap.Bridge.E5Registration.Col.L.toRef.match_1)
  auxiliary _private.Cleap.Bridge.E5Registration.0.Cleap.Bridge.E5Registration.Col.L.toRef.match_1.eq_4 (matcher of Cleap.Bridge.E5Registration.Col.L.toRef.match_1)
  auxiliary _private.Cleap.Bridge.E5Registration.0.Cleap.Bridge.E5Registration.Col.L.toRef.match_1.eq_5 (matcher of Cleap.Bridge.E5Registration.Col.L.toRef.match_1)
  auxiliary _private.Cleap.Bridge.E5Registration.0.Cleap.Bridge.E5Registration.Col.L.toRef.match_1.eq_6 (matcher of Cleap.Bridge.E5Registration.Col.L.toRef.match_1)
  auxiliary _private.Cleap.Bridge.E5Registration.0.Cleap.Bridge.E5Registration.Col.L.toRef.match_1.eq_7 (matcher of Cleap.Bridge.E5Registration.Col.L.toRef.match_1)
  auxiliary _private.Cleap.Bridge.E5Registration.0.Cleap.Bridge.E5Registration.Col.L.toRef.match_1.splitter (matcher of Cleap.Bridge.E5Registration.Col.L.toRef.match_1)
-/
#guard_msgs in
#registration_check deriving Cleap.Lifted in
deriving instance Cleap.Lifted for Col

-- A recursive type, a type with a parameter, and a mutual pair: each clause of the rule on each shape.
inductive Tree where | leaf | node (l r : Tree)

/--
info: registration: deriving handler `Cleap.Lifted`: recorded 9, types 1, source 0, auxiliaries 61, known 0, remainder 0
  recorded Cleap.Bridge.E5Registration.Tree.L.branch (Cleap.Meta.generatedExt)
  recorded Cleap.Bridge.E5Registration.Tree.L.choice? (Cleap.Meta.generatedExt)
  recorded Cleap.Bridge.E5Registration.Tree.L.embed (Cleap.Meta.generatedExt)
  recorded Cleap.Bridge.E5Registration.Tree.L.instLifted (Cleap.Meta.generatedExt)
  recorded Cleap.Bridge.E5Registration.Tree.L.instNonDet (Cleap.Meta.generatedExt)
  recorded Cleap.Bridge.E5Registration.Tree.L.instNormalize (Cleap.Meta.generatedExt)
  recorded Cleap.Bridge.E5Registration.Tree.L.narrow (Cleap.Meta.generatedExt)
  recorded Cleap.Bridge.E5Registration.Tree.L.probe (Cleap.Meta.generatedExt)
  recorded Cleap.Bridge.E5Registration.Tree.L.resolve (Cleap.Meta.generatedExt)
  type Cleap.Bridge.E5Registration.Tree.L
  auxiliary Cleap.Bridge.E5Registration.Tree.L._sizeOf_1 (constructor fact of Cleap.Bridge.E5Registration.Tree.L)
  auxiliary Cleap.Bridge.E5Registration.Tree.L._sizeOf_inst (constructor fact of Cleap.Bridge.E5Registration.Tree.L)
  auxiliary Cleap.Bridge.E5Registration.Tree.L.below (recursor of Cleap.Bridge.E5Registration.Tree.L)
  auxiliary Cleap.Bridge.E5Registration.Tree.L.brecOn (recursor of Cleap.Bridge.E5Registration.Tree.L)
  auxiliary Cleap.Bridge.E5Registration.Tree.L.casesOn (recursor of Cleap.Bridge.E5Registration.Tree.L)
  auxiliary Cleap.Bridge.E5Registration.Tree.L.choice (constructor of Cleap.Bridge.E5Registration.Tree.L)
  auxiliary Cleap.Bridge.E5Registration.Tree.L.ctorElim (recursor of Cleap.Bridge.E5Registration.Tree.L)
  auxiliary Cleap.Bridge.E5Registration.Tree.L.ctorElimType (constructor fact of Cleap.Bridge.E5Registration.Tree.L)
  auxiliary Cleap.Bridge.E5Registration.Tree.L.ctorIdx (constructor fact of Cleap.Bridge.E5Registration.Tree.L)
  auxiliary Cleap.Bridge.E5Registration.Tree.L.cut (constructor of Cleap.Bridge.E5Registration.Tree.L)
  auxiliary Cleap.Bridge.E5Registration.Tree.L.fail (constructor of Cleap.Bridge.E5Registration.Tree.L)
  auxiliary Cleap.Bridge.E5Registration.Tree.L.guard (constructor of Cleap.Bridge.E5Registration.Tree.L)
  auxiliary Cleap.Bridge.E5Registration.Tree.L.hole (constructor of Cleap.Bridge.E5Registration.Tree.L)
  auxiliary Cleap.Bridge.E5Registration.Tree.L.leaf (constructor of Cleap.Bridge.E5Registration.Tree.L)
  auxiliary Cleap.Bridge.E5Registration.Tree.L.noConfusion (noConfusion of Cleap.Bridge.E5Registration.Tree.L)
  auxiliary Cleap.Bridge.E5Registration.Tree.L.noConfusionType (constructor fact of Cleap.Bridge.E5Registration.Tree.L)
  auxiliary Cleap.Bridge.E5Registration.Tree.L.node (constructor of Cleap.Bridge.E5Registration.Tree.L)
  auxiliary Cleap.Bridge.E5Registration.Tree.L.rec (recursor of Cleap.Bridge.E5Registration.Tree.L)
  auxiliary Cleap.Bridge.E5Registration.Tree.L.recOn (recursor of Cleap.Bridge.E5Registration.Tree.L)
  auxiliary Cleap.Bridge.E5Registration.Tree.L.brecOn.eq (recursor part of Cleap.Bridge.E5Registration.Tree.L.brecOn)
  auxiliary Cleap.Bridge.E5Registration.Tree.L.brecOn.go (recursor part of Cleap.Bridge.E5Registration.Tree.L.brecOn)
  auxiliary Cleap.Bridge.E5Registration.Tree.L.choice.elim (recursor of Cleap.Bridge.E5Registration.Tree.L.choice)
  auxiliary Cleap.Bridge.E5Registration.Tree.L.choice.inj (constructor fact of Cleap.Bridge.E5Registration.Tree.L.choice)
  auxiliary Cleap.Bridge.E5Registration.Tree.L.choice.injEq (constructor fact of Cleap.Bridge.E5Registration.Tree.L.choice)
  auxiliary Cleap.Bridge.E5Registration.Tree.L.choice.noConfusion (noConfusion of Cleap.Bridge.E5Registration.Tree.L.choice)
  auxiliary Cleap.Bridge.E5Registration.Tree.L.choice.sizeOf_spec (constructor fact of Cleap.Bridge.E5Registration.Tree.L.choice)
  auxiliary Cleap.Bridge.E5Registration.Tree.L.choice?.match_1 (matcher of Cleap.Bridge.E5Registration.Tree.L.choice?)
  auxiliary Cleap.Bridge.E5Registration.Tree.L.cut.elim (recursor of Cleap.Bridge.E5Registration.Tree.L.cut)
  auxiliary Cleap.Bridge.E5Registration.Tree.L.cut.sizeOf_spec (constructor fact of Cleap.Bridge.E5Registration.Tree.L.cut)
  auxiliary Cleap.Bridge.E5Registration.Tree.L.embed._sunfold (compilation of Cleap.Bridge.E5Registration.Tree.L.embed)
  auxiliary Cleap.Bridge.E5Registration.Tree.L.embed._unsafe_rec (compilation of Cleap.Bridge.E5Registration.Tree.L.embed)
  auxiliary Cleap.Bridge.E5Registration.Tree.L.embed.match_1 (matcher of Cleap.Bridge.E5Registration.Tree.L.embed)
  auxiliary Cleap.Bridge.E5Registration.Tree.L.fail.elim (recursor of Cleap.Bridge.E5Registration.Tree.L.fail)
  auxiliary Cleap.Bridge.E5Registration.Tree.L.fail.sizeOf_spec (constructor fact of Cleap.Bridge.E5Registration.Tree.L.fail)
  auxiliary Cleap.Bridge.E5Registration.Tree.L.guard.elim (recursor of Cleap.Bridge.E5Registration.Tree.L.guard)
  auxiliary Cleap.Bridge.E5Registration.Tree.L.guard.inj (constructor fact of Cleap.Bridge.E5Registration.Tree.L.guard)
  auxiliary Cleap.Bridge.E5Registration.Tree.L.guard.injEq (constructor fact of Cleap.Bridge.E5Registration.Tree.L.guard)
  auxiliary Cleap.Bridge.E5Registration.Tree.L.guard.noConfusion (noConfusion of Cleap.Bridge.E5Registration.Tree.L.guard)
  auxiliary Cleap.Bridge.E5Registration.Tree.L.guard.sizeOf_spec (constructor fact of Cleap.Bridge.E5Registration.Tree.L.guard)
  auxiliary Cleap.Bridge.E5Registration.Tree.L.hole.elim (recursor of Cleap.Bridge.E5Registration.Tree.L.hole)
  auxiliary Cleap.Bridge.E5Registration.Tree.L.hole.inj (constructor fact of Cleap.Bridge.E5Registration.Tree.L.hole)
  auxiliary Cleap.Bridge.E5Registration.Tree.L.hole.injEq (constructor fact of Cleap.Bridge.E5Registration.Tree.L.hole)
  auxiliary Cleap.Bridge.E5Registration.Tree.L.hole.noConfusion (noConfusion of Cleap.Bridge.E5Registration.Tree.L.hole)
  auxiliary Cleap.Bridge.E5Registration.Tree.L.hole.sizeOf_spec (constructor fact of Cleap.Bridge.E5Registration.Tree.L.hole)
  auxiliary Cleap.Bridge.E5Registration.Tree.L.leaf.elim (recursor of Cleap.Bridge.E5Registration.Tree.L.leaf)
  auxiliary Cleap.Bridge.E5Registration.Tree.L.leaf.sizeOf_spec (constructor fact of Cleap.Bridge.E5Registration.Tree.L.leaf)
  auxiliary Cleap.Bridge.E5Registration.Tree.L.node.elim (recursor of Cleap.Bridge.E5Registration.Tree.L.node)
  auxiliary Cleap.Bridge.E5Registration.Tree.L.node.inj (constructor fact of Cleap.Bridge.E5Registration.Tree.L.node)
  auxiliary Cleap.Bridge.E5Registration.Tree.L.node.injEq (constructor fact of Cleap.Bridge.E5Registration.Tree.L.node)
  auxiliary Cleap.Bridge.E5Registration.Tree.L.node.noConfusion (noConfusion of Cleap.Bridge.E5Registration.Tree.L.node)
  auxiliary Cleap.Bridge.E5Registration.Tree.L.node.sizeOf_spec (constructor fact of Cleap.Bridge.E5Registration.Tree.L.node)
  auxiliary Cleap.Bridge.E5Registration.Tree.L.probe._sunfold (compilation of Cleap.Bridge.E5Registration.Tree.L.probe)
  auxiliary Cleap.Bridge.E5Registration.Tree.L.probe._unsafe_rec (compilation of Cleap.Bridge.E5Registration.Tree.L.probe)
  auxiliary Cleap.Bridge.E5Registration.Tree.L.probe.match_1 (matcher of Cleap.Bridge.E5Registration.Tree.L.probe)
  auxiliary Cleap.Bridge.E5Registration.Tree.L.probe.match_2 (matcher of Cleap.Bridge.E5Registration.Tree.L.probe)
  auxiliary Cleap.Bridge.E5Registration.Tree.L.probe.match_3 (matcher of Cleap.Bridge.E5Registration.Tree.L.probe)
  auxiliary Cleap.Bridge.E5Registration.Tree.L.probe.match_4 (matcher of Cleap.Bridge.E5Registration.Tree.L.probe)
  auxiliary Cleap.Bridge.E5Registration.Tree.L.resolve._sunfold (compilation of Cleap.Bridge.E5Registration.Tree.L.resolve)
  auxiliary Cleap.Bridge.E5Registration.Tree.L.resolve._unsafe_rec (compilation of Cleap.Bridge.E5Registration.Tree.L.resolve)
  auxiliary Cleap.Bridge.E5Registration.Tree.L.resolve.match_1 (matcher of Cleap.Bridge.E5Registration.Tree.L.resolve)
  auxiliary Cleap.Bridge.E5Registration.Tree.L.resolve.match_2 (matcher of Cleap.Bridge.E5Registration.Tree.L.resolve)
-/
#guard_msgs in
#registration_check deriving Cleap.Lifted in
deriving instance Cleap.Lifted for Tree

inductive Box (α : Type) where | mk (a : α)

/--
info: registration: deriving handler `Cleap.Lifted`: recorded 9, types 1, source 0, auxiliaries 51, known 0, remainder 0
  recorded Cleap.Bridge.E5Registration.Box.L.branch (Cleap.Meta.generatedExt)
  recorded Cleap.Bridge.E5Registration.Box.L.choice? (Cleap.Meta.generatedExt)
  recorded Cleap.Bridge.E5Registration.Box.L.embed (Cleap.Meta.generatedExt)
  recorded Cleap.Bridge.E5Registration.Box.L.instLifted (Cleap.Meta.generatedExt)
  recorded Cleap.Bridge.E5Registration.Box.L.instNonDet (Cleap.Meta.generatedExt)
  recorded Cleap.Bridge.E5Registration.Box.L.instNormalize (Cleap.Meta.generatedExt)
  recorded Cleap.Bridge.E5Registration.Box.L.narrow (Cleap.Meta.generatedExt)
  recorded Cleap.Bridge.E5Registration.Box.L.probe (Cleap.Meta.generatedExt)
  recorded Cleap.Bridge.E5Registration.Box.L.resolve (Cleap.Meta.generatedExt)
  type Cleap.Bridge.E5Registration.Box.L
  auxiliary Cleap.Bridge.E5Registration.Box.L._sizeOf_1 (constructor fact of Cleap.Bridge.E5Registration.Box.L)
  auxiliary Cleap.Bridge.E5Registration.Box.L._sizeOf_inst (constructor fact of Cleap.Bridge.E5Registration.Box.L)
  auxiliary Cleap.Bridge.E5Registration.Box.L.below (recursor of Cleap.Bridge.E5Registration.Box.L)
  auxiliary Cleap.Bridge.E5Registration.Box.L.brecOn (recursor of Cleap.Bridge.E5Registration.Box.L)
  auxiliary Cleap.Bridge.E5Registration.Box.L.casesOn (recursor of Cleap.Bridge.E5Registration.Box.L)
  auxiliary Cleap.Bridge.E5Registration.Box.L.choice (constructor of Cleap.Bridge.E5Registration.Box.L)
  auxiliary Cleap.Bridge.E5Registration.Box.L.ctorElim (recursor of Cleap.Bridge.E5Registration.Box.L)
  auxiliary Cleap.Bridge.E5Registration.Box.L.ctorElimType (constructor fact of Cleap.Bridge.E5Registration.Box.L)
  auxiliary Cleap.Bridge.E5Registration.Box.L.ctorIdx (constructor fact of Cleap.Bridge.E5Registration.Box.L)
  auxiliary Cleap.Bridge.E5Registration.Box.L.cut (constructor of Cleap.Bridge.E5Registration.Box.L)
  auxiliary Cleap.Bridge.E5Registration.Box.L.fail (constructor of Cleap.Bridge.E5Registration.Box.L)
  auxiliary Cleap.Bridge.E5Registration.Box.L.guard (constructor of Cleap.Bridge.E5Registration.Box.L)
  auxiliary Cleap.Bridge.E5Registration.Box.L.hole (constructor of Cleap.Bridge.E5Registration.Box.L)
  auxiliary Cleap.Bridge.E5Registration.Box.L.mk (constructor of Cleap.Bridge.E5Registration.Box.L)
  auxiliary Cleap.Bridge.E5Registration.Box.L.noConfusion (noConfusion of Cleap.Bridge.E5Registration.Box.L)
  auxiliary Cleap.Bridge.E5Registration.Box.L.noConfusionType (constructor fact of Cleap.Bridge.E5Registration.Box.L)
  auxiliary Cleap.Bridge.E5Registration.Box.L.rec (recursor of Cleap.Bridge.E5Registration.Box.L)
  auxiliary Cleap.Bridge.E5Registration.Box.L.recOn (recursor of Cleap.Bridge.E5Registration.Box.L)
  auxiliary Cleap.Bridge.E5Registration.Box.L.brecOn.eq (recursor part of Cleap.Bridge.E5Registration.Box.L.brecOn)
  auxiliary Cleap.Bridge.E5Registration.Box.L.brecOn.go (recursor part of Cleap.Bridge.E5Registration.Box.L.brecOn)
  auxiliary Cleap.Bridge.E5Registration.Box.L.choice.elim (recursor of Cleap.Bridge.E5Registration.Box.L.choice)
  auxiliary Cleap.Bridge.E5Registration.Box.L.choice.inj (constructor fact of Cleap.Bridge.E5Registration.Box.L.choice)
  auxiliary Cleap.Bridge.E5Registration.Box.L.choice.injEq (constructor fact of Cleap.Bridge.E5Registration.Box.L.choice)
  auxiliary Cleap.Bridge.E5Registration.Box.L.choice.noConfusion (noConfusion of Cleap.Bridge.E5Registration.Box.L.choice)
  auxiliary Cleap.Bridge.E5Registration.Box.L.choice.sizeOf_spec (constructor fact of Cleap.Bridge.E5Registration.Box.L.choice)
  auxiliary Cleap.Bridge.E5Registration.Box.L.choice?.match_1 (matcher of Cleap.Bridge.E5Registration.Box.L.choice?)
  auxiliary Cleap.Bridge.E5Registration.Box.L.cut.elim (recursor of Cleap.Bridge.E5Registration.Box.L.cut)
  auxiliary Cleap.Bridge.E5Registration.Box.L.cut.sizeOf_spec (constructor fact of Cleap.Bridge.E5Registration.Box.L.cut)
  auxiliary Cleap.Bridge.E5Registration.Box.L.embed.match_1 (matcher of Cleap.Bridge.E5Registration.Box.L.embed)
  auxiliary Cleap.Bridge.E5Registration.Box.L.fail.elim (recursor of Cleap.Bridge.E5Registration.Box.L.fail)
  auxiliary Cleap.Bridge.E5Registration.Box.L.fail.sizeOf_spec (constructor fact of Cleap.Bridge.E5Registration.Box.L.fail)
  auxiliary Cleap.Bridge.E5Registration.Box.L.guard.elim (recursor of Cleap.Bridge.E5Registration.Box.L.guard)
  auxiliary Cleap.Bridge.E5Registration.Box.L.guard.inj (constructor fact of Cleap.Bridge.E5Registration.Box.L.guard)
  auxiliary Cleap.Bridge.E5Registration.Box.L.guard.injEq (constructor fact of Cleap.Bridge.E5Registration.Box.L.guard)
  auxiliary Cleap.Bridge.E5Registration.Box.L.guard.noConfusion (noConfusion of Cleap.Bridge.E5Registration.Box.L.guard)
  auxiliary Cleap.Bridge.E5Registration.Box.L.guard.sizeOf_spec (constructor fact of Cleap.Bridge.E5Registration.Box.L.guard)
  auxiliary Cleap.Bridge.E5Registration.Box.L.hole.elim (recursor of Cleap.Bridge.E5Registration.Box.L.hole)
  auxiliary Cleap.Bridge.E5Registration.Box.L.hole.inj (constructor fact of Cleap.Bridge.E5Registration.Box.L.hole)
  auxiliary Cleap.Bridge.E5Registration.Box.L.hole.injEq (constructor fact of Cleap.Bridge.E5Registration.Box.L.hole)
  auxiliary Cleap.Bridge.E5Registration.Box.L.hole.noConfusion (noConfusion of Cleap.Bridge.E5Registration.Box.L.hole)
  auxiliary Cleap.Bridge.E5Registration.Box.L.hole.sizeOf_spec (constructor fact of Cleap.Bridge.E5Registration.Box.L.hole)
  auxiliary Cleap.Bridge.E5Registration.Box.L.mk.elim (recursor of Cleap.Bridge.E5Registration.Box.L.mk)
  auxiliary Cleap.Bridge.E5Registration.Box.L.mk.inj (constructor fact of Cleap.Bridge.E5Registration.Box.L.mk)
  auxiliary Cleap.Bridge.E5Registration.Box.L.mk.injEq (constructor fact of Cleap.Bridge.E5Registration.Box.L.mk)
  auxiliary Cleap.Bridge.E5Registration.Box.L.mk.noConfusion (noConfusion of Cleap.Bridge.E5Registration.Box.L.mk)
  auxiliary Cleap.Bridge.E5Registration.Box.L.mk.sizeOf_spec (constructor fact of Cleap.Bridge.E5Registration.Box.L.mk)
  auxiliary Cleap.Bridge.E5Registration.Box.L.narrow.match_1 (matcher of Cleap.Bridge.E5Registration.Box.L.narrow)
  auxiliary Cleap.Bridge.E5Registration.Box.L.probe._sunfold (compilation of Cleap.Bridge.E5Registration.Box.L.probe)
  auxiliary Cleap.Bridge.E5Registration.Box.L.probe._unsafe_rec (compilation of Cleap.Bridge.E5Registration.Box.L.probe)
  auxiliary Cleap.Bridge.E5Registration.Box.L.probe.match_1 (matcher of Cleap.Bridge.E5Registration.Box.L.probe)
  auxiliary Cleap.Bridge.E5Registration.Box.L.resolve.match_1 (matcher of Cleap.Bridge.E5Registration.Box.L.resolve)
-/
#guard_msgs in
#registration_check deriving Cleap.Lifted in
deriving instance Cleap.Lifted for Box

mutual
inductive Ev where | z | s (o : Od)
inductive Od where | s (e : Ev)
end

/--
info: registration: deriving handler `Cleap.Lifted`: recorded 12, types 2, source 0, auxiliaries 99, known 0, remainder 0
  recorded Cleap.Bridge.E5Registration.Ev.L.branch (Cleap.Meta.generatedExt)
  recorded Cleap.Bridge.E5Registration.Ev.L.choice? (Cleap.Meta.generatedExt)
  recorded Cleap.Bridge.E5Registration.Ev.L.embed (Cleap.Meta.generatedExt)
  recorded Cleap.Bridge.E5Registration.Ev.L.instLifted (Cleap.Meta.generatedExt)
  recorded Cleap.Bridge.E5Registration.Ev.L.instNonDet (Cleap.Meta.generatedExt)
  recorded Cleap.Bridge.E5Registration.Ev.L.narrow (Cleap.Meta.generatedExt)
  recorded Cleap.Bridge.E5Registration.Od.L.branch (Cleap.Meta.generatedExt)
  recorded Cleap.Bridge.E5Registration.Od.L.choice? (Cleap.Meta.generatedExt)
  recorded Cleap.Bridge.E5Registration.Od.L.embed (Cleap.Meta.generatedExt)
  recorded Cleap.Bridge.E5Registration.Od.L.instLifted (Cleap.Meta.generatedExt)
  recorded Cleap.Bridge.E5Registration.Od.L.instNonDet (Cleap.Meta.generatedExt)
  recorded Cleap.Bridge.E5Registration.Od.L.narrow (Cleap.Meta.generatedExt)
  type Cleap.Bridge.E5Registration.Ev.L
  type Cleap.Bridge.E5Registration.Od.L
  auxiliary Cleap.Bridge.E5Registration.Ev.L._sizeOf_1 (constructor fact of Cleap.Bridge.E5Registration.Ev.L)
  auxiliary Cleap.Bridge.E5Registration.Ev.L._sizeOf_2 (constructor fact of Cleap.Bridge.E5Registration.Ev.L)
  auxiliary Cleap.Bridge.E5Registration.Ev.L._sizeOf_inst (constructor fact of Cleap.Bridge.E5Registration.Ev.L)
  auxiliary Cleap.Bridge.E5Registration.Ev.L.below (recursor of Cleap.Bridge.E5Registration.Ev.L)
  auxiliary Cleap.Bridge.E5Registration.Ev.L.brecOn (recursor of Cleap.Bridge.E5Registration.Ev.L)
  auxiliary Cleap.Bridge.E5Registration.Ev.L.casesOn (recursor of Cleap.Bridge.E5Registration.Ev.L)
  auxiliary Cleap.Bridge.E5Registration.Ev.L.choice (constructor of Cleap.Bridge.E5Registration.Ev.L)
  auxiliary Cleap.Bridge.E5Registration.Ev.L.ctorElim (recursor of Cleap.Bridge.E5Registration.Ev.L)
  auxiliary Cleap.Bridge.E5Registration.Ev.L.ctorElimType (constructor fact of Cleap.Bridge.E5Registration.Ev.L)
  auxiliary Cleap.Bridge.E5Registration.Ev.L.ctorIdx (constructor fact of Cleap.Bridge.E5Registration.Ev.L)
  auxiliary Cleap.Bridge.E5Registration.Ev.L.cut (constructor of Cleap.Bridge.E5Registration.Ev.L)
  auxiliary Cleap.Bridge.E5Registration.Ev.L.fail (constructor of Cleap.Bridge.E5Registration.Ev.L)
  auxiliary Cleap.Bridge.E5Registration.Ev.L.guard (constructor of Cleap.Bridge.E5Registration.Ev.L)
  auxiliary Cleap.Bridge.E5Registration.Ev.L.hole (constructor of Cleap.Bridge.E5Registration.Ev.L)
  auxiliary Cleap.Bridge.E5Registration.Ev.L.noConfusion (noConfusion of Cleap.Bridge.E5Registration.Ev.L)
  auxiliary Cleap.Bridge.E5Registration.Ev.L.noConfusionType (constructor fact of Cleap.Bridge.E5Registration.Ev.L)
  auxiliary Cleap.Bridge.E5Registration.Ev.L.rec (recursor of Cleap.Bridge.E5Registration.Ev.L)
  auxiliary Cleap.Bridge.E5Registration.Ev.L.recOn (recursor of Cleap.Bridge.E5Registration.Ev.L)
  auxiliary Cleap.Bridge.E5Registration.Ev.L.s (constructor of Cleap.Bridge.E5Registration.Ev.L)
  auxiliary Cleap.Bridge.E5Registration.Ev.L.z (constructor of Cleap.Bridge.E5Registration.Ev.L)
  auxiliary Cleap.Bridge.E5Registration.Od.L._sizeOf_inst (constructor fact of Cleap.Bridge.E5Registration.Od.L)
  auxiliary Cleap.Bridge.E5Registration.Od.L.below (recursor of Cleap.Bridge.E5Registration.Od.L)
  auxiliary Cleap.Bridge.E5Registration.Od.L.brecOn (recursor of Cleap.Bridge.E5Registration.Od.L)
  auxiliary Cleap.Bridge.E5Registration.Od.L.casesOn (recursor of Cleap.Bridge.E5Registration.Od.L)
  auxiliary Cleap.Bridge.E5Registration.Od.L.choice (constructor of Cleap.Bridge.E5Registration.Od.L)
  auxiliary Cleap.Bridge.E5Registration.Od.L.ctorElim (recursor of Cleap.Bridge.E5Registration.Od.L)
  auxiliary Cleap.Bridge.E5Registration.Od.L.ctorElimType (constructor fact of Cleap.Bridge.E5Registration.Od.L)
  auxiliary Cleap.Bridge.E5Registration.Od.L.ctorIdx (constructor fact of Cleap.Bridge.E5Registration.Od.L)
  auxiliary Cleap.Bridge.E5Registration.Od.L.cut (constructor of Cleap.Bridge.E5Registration.Od.L)
  auxiliary Cleap.Bridge.E5Registration.Od.L.fail (constructor of Cleap.Bridge.E5Registration.Od.L)
  auxiliary Cleap.Bridge.E5Registration.Od.L.guard (constructor of Cleap.Bridge.E5Registration.Od.L)
  auxiliary Cleap.Bridge.E5Registration.Od.L.hole (constructor of Cleap.Bridge.E5Registration.Od.L)
  auxiliary Cleap.Bridge.E5Registration.Od.L.noConfusion (noConfusion of Cleap.Bridge.E5Registration.Od.L)
  auxiliary Cleap.Bridge.E5Registration.Od.L.noConfusionType (constructor fact of Cleap.Bridge.E5Registration.Od.L)
  auxiliary Cleap.Bridge.E5Registration.Od.L.rec (recursor of Cleap.Bridge.E5Registration.Od.L)
  auxiliary Cleap.Bridge.E5Registration.Od.L.recOn (recursor of Cleap.Bridge.E5Registration.Od.L)
  auxiliary Cleap.Bridge.E5Registration.Od.L.s (constructor of Cleap.Bridge.E5Registration.Od.L)
  auxiliary Cleap.Bridge.E5Registration.Ev.L.brecOn.eq (recursor part of Cleap.Bridge.E5Registration.Ev.L.brecOn)
  auxiliary Cleap.Bridge.E5Registration.Ev.L.brecOn.go (recursor part of Cleap.Bridge.E5Registration.Ev.L.brecOn)
  auxiliary Cleap.Bridge.E5Registration.Ev.L.choice.elim (recursor of Cleap.Bridge.E5Registration.Ev.L.choice)
  auxiliary Cleap.Bridge.E5Registration.Ev.L.choice.inj (constructor fact of Cleap.Bridge.E5Registration.Ev.L.choice)
  auxiliary Cleap.Bridge.E5Registration.Ev.L.choice.injEq (constructor fact of Cleap.Bridge.E5Registration.Ev.L.choice)
  auxiliary Cleap.Bridge.E5Registration.Ev.L.choice.noConfusion (noConfusion of Cleap.Bridge.E5Registration.Ev.L.choice)
  auxiliary Cleap.Bridge.E5Registration.Ev.L.choice.sizeOf_spec (constructor fact of Cleap.Bridge.E5Registration.Ev.L.choice)
  auxiliary Cleap.Bridge.E5Registration.Ev.L.choice?.match_1 (matcher of Cleap.Bridge.E5Registration.Ev.L.choice?)
  auxiliary Cleap.Bridge.E5Registration.Ev.L.cut.elim (recursor of Cleap.Bridge.E5Registration.Ev.L.cut)
  auxiliary Cleap.Bridge.E5Registration.Ev.L.cut.sizeOf_spec (constructor fact of Cleap.Bridge.E5Registration.Ev.L.cut)
  auxiliary Cleap.Bridge.E5Registration.Ev.L.embed._sunfold (compilation of Cleap.Bridge.E5Registration.Ev.L.embed)
  auxiliary Cleap.Bridge.E5Registration.Ev.L.embed._unsafe_rec (compilation of Cleap.Bridge.E5Registration.Ev.L.embed)
  auxiliary Cleap.Bridge.E5Registration.Ev.L.embed.match_1 (matcher of Cleap.Bridge.E5Registration.Ev.L.embed)
  auxiliary Cleap.Bridge.E5Registration.Ev.L.fail.elim (recursor of Cleap.Bridge.E5Registration.Ev.L.fail)
  auxiliary Cleap.Bridge.E5Registration.Ev.L.fail.sizeOf_spec (constructor fact of Cleap.Bridge.E5Registration.Ev.L.fail)
  auxiliary Cleap.Bridge.E5Registration.Ev.L.guard.elim (recursor of Cleap.Bridge.E5Registration.Ev.L.guard)
  auxiliary Cleap.Bridge.E5Registration.Ev.L.guard.inj (constructor fact of Cleap.Bridge.E5Registration.Ev.L.guard)
  auxiliary Cleap.Bridge.E5Registration.Ev.L.guard.injEq (constructor fact of Cleap.Bridge.E5Registration.Ev.L.guard)
  auxiliary Cleap.Bridge.E5Registration.Ev.L.guard.noConfusion (noConfusion of Cleap.Bridge.E5Registration.Ev.L.guard)
  auxiliary Cleap.Bridge.E5Registration.Ev.L.guard.sizeOf_spec (constructor fact of Cleap.Bridge.E5Registration.Ev.L.guard)
  auxiliary Cleap.Bridge.E5Registration.Ev.L.hole.elim (recursor of Cleap.Bridge.E5Registration.Ev.L.hole)
  auxiliary Cleap.Bridge.E5Registration.Ev.L.hole.inj (constructor fact of Cleap.Bridge.E5Registration.Ev.L.hole)
  auxiliary Cleap.Bridge.E5Registration.Ev.L.hole.injEq (constructor fact of Cleap.Bridge.E5Registration.Ev.L.hole)
  auxiliary Cleap.Bridge.E5Registration.Ev.L.hole.noConfusion (noConfusion of Cleap.Bridge.E5Registration.Ev.L.hole)
  auxiliary Cleap.Bridge.E5Registration.Ev.L.hole.sizeOf_spec (constructor fact of Cleap.Bridge.E5Registration.Ev.L.hole)
  auxiliary Cleap.Bridge.E5Registration.Ev.L.s.elim (recursor of Cleap.Bridge.E5Registration.Ev.L.s)
  auxiliary Cleap.Bridge.E5Registration.Ev.L.s.inj (constructor fact of Cleap.Bridge.E5Registration.Ev.L.s)
  auxiliary Cleap.Bridge.E5Registration.Ev.L.s.injEq (constructor fact of Cleap.Bridge.E5Registration.Ev.L.s)
  auxiliary Cleap.Bridge.E5Registration.Ev.L.s.noConfusion (noConfusion of Cleap.Bridge.E5Registration.Ev.L.s)
  auxiliary Cleap.Bridge.E5Registration.Ev.L.s.sizeOf_spec (constructor fact of Cleap.Bridge.E5Registration.Ev.L.s)
  auxiliary Cleap.Bridge.E5Registration.Ev.L.z.elim (recursor of Cleap.Bridge.E5Registration.Ev.L.z)
  auxiliary Cleap.Bridge.E5Registration.Ev.L.z.sizeOf_spec (constructor fact of Cleap.Bridge.E5Registration.Ev.L.z)
  auxiliary Cleap.Bridge.E5Registration.Od.L.brecOn.eq (recursor part of Cleap.Bridge.E5Registration.Od.L.brecOn)
  auxiliary Cleap.Bridge.E5Registration.Od.L.brecOn.go (recursor part of Cleap.Bridge.E5Registration.Od.L.brecOn)
  auxiliary Cleap.Bridge.E5Registration.Od.L.choice.elim (recursor of Cleap.Bridge.E5Registration.Od.L.choice)
  auxiliary Cleap.Bridge.E5Registration.Od.L.choice.inj (constructor fact of Cleap.Bridge.E5Registration.Od.L.choice)
  auxiliary Cleap.Bridge.E5Registration.Od.L.choice.injEq (constructor fact of Cleap.Bridge.E5Registration.Od.L.choice)
  auxiliary Cleap.Bridge.E5Registration.Od.L.choice.noConfusion (noConfusion of Cleap.Bridge.E5Registration.Od.L.choice)
  auxiliary Cleap.Bridge.E5Registration.Od.L.choice.sizeOf_spec (constructor fact of Cleap.Bridge.E5Registration.Od.L.choice)
  auxiliary Cleap.Bridge.E5Registration.Od.L.choice?.match_1 (matcher of Cleap.Bridge.E5Registration.Od.L.choice?)
  auxiliary Cleap.Bridge.E5Registration.Od.L.cut.elim (recursor of Cleap.Bridge.E5Registration.Od.L.cut)
  auxiliary Cleap.Bridge.E5Registration.Od.L.cut.sizeOf_spec (constructor fact of Cleap.Bridge.E5Registration.Od.L.cut)
  auxiliary Cleap.Bridge.E5Registration.Od.L.embed._sunfold (compilation of Cleap.Bridge.E5Registration.Od.L.embed)
  auxiliary Cleap.Bridge.E5Registration.Od.L.embed._unsafe_rec (compilation of Cleap.Bridge.E5Registration.Od.L.embed)
  auxiliary Cleap.Bridge.E5Registration.Od.L.embed.match_1 (matcher of Cleap.Bridge.E5Registration.Od.L.embed)
  auxiliary Cleap.Bridge.E5Registration.Od.L.fail.elim (recursor of Cleap.Bridge.E5Registration.Od.L.fail)
  auxiliary Cleap.Bridge.E5Registration.Od.L.fail.sizeOf_spec (constructor fact of Cleap.Bridge.E5Registration.Od.L.fail)
  auxiliary Cleap.Bridge.E5Registration.Od.L.guard.elim (recursor of Cleap.Bridge.E5Registration.Od.L.guard)
  auxiliary Cleap.Bridge.E5Registration.Od.L.guard.inj (constructor fact of Cleap.Bridge.E5Registration.Od.L.guard)
  auxiliary Cleap.Bridge.E5Registration.Od.L.guard.injEq (constructor fact of Cleap.Bridge.E5Registration.Od.L.guard)
  auxiliary Cleap.Bridge.E5Registration.Od.L.guard.noConfusion (noConfusion of Cleap.Bridge.E5Registration.Od.L.guard)
  auxiliary Cleap.Bridge.E5Registration.Od.L.guard.sizeOf_spec (constructor fact of Cleap.Bridge.E5Registration.Od.L.guard)
  auxiliary Cleap.Bridge.E5Registration.Od.L.hole.elim (recursor of Cleap.Bridge.E5Registration.Od.L.hole)
  auxiliary Cleap.Bridge.E5Registration.Od.L.hole.inj (constructor fact of Cleap.Bridge.E5Registration.Od.L.hole)
  auxiliary Cleap.Bridge.E5Registration.Od.L.hole.injEq (constructor fact of Cleap.Bridge.E5Registration.Od.L.hole)
  auxiliary Cleap.Bridge.E5Registration.Od.L.hole.noConfusion (noConfusion of Cleap.Bridge.E5Registration.Od.L.hole)
  auxiliary Cleap.Bridge.E5Registration.Od.L.hole.sizeOf_spec (constructor fact of Cleap.Bridge.E5Registration.Od.L.hole)
  auxiliary Cleap.Bridge.E5Registration.Od.L.s.elim (recursor of Cleap.Bridge.E5Registration.Od.L.s)
  auxiliary Cleap.Bridge.E5Registration.Od.L.s.inj (constructor fact of Cleap.Bridge.E5Registration.Od.L.s)
  auxiliary Cleap.Bridge.E5Registration.Od.L.s.injEq (constructor fact of Cleap.Bridge.E5Registration.Od.L.s)
  auxiliary Cleap.Bridge.E5Registration.Od.L.s.noConfusion (noConfusion of Cleap.Bridge.E5Registration.Od.L.s)
  auxiliary Cleap.Bridge.E5Registration.Od.L.s.sizeOf_spec (constructor fact of Cleap.Bridge.E5Registration.Od.L.s)
-/
#guard_msgs in
#registration_check deriving Cleap.Lifted in
deriving instance Cleap.Lifted for Ev

/--
info: Cleap.Bridge.E5Registration.Col.L is connected to KicsLean.Bool.L over Bool
---
info: registration: command `Cleap.Meta.«_aux_Cleap_Meta_Connect___elabRules_Cleap_Meta_command#logic_connection__1»`: recorded 0, types 0, source 0, auxiliaries 0, known 0, remainder 0
-/
#guard_msgs in
#registration_check command Cleap.Meta.«_aux_Cleap_Meta_Connect___elabRules_Cleap_Meta_command#logic_connection__1» in
#logic_connection Col

-- Step E9 (doc/TASK-E9.md W1, criterion 1): a generator that emits one declaration owes a rollback check too.
/--
info: rollback: command `Cleap.Meta.«_aux_Cleap_Meta_Admissible___elabRules_Cleap_Meta_command#logic_witness__1»`: the injected kernel failure after its own work left nothing (no declaration, no recovery axiom, no extension entry); the retry under the same names adds 1 declarations
-/
#guard_msgs in
#e8_rollback command Cleap.Meta.«_aux_Cleap_Meta_Admissible___elabRules_Cleap_Meta_command#logic_witness__1» in
#logic_witness Col

/--
info: Cleap.Bridge.E5Registration.Col.groundWitness := Col.r
---
info: registration: command `Cleap.Meta.«_aux_Cleap_Meta_Admissible___elabRules_Cleap_Meta_command#logic_witness__1»`: recorded 1, types 0, source 0, auxiliaries 0, known 0, remainder 0
  recorded Cleap.Bridge.E5Registration.Col.groundWitness (Cleap.Meta.generatedExt)
-/
#guard_msgs in
#registration_check command Cleap.Meta.«_aux_Cleap_Meta_Admissible___elabRules_Cleap_Meta_command#logic_witness__1» in
#logic_witness Col

/--
info: rollback: command `Cleap.Meta.elabLogicDef`: the injected kernel failure after its own work left nothing (no declaration, no recovery axiom, no extension entry); the retry under the same names adds 29 declarations
-/
#guard_msgs in
#e8_rollback command Cleap.Meta.elabLogicDef in
@[logic] def e5q : N := let x : N := free; N.succ x

/--
info: registration: command `Cleap.Meta.elabLogicDef`: recorded 15, types 0, source 1, auxiliaries 13, known 0, remainder 0
  recorded Cleap.Bridge.E5Registration.e5q.L (Cleap.Meta.generatedExt)
  recorded Cleap.Bridge.E5Registration.e5q.R (Cleap.Meta.generatedProofExt)
  recorded Cleap.Bridge.E5Registration.e5q.alts (Cleap.Meta.generatedProofExt)
  recorded Cleap.Bridge.E5Registration.e5q.bbranching (Cleap.Meta.generatedProofExt)
  recorded Cleap.Bridge.E5Registration.e5q.ctx (Cleap.Meta.generatedExt)
  recorded Cleap.Bridge.E5Registration.e5q.ctxR (Cleap.Meta.generatedExt)
  recorded Cleap.Bridge.E5Registration.e5q.ctx_flat (Cleap.Meta.generatedProofExt)
  recorded Cleap.Bridge.E5Registration.e5q.good (Cleap.Meta.generatedProofExt)
  recorded Cleap.Bridge.E5Registration.e5q.keyCons (Cleap.Meta.generatedProofExt)
  recorded Cleap.Bridge.E5Registration.e5q.legal (Cleap.Meta.generatedProofExt)
  recorded Cleap.Bridge.E5Registration.e5q.typed (Cleap.Meta.generatedProofExt)
  recorded Cleap.Bridge.E5Registration.e5q.wellTyped_iff_raw (Cleap.Meta.generatedProofExt)
  recorded Cleap.Bridge.E5Registration.e5q.L.good (Cleap.Meta.generatedProofExt)
  recorded Cleap.Bridge.E5Registration.e5q.L.keys (Cleap.Meta.generatedProofExt)
  recorded Cleap.Bridge.E5Registration.e5q.L.mono (Cleap.Meta.generatedProofExt)
  source LogicSkel.Cleap.Bridge.E5Registration.e5q
  auxiliary Cleap.Bridge.E5Registration.e5q.L.eq_1 (equation of Cleap.Bridge.E5Registration.e5q.L)
  auxiliary Cleap.Bridge.E5Registration.e5q.ctx.eq_1 (equation of Cleap.Bridge.E5Registration.e5q.ctx)
  auxiliary Cleap.Bridge.E5Registration.e5q.ctxR.eq_1 (equation of Cleap.Bridge.E5Registration.e5q.ctxR)
  auxiliary Cleap.Bridge.E5Registration.e5q.ctxR.eq_2 (equation of Cleap.Bridge.E5Registration.e5q.ctxR)
  auxiliary Cleap.Bridge.E5Registration.e5q.ctxR.eq_3 (equation of Cleap.Bridge.E5Registration.e5q.ctxR)
  auxiliary Cleap.Bridge.E5Registration.e5q.ctxR.match_1 (matcher of Cleap.Bridge.E5Registration.e5q.ctxR)
  auxiliary Cleap.Bridge.E5Registration.e5q.ctxR.match_2 (matcher of Cleap.Bridge.E5Registration.e5q.ctxR)
  auxiliary _private.Cleap.Bridge.E5Registration.0.Cleap.Bridge.E5Registration.e5q.ctxR.match_1.eq_1 (matcher of Cleap.Bridge.E5Registration.e5q.ctxR.match_1)
  auxiliary _private.Cleap.Bridge.E5Registration.0.Cleap.Bridge.E5Registration.e5q.ctxR.match_1.eq_2 (matcher of Cleap.Bridge.E5Registration.e5q.ctxR.match_1)
  auxiliary _private.Cleap.Bridge.E5Registration.0.Cleap.Bridge.E5Registration.e5q.ctxR.match_1.splitter (matcher of Cleap.Bridge.E5Registration.e5q.ctxR.match_1)
  auxiliary _private.Cleap.Bridge.E5Registration.0.Cleap.Bridge.E5Registration.e5q.ctxR.match_2.eq_1 (matcher of Cleap.Bridge.E5Registration.e5q.ctxR.match_2)
  auxiliary _private.Cleap.Bridge.E5Registration.0.Cleap.Bridge.E5Registration.e5q.ctxR.match_2.eq_2 (matcher of Cleap.Bridge.E5Registration.e5q.ctxR.match_2)
  auxiliary _private.Cleap.Bridge.E5Registration.0.Cleap.Bridge.E5Registration.e5q.ctxR.match_2.splitter (matcher of Cleap.Bridge.E5Registration.e5q.ctxR.match_2)
-/
#guard_msgs in
#registration_check command Cleap.Meta.elabLogicDef in
@[logic] def e5q : N := let x : N := free; N.succ x

-- The skeleton is the user's body (source): equal to the plain definition, written as the surface
-- reads it (`free` is `Logic.free`; the surface reads a `let` of a logic variable as `have`).
noncomputable def e5qPlain : N := have x := Logic.free; N.succ x
/--
info: registration: the skeleton `LogicSkel.Cleap.Bridge.E5Registration.e5q` equals `Cleap.Bridge.E5Registration.e5qPlain` (type and value)
-/
#guard_msgs in
#registration_same_source LogicSkel.Cleap.Bridge.E5Registration.e5q e5qPlain

/--
info: registration: command `Cleap.Meta.elabLogicDef`: recorded 28, types 0, source 1, auxiliaries 30, known 0, remainder 0
  recorded Cleap.Bridge.E5Registration.e5a.G (Cleap.Meta.generatedExt)
  recorded Cleap.Bridge.E5Registration.e5a.G_aw_all (Cleap.Meta.generatedProofExt)
  recorded Cleap.Bridge.E5Registration.e5a.G_good_all (Cleap.Meta.generatedProofExt)
  recorded Cleap.Bridge.E5Registration.e5a.G_keys_all (Cleap.Meta.generatedProofExt)
  recorded Cleap.Bridge.E5Registration.e5a.G_legal_all (Cleap.Meta.generatedProofExt)
  recorded Cleap.Bridge.E5Registration.e5a.G_mono_all (Cleap.Meta.generatedProofExt)
  recorded Cleap.Bridge.E5Registration.e5a.G_typed_all (Cleap.Meta.generatedProofExt)
  recorded Cleap.Bridge.E5Registration.e5a.L (Cleap.Meta.generatedExt)
  recorded Cleap.Bridge.E5Registration.e5a.L_aw_all (Cleap.Meta.generatedProofExt)
  recorded Cleap.Bridge.E5Registration.e5a.L_good_all (Cleap.Meta.generatedProofExt)
  recorded Cleap.Bridge.E5Registration.e5a.L_keys_all (Cleap.Meta.generatedProofExt)
  recorded Cleap.Bridge.E5Registration.e5a.L_legal_all (Cleap.Meta.generatedProofExt)
  recorded Cleap.Bridge.E5Registration.e5a.L_mono_all (Cleap.Meta.generatedProofExt)
  recorded Cleap.Bridge.E5Registration.e5a.L_typed_all (Cleap.Meta.generatedProofExt)
  recorded Cleap.Bridge.E5Registration.e5a.ctx (Cleap.Meta.generatedExt)
  recorded Cleap.Bridge.E5Registration.e5a.ctxR (Cleap.Meta.generatedExt)
  recorded Cleap.Bridge.E5Registration.e5a.G.aw (Cleap.Meta.generatedProofExt)
  recorded Cleap.Bridge.E5Registration.e5a.G.good (Cleap.Meta.generatedProofExt)
  recorded Cleap.Bridge.E5Registration.e5a.G.keys (Cleap.Meta.generatedProofExt)
  recorded Cleap.Bridge.E5Registration.e5a.G.legal (Cleap.Meta.generatedProofExt)
  recorded Cleap.Bridge.E5Registration.e5a.G.mono (Cleap.Meta.generatedProofExt)
  recorded Cleap.Bridge.E5Registration.e5a.G.typed (Cleap.Meta.generatedProofExt)
  recorded Cleap.Bridge.E5Registration.e5a.L.aw (Cleap.Meta.generatedProofExt)
  recorded Cleap.Bridge.E5Registration.e5a.L.good (Cleap.Meta.generatedProofExt)
  recorded Cleap.Bridge.E5Registration.e5a.L.keys (Cleap.Meta.generatedProofExt)
  recorded Cleap.Bridge.E5Registration.e5a.L.legal (Cleap.Meta.generatedProofExt)
  recorded Cleap.Bridge.E5Registration.e5a.L.mono (Cleap.Meta.generatedProofExt)
  recorded Cleap.Bridge.E5Registration.e5a.L.typed (Cleap.Meta.generatedProofExt)
  source LogicSkel.Cleap.Bridge.E5Registration.e5a
  auxiliary Cleap.Bridge.E5Registration.e5a.G._sunfold (compilation of Cleap.Bridge.E5Registration.e5a.G)
  auxiliary Cleap.Bridge.E5Registration.e5a.G._unsafe_rec (compilation of Cleap.Bridge.E5Registration.e5a.G)
  auxiliary Cleap.Bridge.E5Registration.e5a.G.eq_1 (equation of Cleap.Bridge.E5Registration.e5a.G)
  auxiliary Cleap.Bridge.E5Registration.e5a.G.eq_2 (equation of Cleap.Bridge.E5Registration.e5a.G)
  auxiliary Cleap.Bridge.E5Registration.e5a.G.eq_3 (equation of Cleap.Bridge.E5Registration.e5a.G)
  auxiliary Cleap.Bridge.E5Registration.e5a.G.eq_4 (equation of Cleap.Bridge.E5Registration.e5a.G)
  auxiliary Cleap.Bridge.E5Registration.e5a.G.eq_5 (equation of Cleap.Bridge.E5Registration.e5a.G)
  auxiliary Cleap.Bridge.E5Registration.e5a.G.eq_6 (equation of Cleap.Bridge.E5Registration.e5a.G)
  auxiliary Cleap.Bridge.E5Registration.e5a.G.eq_7 (equation of Cleap.Bridge.E5Registration.e5a.G)
  auxiliary Cleap.Bridge.E5Registration.e5a.G.eq_def (equation of Cleap.Bridge.E5Registration.e5a.G)
  auxiliary Cleap.Bridge.E5Registration.e5a.G.match_1 (matcher of Cleap.Bridge.E5Registration.e5a.G)
  auxiliary Cleap.Bridge.E5Registration.e5a.L._sunfold (compilation of Cleap.Bridge.E5Registration.e5a.L)
  auxiliary Cleap.Bridge.E5Registration.e5a.L._unsafe_rec (compilation of Cleap.Bridge.E5Registration.e5a.L)
  auxiliary Cleap.Bridge.E5Registration.e5a.L.eq_1 (equation of Cleap.Bridge.E5Registration.e5a.L)
  auxiliary Cleap.Bridge.E5Registration.e5a.L.eq_2 (equation of Cleap.Bridge.E5Registration.e5a.L)
  auxiliary Cleap.Bridge.E5Registration.e5a.L.eq_def (equation of Cleap.Bridge.E5Registration.e5a.L)
  auxiliary Cleap.Bridge.E5Registration.e5a.L.match_1 (matcher of Cleap.Bridge.E5Registration.e5a.L)
  auxiliary Cleap.Bridge.E5Registration.e5a.ctxR.match_1 (matcher of Cleap.Bridge.E5Registration.e5a.ctxR)
  auxiliary LogicSkel.Cleap.Bridge.E5Registration.e5a.match_1 (matcher of LogicSkel.Cleap.Bridge.E5Registration.e5a)
  auxiliary _private.Cleap.Bridge.E5Registration.0.Cleap.Bridge.E5Registration.e5a.G.match_1.eq_1 (matcher of Cleap.Bridge.E5Registration.e5a.G.match_1)
  auxiliary _private.Cleap.Bridge.E5Registration.0.Cleap.Bridge.E5Registration.e5a.G.match_1.eq_2 (matcher of Cleap.Bridge.E5Registration.e5a.G.match_1)
  auxiliary _private.Cleap.Bridge.E5Registration.0.Cleap.Bridge.E5Registration.e5a.G.match_1.eq_3 (matcher of Cleap.Bridge.E5Registration.e5a.G.match_1)
  auxiliary _private.Cleap.Bridge.E5Registration.0.Cleap.Bridge.E5Registration.e5a.G.match_1.eq_4 (matcher of Cleap.Bridge.E5Registration.e5a.G.match_1)
  auxiliary _private.Cleap.Bridge.E5Registration.0.Cleap.Bridge.E5Registration.e5a.G.match_1.eq_5 (matcher of Cleap.Bridge.E5Registration.e5a.G.match_1)
  auxiliary _private.Cleap.Bridge.E5Registration.0.Cleap.Bridge.E5Registration.e5a.G.match_1.eq_6 (matcher of Cleap.Bridge.E5Registration.e5a.G.match_1)
  auxiliary _private.Cleap.Bridge.E5Registration.0.Cleap.Bridge.E5Registration.e5a.G.match_1.eq_7 (matcher of Cleap.Bridge.E5Registration.e5a.G.match_1)
  auxiliary _private.Cleap.Bridge.E5Registration.0.Cleap.Bridge.E5Registration.e5a.G.match_1.splitter (matcher of Cleap.Bridge.E5Registration.e5a.G.match_1)
  auxiliary _private.Cleap.Bridge.E5Registration.0.Cleap.Bridge.E5Registration.e5a.L.match_1.eq_1 (matcher of Cleap.Bridge.E5Registration.e5a.L.match_1)
  auxiliary _private.Cleap.Bridge.E5Registration.0.Cleap.Bridge.E5Registration.e5a.L.match_1.eq_2 (matcher of Cleap.Bridge.E5Registration.e5a.L.match_1)
  auxiliary _private.Cleap.Bridge.E5Registration.0.Cleap.Bridge.E5Registration.e5a.L.match_1.splitter (matcher of Cleap.Bridge.E5Registration.e5a.L.match_1)
-/
#guard_msgs in
#registration_check command Cleap.Meta.elabLogicDef in
@[logic] def e5a (x : N) : N := match x with | .zero => .zero | .succ m => m

def e5aPlain (x : N) : N := match x with | .zero => .zero | .succ m => m
/--
info: registration: the skeleton `LogicSkel.Cleap.Bridge.E5Registration.e5a` equals `Cleap.Bridge.E5Registration.e5aPlain` (type and value)
-/
#guard_msgs in
#registration_same_source LogicSkel.Cleap.Bridge.E5Registration.e5a e5aPlain

/--
info: rollback: command `Cleap.Meta.elabLogicMutual`: the injected kernel failure after its own work left nothing (no declaration, no recovery axiom, no extension entry); the retry under the same names adds 79 declarations
-/
#guard_msgs in
#e8_rollback command Cleap.Meta.elabLogicMutual in
mutual
@[logic] def e5even : N → Bool | .zero => true | .succ m => e5odd m
@[logic] def e5odd : N → Bool | .zero => false | .succ m => e5even m
end

/--
info: registration: command `Cleap.Meta.elabLogicMutual`: recorded 44, types 0, source 2, auxiliaries 33, known 0, remainder 0
  recorded Cleap.Bridge.E5Registration.e5even.G (Cleap.Meta.generatedExt)
  recorded Cleap.Bridge.E5Registration.e5even.G_aw_all (Cleap.Meta.generatedProofExt)
  recorded Cleap.Bridge.E5Registration.e5even.G_good_all (Cleap.Meta.generatedProofExt)
  recorded Cleap.Bridge.E5Registration.e5even.G_keys_all (Cleap.Meta.generatedProofExt)
  recorded Cleap.Bridge.E5Registration.e5even.G_legal_all (Cleap.Meta.generatedProofExt)
  recorded Cleap.Bridge.E5Registration.e5even.G_mono_all (Cleap.Meta.generatedProofExt)
  recorded Cleap.Bridge.E5Registration.e5even.G_typed_all (Cleap.Meta.generatedProofExt)
  recorded Cleap.Bridge.E5Registration.e5even.L (Cleap.Meta.generatedExt)
  recorded Cleap.Bridge.E5Registration.e5even.L_aw_all (Cleap.Meta.generatedProofExt)
  recorded Cleap.Bridge.E5Registration.e5even.L_good_all (Cleap.Meta.generatedProofExt)
  recorded Cleap.Bridge.E5Registration.e5even.L_keys_all (Cleap.Meta.generatedProofExt)
  recorded Cleap.Bridge.E5Registration.e5even.L_legal_all (Cleap.Meta.generatedProofExt)
  recorded Cleap.Bridge.E5Registration.e5even.L_mono_all (Cleap.Meta.generatedProofExt)
  recorded Cleap.Bridge.E5Registration.e5even.L_typed_all (Cleap.Meta.generatedProofExt)
  recorded Cleap.Bridge.E5Registration.e5even.ctx (Cleap.Meta.generatedExt)
  recorded Cleap.Bridge.E5Registration.e5even.ctxR (Cleap.Meta.generatedExt)
  recorded Cleap.Bridge.E5Registration.e5odd.G (Cleap.Meta.generatedExt)
  recorded Cleap.Bridge.E5Registration.e5odd.L (Cleap.Meta.generatedExt)
  recorded Cleap.Bridge.E5Registration.e5odd.ctx (Cleap.Meta.generatedExt)
  recorded Cleap.Bridge.E5Registration.e5odd.ctxR (Cleap.Meta.generatedExt)
  recorded Cleap.Bridge.E5Registration.e5even.G.aw (Cleap.Meta.generatedProofExt)
  recorded Cleap.Bridge.E5Registration.e5even.G.good (Cleap.Meta.generatedProofExt)
  recorded Cleap.Bridge.E5Registration.e5even.G.keys (Cleap.Meta.generatedProofExt)
  recorded Cleap.Bridge.E5Registration.e5even.G.legal (Cleap.Meta.generatedProofExt)
  recorded Cleap.Bridge.E5Registration.e5even.G.mono (Cleap.Meta.generatedProofExt)
  recorded Cleap.Bridge.E5Registration.e5even.G.typed (Cleap.Meta.generatedProofExt)
  recorded Cleap.Bridge.E5Registration.e5even.L.aw (Cleap.Meta.generatedProofExt)
  recorded Cleap.Bridge.E5Registration.e5even.L.good (Cleap.Meta.generatedProofExt)
  recorded Cleap.Bridge.E5Registration.e5even.L.keys (Cleap.Meta.generatedProofExt)
  recorded Cleap.Bridge.E5Registration.e5even.L.legal (Cleap.Meta.generatedProofExt)
  recorded Cleap.Bridge.E5Registration.e5even.L.mono (Cleap.Meta.generatedProofExt)
  recorded Cleap.Bridge.E5Registration.e5even.L.typed (Cleap.Meta.generatedProofExt)
  recorded Cleap.Bridge.E5Registration.e5odd.G.aw (Cleap.Meta.generatedProofExt)
  recorded Cleap.Bridge.E5Registration.e5odd.G.good (Cleap.Meta.generatedProofExt)
  recorded Cleap.Bridge.E5Registration.e5odd.G.keys (Cleap.Meta.generatedProofExt)
  recorded Cleap.Bridge.E5Registration.e5odd.G.legal (Cleap.Meta.generatedProofExt)
  recorded Cleap.Bridge.E5Registration.e5odd.G.mono (Cleap.Meta.generatedProofExt)
  recorded Cleap.Bridge.E5Registration.e5odd.G.typed (Cleap.Meta.generatedProofExt)
  recorded Cleap.Bridge.E5Registration.e5odd.L.aw (Cleap.Meta.generatedProofExt)
  recorded Cleap.Bridge.E5Registration.e5odd.L.good (Cleap.Meta.generatedProofExt)
  recorded Cleap.Bridge.E5Registration.e5odd.L.keys (Cleap.Meta.generatedProofExt)
  recorded Cleap.Bridge.E5Registration.e5odd.L.legal (Cleap.Meta.generatedProofExt)
  recorded Cleap.Bridge.E5Registration.e5odd.L.mono (Cleap.Meta.generatedProofExt)
  recorded Cleap.Bridge.E5Registration.e5odd.L.typed (Cleap.Meta.generatedProofExt)
  source LogicSkel.Cleap.Bridge.E5Registration.e5even
  source LogicSkel.Cleap.Bridge.E5Registration.e5odd
  auxiliary private _simp_<n> (tactic lemma of Cleap.Bridge.E5Registration.e5even.G_good_all)
  auxiliary Cleap.Bridge.E5Registration.e5even.G._sunfold (compilation of Cleap.Bridge.E5Registration.e5even.G)
  auxiliary Cleap.Bridge.E5Registration.e5even.G._unsafe_rec (compilation of Cleap.Bridge.E5Registration.e5even.G)
  auxiliary Cleap.Bridge.E5Registration.e5even.G.eq_1 (equation of Cleap.Bridge.E5Registration.e5even.G)
  auxiliary Cleap.Bridge.E5Registration.e5even.G.eq_2 (equation of Cleap.Bridge.E5Registration.e5even.G)
  auxiliary Cleap.Bridge.E5Registration.e5even.G.eq_3 (equation of Cleap.Bridge.E5Registration.e5even.G)
  auxiliary Cleap.Bridge.E5Registration.e5even.G.eq_4 (equation of Cleap.Bridge.E5Registration.e5even.G)
  auxiliary Cleap.Bridge.E5Registration.e5even.G.eq_5 (equation of Cleap.Bridge.E5Registration.e5even.G)
  auxiliary Cleap.Bridge.E5Registration.e5even.G.eq_6 (equation of Cleap.Bridge.E5Registration.e5even.G)
  auxiliary Cleap.Bridge.E5Registration.e5even.G.eq_7 (equation of Cleap.Bridge.E5Registration.e5even.G)
  auxiliary Cleap.Bridge.E5Registration.e5even.G.eq_def (equation of Cleap.Bridge.E5Registration.e5even.G)
  auxiliary Cleap.Bridge.E5Registration.e5even.L._sunfold (compilation of Cleap.Bridge.E5Registration.e5even.L)
  auxiliary Cleap.Bridge.E5Registration.e5even.L._unsafe_rec (compilation of Cleap.Bridge.E5Registration.e5even.L)
  auxiliary Cleap.Bridge.E5Registration.e5even.L.eq_1 (equation of Cleap.Bridge.E5Registration.e5even.L)
  auxiliary Cleap.Bridge.E5Registration.e5even.L.eq_2 (equation of Cleap.Bridge.E5Registration.e5even.L)
  auxiliary Cleap.Bridge.E5Registration.e5even.L.eq_def (equation of Cleap.Bridge.E5Registration.e5even.L)
  auxiliary Cleap.Bridge.E5Registration.e5odd.G._sunfold (compilation of Cleap.Bridge.E5Registration.e5odd.G)
  auxiliary Cleap.Bridge.E5Registration.e5odd.G._unsafe_rec (compilation of Cleap.Bridge.E5Registration.e5odd.G)
  auxiliary Cleap.Bridge.E5Registration.e5odd.G.eq_1 (equation of Cleap.Bridge.E5Registration.e5odd.G)
  auxiliary Cleap.Bridge.E5Registration.e5odd.G.eq_2 (equation of Cleap.Bridge.E5Registration.e5odd.G)
  auxiliary Cleap.Bridge.E5Registration.e5odd.G.eq_3 (equation of Cleap.Bridge.E5Registration.e5odd.G)
  auxiliary Cleap.Bridge.E5Registration.e5odd.G.eq_4 (equation of Cleap.Bridge.E5Registration.e5odd.G)
  auxiliary Cleap.Bridge.E5Registration.e5odd.G.eq_5 (equation of Cleap.Bridge.E5Registration.e5odd.G)
  auxiliary Cleap.Bridge.E5Registration.e5odd.G.eq_6 (equation of Cleap.Bridge.E5Registration.e5odd.G)
  auxiliary Cleap.Bridge.E5Registration.e5odd.G.eq_7 (equation of Cleap.Bridge.E5Registration.e5odd.G)
  auxiliary Cleap.Bridge.E5Registration.e5odd.G.eq_def (equation of Cleap.Bridge.E5Registration.e5odd.G)
  auxiliary Cleap.Bridge.E5Registration.e5odd.L._sunfold (compilation of Cleap.Bridge.E5Registration.e5odd.L)
  auxiliary Cleap.Bridge.E5Registration.e5odd.L._unsafe_rec (compilation of Cleap.Bridge.E5Registration.e5odd.L)
  auxiliary Cleap.Bridge.E5Registration.e5odd.L.eq_1 (equation of Cleap.Bridge.E5Registration.e5odd.L)
  auxiliary Cleap.Bridge.E5Registration.e5odd.L.eq_2 (equation of Cleap.Bridge.E5Registration.e5odd.L)
  auxiliary Cleap.Bridge.E5Registration.e5odd.L.eq_def (equation of Cleap.Bridge.E5Registration.e5odd.L)
  auxiliary LogicSkel.Cleap.Bridge.E5Registration.e5even._sunfold (compilation of LogicSkel.Cleap.Bridge.E5Registration.e5even)
  auxiliary LogicSkel.Cleap.Bridge.E5Registration.e5odd._sunfold (compilation of LogicSkel.Cleap.Bridge.E5Registration.e5odd)
-/
#guard_msgs in
#registration_check command Cleap.Meta.elabLogicMutual in
mutual
@[logic] def e5even : N → Bool | .zero => true | .succ m => e5odd m
@[logic] def e5odd : N → Bool | .zero => false | .succ m => e5even m
end

-- Both skeletons are the user's bodies, compared with the plain mutual definitions together.
mutual
def e5evenPlain : N → Bool | .zero => true | .succ m => e5oddPlain m
def e5oddPlain : N → Bool | .zero => false | .succ m => e5evenPlain m
end
/--
info: registration: the skeleton `LogicSkel.Cleap.Bridge.E5Registration.e5even` equals `Cleap.Bridge.E5Registration.e5evenPlain` (type and value)
---
info: registration: the skeleton `LogicSkel.Cleap.Bridge.E5Registration.e5odd` equals `Cleap.Bridge.E5Registration.e5oddPlain` (type and value)
-/
#guard_msgs in
#registration_same_source LogicSkel.Cleap.Bridge.E5Registration.e5even e5evenPlain,
  LogicSkel.Cleap.Bridge.E5Registration.e5odd e5oddPlain

def e5addR : N → N → N
  | .zero, y => y
  | .succ x, y => .succ (e5addR x y)

/--
info: registration: attribute `logic_rigid`: recorded 0, types 0, source 0, auxiliaries 0, known 0, remainder 0
-/
#guard_msgs in
#registration_check attribute logic_rigid in
attribute [logic_rigid] e5addR

def e5pred : N → N
  | .zero => .zero
  | .succ m => m

/--
info: rollback: attribute `logic_narrowing`: the injected kernel failure after its own work left nothing (no declaration, no recovery axiom, no extension entry); the retry under the same names adds 43 declarations
-/
#guard_msgs in
#e8_rollback attribute logic_narrowing in
attribute [logic_narrowing] e5pred

/--
info: registration: attribute `logic_narrowing`: recorded 28, types 0, source 0, auxiliaries 15, known 0, remainder 0
  recorded Cleap.Bridge.E5Registration.e5pred.G (Cleap.Meta.generatedExt)
  recorded Cleap.Bridge.E5Registration.e5pred.G_aw_all (Cleap.Meta.generatedProofExt)
  recorded Cleap.Bridge.E5Registration.e5pred.G_good_all (Cleap.Meta.generatedProofExt)
  recorded Cleap.Bridge.E5Registration.e5pred.G_keys_all (Cleap.Meta.generatedProofExt)
  recorded Cleap.Bridge.E5Registration.e5pred.G_legal_all (Cleap.Meta.generatedProofExt)
  recorded Cleap.Bridge.E5Registration.e5pred.G_mono_all (Cleap.Meta.generatedProofExt)
  recorded Cleap.Bridge.E5Registration.e5pred.G_typed_all (Cleap.Meta.generatedProofExt)
  recorded Cleap.Bridge.E5Registration.e5pred.L (Cleap.Meta.generatedExt)
  recorded Cleap.Bridge.E5Registration.e5pred.L_aw_all (Cleap.Meta.generatedProofExt)
  recorded Cleap.Bridge.E5Registration.e5pred.L_good_all (Cleap.Meta.generatedProofExt)
  recorded Cleap.Bridge.E5Registration.e5pred.L_keys_all (Cleap.Meta.generatedProofExt)
  recorded Cleap.Bridge.E5Registration.e5pred.L_legal_all (Cleap.Meta.generatedProofExt)
  recorded Cleap.Bridge.E5Registration.e5pred.L_mono_all (Cleap.Meta.generatedProofExt)
  recorded Cleap.Bridge.E5Registration.e5pred.L_typed_all (Cleap.Meta.generatedProofExt)
  recorded Cleap.Bridge.E5Registration.e5pred.ctx (Cleap.Meta.generatedExt)
  recorded Cleap.Bridge.E5Registration.e5pred.ctxR (Cleap.Meta.generatedExt)
  recorded Cleap.Bridge.E5Registration.e5pred.G.aw (Cleap.Meta.generatedProofExt)
  recorded Cleap.Bridge.E5Registration.e5pred.G.good (Cleap.Meta.generatedProofExt)
  recorded Cleap.Bridge.E5Registration.e5pred.G.keys (Cleap.Meta.generatedProofExt)
  recorded Cleap.Bridge.E5Registration.e5pred.G.legal (Cleap.Meta.generatedProofExt)
  recorded Cleap.Bridge.E5Registration.e5pred.G.mono (Cleap.Meta.generatedProofExt)
  recorded Cleap.Bridge.E5Registration.e5pred.G.typed (Cleap.Meta.generatedProofExt)
  recorded Cleap.Bridge.E5Registration.e5pred.L.aw (Cleap.Meta.generatedProofExt)
  recorded Cleap.Bridge.E5Registration.e5pred.L.good (Cleap.Meta.generatedProofExt)
  recorded Cleap.Bridge.E5Registration.e5pred.L.keys (Cleap.Meta.generatedProofExt)
  recorded Cleap.Bridge.E5Registration.e5pred.L.legal (Cleap.Meta.generatedProofExt)
  recorded Cleap.Bridge.E5Registration.e5pred.L.mono (Cleap.Meta.generatedProofExt)
  recorded Cleap.Bridge.E5Registration.e5pred.L.typed (Cleap.Meta.generatedProofExt)
  auxiliary Cleap.Bridge.E5Registration.e5pred.G._sunfold (compilation of Cleap.Bridge.E5Registration.e5pred.G)
  auxiliary Cleap.Bridge.E5Registration.e5pred.G._unsafe_rec (compilation of Cleap.Bridge.E5Registration.e5pred.G)
  auxiliary Cleap.Bridge.E5Registration.e5pred.G.eq_1 (equation of Cleap.Bridge.E5Registration.e5pred.G)
  auxiliary Cleap.Bridge.E5Registration.e5pred.G.eq_2 (equation of Cleap.Bridge.E5Registration.e5pred.G)
  auxiliary Cleap.Bridge.E5Registration.e5pred.G.eq_3 (equation of Cleap.Bridge.E5Registration.e5pred.G)
  auxiliary Cleap.Bridge.E5Registration.e5pred.G.eq_4 (equation of Cleap.Bridge.E5Registration.e5pred.G)
  auxiliary Cleap.Bridge.E5Registration.e5pred.G.eq_5 (equation of Cleap.Bridge.E5Registration.e5pred.G)
  auxiliary Cleap.Bridge.E5Registration.e5pred.G.eq_6 (equation of Cleap.Bridge.E5Registration.e5pred.G)
  auxiliary Cleap.Bridge.E5Registration.e5pred.G.eq_7 (equation of Cleap.Bridge.E5Registration.e5pred.G)
  auxiliary Cleap.Bridge.E5Registration.e5pred.G.eq_def (equation of Cleap.Bridge.E5Registration.e5pred.G)
  auxiliary Cleap.Bridge.E5Registration.e5pred.L._sunfold (compilation of Cleap.Bridge.E5Registration.e5pred.L)
  auxiliary Cleap.Bridge.E5Registration.e5pred.L._unsafe_rec (compilation of Cleap.Bridge.E5Registration.e5pred.L)
  auxiliary Cleap.Bridge.E5Registration.e5pred.L.eq_1 (equation of Cleap.Bridge.E5Registration.e5pred.L)
  auxiliary Cleap.Bridge.E5Registration.e5pred.L.eq_2 (equation of Cleap.Bridge.E5Registration.e5pred.L)
  auxiliary Cleap.Bridge.E5Registration.e5pred.L.eq_def (equation of Cleap.Bridge.E5Registration.e5pred.L)
-/
#guard_msgs in
#registration_check attribute logic_narrowing in
attribute [logic_narrowing] e5pred

/--
info: Cleap.Bridge.E5Registration.e5q: tier 1 (narrowing)
---
info: registration: command `Cleap.Meta.elabLogicTier`: recorded 0, types 0, source 0, auxiliaries 0, known 0, remainder 0
-/
#guard_msgs in
#registration_check command Cleap.Meta.elabLogicTier in
#logic_tier e5q

/--
info: e5q := let x := free; x + 1
---
info: registration: command `Cleap.Bridge.Printer.elabLogicPrint`: recorded 0, types 0, source 0, auxiliaries 0, known 0, remainder 0
-/
#guard_msgs in
#registration_check command Cleap.Bridge.Printer.elabLogicPrint in
#logic_print e5q

/--
info: Cleap.Bridge.E5Registration.e5q.L is monotone: Cleap.Bridge.E5Registration.e5q.L.mono
---
info: registration: command `Cleap.Meta.«_aux_Cleap_Meta_Evidence___elabRules_Cleap_Meta_command#logic_evidence__1»`: recorded 0, types 0, source 0, auxiliaries 0, known 0, remainder 0
-/
#guard_msgs in
#registration_check command Cleap.Meta.«_aux_Cleap_Meta_Evidence___elabRules_Cleap_Meta_command#logic_evidence__1» in
#logic_evidence e5q.L

/--
info: e5q: bounded: e5q.alts
---
info: registration: command `Cleap.Meta.elabLogicAlts`: recorded 0, types 0, source 0, auxiliaries 0, known 0, remainder 0
-/
#guard_msgs in
#registration_check command Cleap.Meta.elabLogicAlts in
#logic_alts e5q

/--
info: e5q: keys: e5q.L.keys; key consistency: e5q.keyCons
---
info: registration: command `Cleap.Meta.elabLogicKeys`: recorded 0, types 0, source 0, auxiliaries 0, known 0, remainder 0
-/
#guard_msgs in
#registration_check command Cleap.Meta.elabLogicKeys in
#logic_keys e5q

-- Step P15.1: the keys inventory reports and declares nothing. Step P17.3: its `local` form, this
-- module's own facts, the lines of its pin file; no totals (no whole-tree fact is pinned).
/--
info: local facts of keys at E5, module Cleap.Bridge.E5Registration: none
---
info: registration: command `Cleap.Meta.elabLogicKeysInventory`: recorded 0, types 0, source 0, auxiliaries 0, known 0, remainder 0
-/
#guard_msgs in
#registration_check command Cleap.Meta.elabLogicKeysInventory in
#logic_keys_inventory "E5" local

/--
info: e5q: legal: e5q.legal
---
info: registration: command `Cleap.Meta.elabLogicLegal`: recorded 0, types 0, source 0, auxiliaries 0, known 0, remainder 0
-/
#guard_msgs in
#registration_check command Cleap.Meta.elabLogicLegal in
#logic_legal e5q

/--
info: e5q: typed: e5q.typed; conserving: e5q.wellTyped_iff_raw
---
info: registration: command `Cleap.Meta.elabLogicTyping`: recorded 0, types 0, source 0, auxiliaries 0, known 0, remainder 0
-/
#guard_msgs in
#registration_check command Cleap.Meta.elabLogicTyping in
#logic_typing e5q

/-! ## The pairing and the claims -/

/--
info: #logic_pairing? Cleap.Bridge.E5Registration.e5q:
  soundness (snd): available
  completeness (cmpF): available
---
info: registration: command `Cleap.Meta.PairGen.elabLogicPairingQ`: recorded 0, types 0, source 0, auxiliaries 0, known 0, remainder 0
-/
#guard_msgs in
#registration_check command Cleap.Meta.PairGen.elabLogicPairingQ in
#logic_pairing? e5q

/--
info: rollback: command `Cleap.Meta.PairGen.elabLogicPairing`: the injected kernel failure after its own work left nothing (no declaration, no recovery axiom, no extension entry); the retry under the same names adds 4 declarations
-/
#guard_msgs in
#e8_rollback command Cleap.Meta.PairGen.elabLogicPairing in
#logic_pairing e5q

/--
info: Cleap.Bridge.E5Registration.e5q.cmpF: 7 rule applications: Cleap.Bridge.PairGenRules.CmpF.letC ×1, Cleap.Bridge.PairCompleteF.Cmp.toF ×2, Cleap.Bridge.PairComplete.Cmp.free ×1, Cleap.Bridge.PairComplete.Supp.hole ×1, Cleap.Bridge.PairRecGen.CmpF.succ ×1, Cleap.Bridge.PairComplete.Cmp.var ×1
Cleap.Bridge.E5Registration.e5q.snd: 4 rule applications: Cleap.Bridge.PairSound.Snd.let_ ×1, Cleap.Bridge.PairSound.Snd.free ×1, Cleap.Bridge.PairSound.Snd.succ ×1, Cleap.Bridge.PairSound.Snd.var ×1
reference forms: []
---
info: registration: command `Cleap.Meta.PairGen.elabLogicPairing`: recorded 4, types 0, source 0, auxiliaries 0, known 0, remainder 0
  recorded Cleap.Bridge.E5Registration.e5q.T (Cleap.Meta.generatedExt)
  recorded Cleap.Bridge.E5Registration.e5q.cmpF (Cleap.Meta.generatedProofExt)
  recorded Cleap.Bridge.E5Registration.e5q.snd (Cleap.Meta.generatedProofExt)
  recorded Cleap.Bridge.E5Registration.e5q.toRef_eq (Cleap.Meta.generatedProofExt)
-/
#guard_msgs in
#registration_check command Cleap.Meta.PairGen.elabLogicPairing in
#logic_pairing e5q

@[logic] def e5s : N := let x : N := free; N.succ (N.succ x)

-- Step E8 (T1): `#logic_target` and `#logic_pairing_cmpF` on a query with no target yet; the retry
-- is a dry run, so `#logic_pairing_snd e5s` below still emits the target.
/--
info: rollback: command `Cleap.Meta.PairGen.«_aux_Cleap_Meta_PairTarget___elabRules_Cleap_Meta_PairGen_command#logic_target__1»`: the injected kernel failure after its own work left nothing (no declaration, no recovery axiom, no extension entry); the retry under the same names adds 2 declarations
-/
#guard_msgs in
#e8_rollback command Cleap.Meta.PairGen.«_aux_Cleap_Meta_PairTarget___elabRules_Cleap_Meta_PairGen_command#logic_target__1» in
#logic_target e5s

/--
info: rollback: command `Cleap.Meta.PairGen.elabLogicPairingCmpF`: the injected kernel failure after its own work left nothing (no declaration, no recovery axiom, no extension entry); the retry under the same names adds 3 declarations
-/
#guard_msgs in
#e8_rollback command Cleap.Meta.PairGen.elabLogicPairingCmpF in
#logic_pairing_cmpF e5s

/--
info: rollback: command `Cleap.Meta.PairGen.elabLogicPairingSnd`: the injected kernel failure after its own work left nothing (no declaration, no recovery axiom, no extension entry); the retry under the same names adds 3 declarations
-/
#guard_msgs in
#e8_rollback command Cleap.Meta.PairGen.elabLogicPairingSnd in
#logic_pairing_snd e5s

/--
info: Cleap.Bridge.E5Registration.e5s.snd: 5 rule applications: Cleap.Bridge.PairSound.Snd.let_ ×1, Cleap.Bridge.PairSound.Snd.free ×1, Cleap.Bridge.PairSound.Snd.succ ×2, Cleap.Bridge.PairSound.Snd.var ×1
reference forms: []
---
info: registration: command `Cleap.Meta.PairGen.elabLogicPairingSnd`: recorded 3, types 0, source 0, auxiliaries 0, known 0, remainder 0
  recorded Cleap.Bridge.E5Registration.e5s.T (Cleap.Meta.generatedExt)
  recorded Cleap.Bridge.E5Registration.e5s.snd (Cleap.Meta.generatedProofExt)
  recorded Cleap.Bridge.E5Registration.e5s.toRef_eq (Cleap.Meta.generatedProofExt)
-/
#guard_msgs in
#registration_check command Cleap.Meta.PairGen.elabLogicPairingSnd in
#logic_pairing_snd e5s

/--
info: Cleap.Bridge.E5Registration.e5s.cmpF: 8 rule applications: Cleap.Bridge.PairGenRules.CmpF.letC ×1, Cleap.Bridge.PairCompleteF.Cmp.toF ×2, Cleap.Bridge.PairComplete.Cmp.free ×1, Cleap.Bridge.PairComplete.Supp.hole ×1, Cleap.Bridge.PairRecGen.CmpF.succ ×2, Cleap.Bridge.PairComplete.Cmp.var ×1
reference forms: []
---
info: registration: command `Cleap.Meta.PairGen.elabLogicPairingCmpF`: recorded 1, types 0, source 0, auxiliaries 0, known 0, remainder 0
  recorded Cleap.Bridge.E5Registration.e5s.cmpF (Cleap.Meta.generatedProofExt)
-/
#guard_msgs in
#registration_check command Cleap.Meta.PairGen.elabLogicPairingCmpF in
#logic_pairing_cmpF e5s

/--
info: Cleap.Bridge.E5Registration.e5q.T, Cleap.Bridge.E5Registration.e5q.toRef_eq; callees: []
---
info: registration: command `Cleap.Meta.PairGen.«_aux_Cleap_Meta_PairTarget___elabRules_Cleap_Meta_PairGen_command#logic_target__1»`: recorded 0, types 0, source 0, auxiliaries 0, known 0, remainder 0
-/
#guard_msgs in
#registration_check command Cleap.Meta.PairGen.«_aux_Cleap_Meta_PairTarget___elabRules_Cleap_Meta_PairGen_command#logic_target__1» in
#logic_target e5q

/-- An allocating recursion (step V10's `addTwo`, renamed): both branches read one recursive
result. -/
@[logic] def e5addTwo : N → N → N
  | .zero, y => y
  | .succ x, y =>
    let r := e5addTwo x y
    N.succ r <|> N.succ (N.succ r)

-- `#logic_rec_supply` (step V10): its equation with the model is a recorded generated proof.
-- Step E9 (doc/TASK-E9.md W1, criterion 1): a generator that emits one declaration owes a rollback check too.
/--
info: rollback: command `Cleap.Meta.PairGen.«_aux_Cleap_Meta_PairTarget___elabRules_Cleap_Meta_PairGen_command#logic_rec_supply__1»`: the injected kernel failure after its own work left nothing (no declaration, no recovery axiom, no extension entry); the retry under the same names adds 1 declarations
-/
#guard_msgs in
#e8_rollback command Cleap.Meta.PairGen.«_aux_Cleap_Meta_PairTarget___elabRules_Cleap_Meta_PairGen_command#logic_rec_supply__1» in
#logic_rec_supply e5addTwo

/--
info: Cleap.Bridge.E5Registration.e5addTwo.toRef_recS
---
info: registration: command `Cleap.Meta.PairGen.«_aux_Cleap_Meta_PairTarget___elabRules_Cleap_Meta_PairGen_command#logic_rec_supply__1»`: recorded 1, types 0, source 0, auxiliaries 0, known 0, remainder 0
  recorded Cleap.Bridge.E5Registration.e5addTwo.toRef_recS (Cleap.Meta.generatedProofExt)
-/
#guard_msgs in
#registration_check command Cleap.Meta.PairGen.«_aux_Cleap_Meta_PairTarget___elabRules_Cleap_Meta_PairGen_command#logic_rec_supply__1» in
#logic_rec_supply e5addTwo

-- `#logic_summary` (step V16.3): the lifter's records of `e5addTwo`, as recorded generated data.
/--
info: rollback: command `Cleap.Meta.PairGen.elabLogicSummary`: the injected kernel failure after its own work left nothing (no declaration, no recovery axiom, no extension entry); the retry under the same names adds 2 declarations
-/
#guard_msgs in
#e8_rollback command Cleap.Meta.PairGen.elabLogicSummary in
#logic_summary e5addTwo

/--
info: [Cleap.Bridge.E5Registration.e5addTwo.summary, Cleap.Bridge.E5Registration.e5addTwo.origins]
---
info: registration: command `Cleap.Meta.PairGen.elabLogicSummary`: recorded 2, types 0, source 0, auxiliaries 0, known 0, remainder 0
  recorded Cleap.Bridge.E5Registration.e5addTwo.origins (Cleap.Meta.generatedExt)
  recorded Cleap.Bridge.E5Registration.e5addTwo.summary (Cleap.Meta.generatedExt)
-/
#guard_msgs in
#registration_check command Cleap.Meta.PairGen.elabLogicSummary in
#logic_summary e5addTwo

-- `#logic_summary` on a lift with a lifted lambda (step V17.3): the lambda's supply mode is a
-- recorded generated declaration too.
/-- A higher-order function: two applications of its parameter. -/
@[logic] def e5twice (f : N → N) (x : N) : N := f (f x)

/-- A lifted lambda drawing a choice, handed to `e5twice`. -/
@[logic] def e5useTwice (x : N) : N := e5twice (fun y => N.succ y <|> N.zero) x

/--
info: rollback: command `Cleap.Meta.PairGen.elabLogicSummary`: the injected kernel failure after its own work left nothing (no declaration, no recovery axiom, no extension entry); the retry under the same names adds 6 declarations
-/
#guard_msgs in
#e8_rollback command Cleap.Meta.PairGen.elabLogicSummary in
#logic_summary e5useTwice

/--
info: [Cleap.Bridge.E5Registration.e5useTwice.summary,
 Cleap.Bridge.E5Registration.e5useTwice.origins,
 Cleap.Bridge.E5Registration.e5useTwice.lam0.summary,
 Cleap.Bridge.E5Registration.e5useTwice.lam0.origins,
 Cleap.Bridge.E5Registration.e5useTwice.lam0.supply,
 Cleap.Bridge.E5Registration.e5useTwice.lam0.fn]
---
info: registration: command `Cleap.Meta.PairGen.elabLogicSummary`: recorded 6, types 0, source 0, auxiliaries 0, known 0, remainder 0
  recorded Cleap.Bridge.E5Registration.e5useTwice.origins (Cleap.Meta.generatedExt)
  recorded Cleap.Bridge.E5Registration.e5useTwice.summary (Cleap.Meta.generatedExt)
  recorded Cleap.Bridge.E5Registration.e5useTwice.lam0.fn (Cleap.Meta.generatedExt)
  recorded Cleap.Bridge.E5Registration.e5useTwice.lam0.origins (Cleap.Meta.generatedExt)
  recorded Cleap.Bridge.E5Registration.e5useTwice.lam0.summary (Cleap.Meta.generatedExt)
  recorded Cleap.Bridge.E5Registration.e5useTwice.lam0.supply (Cleap.Meta.generatedExt)
-/
#guard_msgs in
#registration_check command Cleap.Meta.PairGen.elabLogicSummary in
#logic_summary e5useTwice

/--
info: rollback: command `Cleap.Meta.PairGen.elabLogicDeriveClaims`: the injected kernel failure after its own work left nothing (no declaration, no recovery axiom, no extension entry); the retry under the same names adds 5 declarations
-/
#guard_msgs in
#e8_rollback command Cleap.Meta.PairGen.elabLogicDeriveClaims in
#logic_derive_claims e5q

/--
info: #logic_derive_claims Cleap.Bridge.E5Registration.e5q at Cleap.Bridge.defaultSchedule:
  Cleap.Bridge.E5Registration.e5q.certified: added, registered as `certified`
  Cleap.Bridge.E5Registration.e5q.sound: added, registered as `sound`
  Cleap.Bridge.E5Registration.e5q.covered: added, registered as `covered`
  Cleap.Bridge.E5Registration.e5q.correct: added
---
info: registration: command `Cleap.Meta.PairGen.elabLogicDeriveClaims`: recorded 5, types 0, source 0, auxiliaries 0, known 0, remainder 0
  recorded Cleap.Bridge.E5Registration.e5q.certified (Cleap.Meta.generatedProofExt)
  recorded Cleap.Bridge.E5Registration.e5q.correct (Cleap.Meta.generatedProofExt)
  recorded Cleap.Bridge.E5Registration.e5q.covered (Cleap.Meta.generatedProofExt)
  recorded Cleap.Bridge.E5Registration.e5q.natOnly (Cleap.Meta.generatedProofExt)
  recorded Cleap.Bridge.E5Registration.e5q.sound (Cleap.Meta.generatedProofExt)
-/
#guard_msgs in
#registration_check command Cleap.Meta.PairGen.elabLogicDeriveClaims in
#logic_derive_claims e5q

/-- The query of the graph requests' fixtures (step G2): no closed pairing, so the closed halves
are derived from the open ones and recorded by the graph requests. -/
@[logic] def e5g : N := let x : N := free; N.succ x

/--
info: rollback: command `Cleap.Bridge.GraphGenPair.elabLogicGraph`: the injected kernel failure after its own work left nothing (no declaration, no recovery axiom, no extension entry); the retry under the same names adds 12 declarations
-/
#guard_msgs in
#e8_rollback command Cleap.Bridge.GraphGenPair.elabLogicGraph in
#logic_graph e5g public x

/--
info: #logic_graph Cleap.Bridge.E5Registration.e5g: 1 public binder(s), in source order (the order of the public environment):
  x: leading unknown 0, root [0]
private leading unknowns: []
names: read off the binders of `LogicSkel.Cleap.Bridge.E5Registration.e5g`, as the elaborator recorded them; positions and roots are checked by the kernel (`Cleap.Bridge.E5Registration.e5g.opened`, `Cleap.Bridge.E5Registration.e5g.pubsTyped`)
e5g.graph_iff: at the input x, the result v is in the graph exactly when v = Source.Val.ofNat (x + 1)
added: [Cleap.Bridge.E5Registration.e5g.pubs,
 Cleap.Bridge.E5Registration.e5g.sel,
 Cleap.Bridge.E5Registration.e5g.body,
 Cleap.Bridge.E5Registration.e5g.opened,
 Cleap.Bridge.E5Registration.e5g.graph,
 Cleap.Bridge.E5Registration.e5g.pubsTyped,
 Cleap.Bridge.E5Registration.e5g.pubsNodup,
 Cleap.Bridge.E5Registration.e5g.pub,
 Cleap.Bridge.E5Registration.e5g.pubTyped,
 Cleap.Bridge.E5Registration.e5g.graph_iff]
---
info: registration: command `Cleap.Bridge.GraphGenPair.elabLogicGraph`: recorded 12, types 0, source 0, auxiliaries 0, known 0, remainder 0
  recorded Cleap.Bridge.E5Registration.e5g.T (Cleap.Meta.generatedExt)
  recorded Cleap.Bridge.E5Registration.e5g.body (Cleap.Meta.generatedExt)
  recorded Cleap.Bridge.E5Registration.e5g.graph (Cleap.Meta.generatedExt)
  recorded Cleap.Bridge.E5Registration.e5g.graph_iff (Cleap.Meta.generatedProofExt)
  recorded Cleap.Bridge.E5Registration.e5g.opened (Cleap.Meta.generatedProofExt)
  recorded Cleap.Bridge.E5Registration.e5g.pub (Cleap.Meta.generatedExt)
  recorded Cleap.Bridge.E5Registration.e5g.pubTyped (Cleap.Meta.generatedProofExt)
  recorded Cleap.Bridge.E5Registration.e5g.pubs (Cleap.Meta.generatedExt)
  recorded Cleap.Bridge.E5Registration.e5g.pubsNodup (Cleap.Meta.generatedProofExt)
  recorded Cleap.Bridge.E5Registration.e5g.pubsTyped (Cleap.Meta.generatedProofExt)
  recorded Cleap.Bridge.E5Registration.e5g.sel (Cleap.Meta.generatedExt)
  recorded Cleap.Bridge.E5Registration.e5g.toRef_eq (Cleap.Meta.generatedProofExt)
-/
#guard_msgs in
#registration_check command Cleap.Bridge.GraphGenPair.elabLogicGraph in
#logic_graph e5g public x

/--
info: rollback: command `Cleap.Bridge.GraphGenPair.elabLogicGraphSound`: the injected kernel failure after its own work left nothing (no declaration, no recovery axiom, no extension entry); the retry under the same names adds 5 declarations
-/
#guard_msgs in
#e8_rollback command Cleap.Bridge.GraphGenPair.elabLogicGraphSound in
#logic_graph_sound e5g

/--
info: #logic_graph_sound Cleap.Bridge.E5Registration.e5g: public roots [[0]]
Cleap.Bridge.E5Registration.e5g.sndAt: 2 rule applications: Cleap.Bridge.PairSound.Snd.succ ×1, Cleap.Bridge.PairSound.Snd.var ×1
Cleap.Bridge.E5Registration.e5g.snd: derived from Cleap.Bridge.E5Registration.e5g.sndAt by the `let` rule (snd_of_openN)
added: [Cleap.Bridge.E5Registration.e5g.sndAt,
 Cleap.Bridge.E5Registration.e5g.graphSound,
 Cleap.Bridge.E5Registration.e5g.soundAt,
 Cleap.Bridge.E5Registration.e5g.snd,
 Cleap.Bridge.E5Registration.e5g.soundAtRead]
---
info: registration: command `Cleap.Bridge.GraphGenPair.elabLogicGraphSound`: recorded 5, types 0, source 0, auxiliaries 0, known 0, remainder 0
  recorded Cleap.Bridge.E5Registration.e5g.graphSound (Cleap.Meta.generatedProofExt)
  recorded Cleap.Bridge.E5Registration.e5g.snd (Cleap.Meta.generatedProofExt)
  recorded Cleap.Bridge.E5Registration.e5g.sndAt (Cleap.Meta.generatedProofExt)
  recorded Cleap.Bridge.E5Registration.e5g.soundAt (Cleap.Meta.generatedProofExt)
  recorded Cleap.Bridge.E5Registration.e5g.soundAtRead (Cleap.Meta.generatedProofExt)
-/
#guard_msgs in
#registration_check command Cleap.Bridge.GraphGenPair.elabLogicGraphSound in
#logic_graph_sound e5g

/--
info: rollback: command `Cleap.Bridge.GraphGenPair.elabLogicGraphCovers`: the injected kernel failure after its own work left nothing (no declaration, no recovery axiom, no extension entry); the retry under the same names adds 5 declarations
-/
#guard_msgs in
#e8_rollback command Cleap.Bridge.GraphGenPair.elabLogicGraphCovers in
#logic_graph_covers e5g

/--
info: #logic_graph_covers Cleap.Bridge.E5Registration.e5g at Cleap.Bridge.defaultSchedule: public roots [[0]]
route: resource growth and the solver's progress along a leaf
Cleap.Bridge.E5Registration.e5g.cmpAt: 3 rule applications: Cleap.Bridge.PairRecGen.CmpF.succ ×1, Cleap.Bridge.PairCompleteF.Cmp.toF ×1, Cleap.Bridge.PairComplete.Cmp.var ×1
Cleap.Bridge.E5Registration.e5g.cmpF: derived from Cleap.Bridge.E5Registration.e5g.cmpAt by the `let` rule (cmpF_of_openN; each public value completed at its own root)
added: [Cleap.Bridge.E5Registration.e5g.cmpAt,
 Cleap.Bridge.E5Registration.e5g.cmpF,
 Cleap.Bridge.E5Registration.e5g.graphCovers,
 Cleap.Bridge.E5Registration.e5g.coversAt,
 Cleap.Bridge.E5Registration.e5g.coversAtRead]
---
info: registration: command `Cleap.Bridge.GraphGenPair.elabLogicGraphCovers`: recorded 5, types 0, source 0, auxiliaries 0, known 0, remainder 0
  recorded Cleap.Bridge.E5Registration.e5g.cmpAt (Cleap.Meta.generatedProofExt)
  recorded Cleap.Bridge.E5Registration.e5g.cmpF (Cleap.Meta.generatedProofExt)
  recorded Cleap.Bridge.E5Registration.e5g.coversAt (Cleap.Meta.generatedProofExt)
  recorded Cleap.Bridge.E5Registration.e5g.coversAtRead (Cleap.Meta.generatedProofExt)
  recorded Cleap.Bridge.E5Registration.e5g.graphCovers (Cleap.Meta.generatedProofExt)
-/
#guard_msgs in
#registration_check command Cleap.Bridge.GraphGenPair.elabLogicGraphCovers in
#logic_graph_covers e5g

set_option linter.unusedVariables false in
/-- The query of the graph requests' second fixtures (step G3): two public inputs, one unread
(its root from allocation), no atom. -/
@[logic] def e5g2 : N := let x : N := free; let y : N := free; N.succ y

/-- The default schedule with only resource growth registered: coverage through `noAtom` (G3.5). -/
def e5NoLeaf : KicsLean.ISchedule :=
  ⟨fun j => Cleap.Bridge.defaultSchedule.stage j, Cleap.Bridge.defaultSchedule.solver⟩

@[logic_schedule_fact]
theorem e5NoLeaf_resource : Cleap.Bridge.ResourceProgress e5NoLeaf :=
  Cleap.Bridge.defaultSchedule_resource

/--
info: #logic_graph Cleap.Bridge.E5Registration.e5g2: 2 public binder(s), in source order (the order of the public environment):
  x: leading unknown 0, root [0] (not read by the program: an unconstrained input; root from allocation)
  y: leading unknown 1, root [1]
private leading unknowns: []
names: read off the binders of `LogicSkel.Cleap.Bridge.E5Registration.e5g2`, as the elaborator recorded them; positions and roots are checked by the kernel (`Cleap.Bridge.E5Registration.e5g2.opened`, `Cleap.Bridge.E5Registration.e5g2.pubsTyped`)
e5g2.graph_iff: at the input x, y, the result v is in the graph exactly when v = Source.Val.ofNat (y + 1)
added: [Cleap.Bridge.E5Registration.e5g2.pubs,
 Cleap.Bridge.E5Registration.e5g2.sel,
 Cleap.Bridge.E5Registration.e5g2.body,
 Cleap.Bridge.E5Registration.e5g2.opened,
 Cleap.Bridge.E5Registration.e5g2.graph,
 Cleap.Bridge.E5Registration.e5g2.pubsTyped,
 Cleap.Bridge.E5Registration.e5g2.pubsNodup,
 Cleap.Bridge.E5Registration.e5g2.graph_iff]
---
info: registration: command `Cleap.Bridge.GraphGenPair.elabLogicGraph`: recorded 10, types 0, source 0, auxiliaries 0, known 0, remainder 0
  recorded Cleap.Bridge.E5Registration.e5g2.T (Cleap.Meta.generatedExt)
  recorded Cleap.Bridge.E5Registration.e5g2.body (Cleap.Meta.generatedExt)
  recorded Cleap.Bridge.E5Registration.e5g2.graph (Cleap.Meta.generatedExt)
  recorded Cleap.Bridge.E5Registration.e5g2.graph_iff (Cleap.Meta.generatedProofExt)
  recorded Cleap.Bridge.E5Registration.e5g2.opened (Cleap.Meta.generatedProofExt)
  recorded Cleap.Bridge.E5Registration.e5g2.pubs (Cleap.Meta.generatedExt)
  recorded Cleap.Bridge.E5Registration.e5g2.pubsNodup (Cleap.Meta.generatedProofExt)
  recorded Cleap.Bridge.E5Registration.e5g2.pubsTyped (Cleap.Meta.generatedProofExt)
  recorded Cleap.Bridge.E5Registration.e5g2.sel (Cleap.Meta.generatedExt)
  recorded Cleap.Bridge.E5Registration.e5g2.toRef_eq (Cleap.Meta.generatedProofExt)
-/
#guard_msgs in
#registration_check command Cleap.Bridge.GraphGenPair.elabLogicGraph in
#logic_graph e5g2 public x y

/--
info: #logic_graph_sound Cleap.Bridge.E5Registration.e5g2: public roots [[0], [1]]
Cleap.Bridge.E5Registration.e5g2.sndAt: 2 rule applications: Cleap.Bridge.PairSound.Snd.succ ×1, Cleap.Bridge.PairSound.Snd.var ×1
Cleap.Bridge.E5Registration.e5g2.snd: derived from Cleap.Bridge.E5Registration.e5g2.sndAt by the `let` rule (snd_of_openN)
added: [Cleap.Bridge.E5Registration.e5g2.sndAt,
 Cleap.Bridge.E5Registration.e5g2.graphSound,
 Cleap.Bridge.E5Registration.e5g2.soundAt,
 Cleap.Bridge.E5Registration.e5g2.snd,
 Cleap.Bridge.E5Registration.e5g2.soundAtRead]
---
info: registration: command `Cleap.Bridge.GraphGenPair.elabLogicGraphSound`: recorded 5, types 0, source 0, auxiliaries 0, known 0, remainder 0
  recorded Cleap.Bridge.E5Registration.e5g2.graphSound (Cleap.Meta.generatedProofExt)
  recorded Cleap.Bridge.E5Registration.e5g2.snd (Cleap.Meta.generatedProofExt)
  recorded Cleap.Bridge.E5Registration.e5g2.sndAt (Cleap.Meta.generatedProofExt)
  recorded Cleap.Bridge.E5Registration.e5g2.soundAt (Cleap.Meta.generatedProofExt)
  recorded Cleap.Bridge.E5Registration.e5g2.soundAtRead (Cleap.Meta.generatedProofExt)
-/
#guard_msgs in
#registration_check command Cleap.Bridge.GraphGenPair.elabLogicGraphSound in
#logic_graph_sound e5g2

/--
info: #logic_graph_covers Cleap.Bridge.E5Registration.e5g2 at Cleap.Bridge.E5Registration.e5NoLeaf: public roots [[0], [1]]
route: resource growth alone; no solver premise, by Cleap.Bridge.E5Registration.e5g2.noAtom (added: the program posts no atom at any fuel)
Cleap.Bridge.E5Registration.e5g2.cmpAt: 3 rule applications: Cleap.Bridge.PairRecGen.CmpF.succ ×1, Cleap.Bridge.PairCompleteF.Cmp.toF ×1, Cleap.Bridge.PairComplete.Cmp.var ×1
Cleap.Bridge.E5Registration.e5g2.cmpF: derived from Cleap.Bridge.E5Registration.e5g2.cmpAt by the `let` rule (cmpF_of_openN; each public value completed at its own root)
added: [Cleap.Bridge.E5Registration.e5g2.noAtom,
 Cleap.Bridge.E5Registration.e5g2.cmpAt,
 Cleap.Bridge.E5Registration.e5g2.cmpF,
 Cleap.Bridge.E5Registration.e5g2.graphCovers_at.Cleap.Bridge.E5Registration.e5NoLeaf,
 Cleap.Bridge.E5Registration.e5g2.coversAt_at.Cleap.Bridge.E5Registration.e5NoLeaf,
 Cleap.Bridge.E5Registration.e5g2.coversAtRead_at.Cleap.Bridge.E5Registration.e5NoLeaf]
---
info: registration: command `Cleap.Bridge.GraphGenPair.elabLogicGraphCovers`: recorded 6, types 0, source 0, auxiliaries 0, known 0, remainder 0
  recorded Cleap.Bridge.E5Registration.e5g2.cmpAt (Cleap.Meta.generatedProofExt)
  recorded Cleap.Bridge.E5Registration.e5g2.cmpF (Cleap.Meta.generatedProofExt)
  recorded Cleap.Bridge.E5Registration.e5g2.noAtom (Cleap.Meta.generatedProofExt)
  recorded Cleap.Bridge.E5Registration.e5g2.coversAtRead_at.Cleap.Bridge.E5Registration.e5NoLeaf (Cleap.Meta.generatedProofExt)
  recorded Cleap.Bridge.E5Registration.e5g2.coversAt_at.Cleap.Bridge.E5Registration.e5NoLeaf (Cleap.Meta.generatedProofExt)
  recorded Cleap.Bridge.E5Registration.e5g2.graphCovers_at.Cleap.Bridge.E5Registration.e5NoLeaf (Cleap.Meta.generatedProofExt)
-/
#guard_msgs in
#registration_check command Cleap.Bridge.GraphGenPair.elabLogicGraphCovers in
#logic_graph_covers e5g2 at e5NoLeaf

/-! ## Registration of hand theorems: the attributes -/

@[logic] def e5c : N := let x : N := free; N.succ (N.succ (N.succ x))

theorem e5c_certified : Cleap.Bridge.Certified e5c.ctx e5c.L :=
  Cleap.Bridge.Certified.of_good_typed e5c.good e5c.typed

/--
info: registration: attribute `logic_capability`: recorded 0, types 0, source 0, auxiliaries 0, known 0, remainder 0
-/
#guard_msgs in
#registration_check attribute logic_capability in
attribute [logic_capability e5c certified] e5c_certified

/--
info: registration: attribute `logic_evidence`: recorded 0, types 0, source 0, auxiliaries 0, known 0, remainder 0
-/
#guard_msgs in
#registration_check attribute logic_evidence in
attribute [logic_evidence reusable] e5c_certified

def e5sched : ISchedule := Cleap.Bridge.noCloserSchedule

/--
info: registration: attribute `logic_schedule`: recorded 0, types 0, source 0, auxiliaries 0, known 0, remainder 0
-/
#guard_msgs in
#registration_check attribute logic_schedule in
attribute [logic_schedule e5c] e5sched

def e5sched2 : ISchedule := Cleap.Bridge.defaultSchedule

theorem e5sched_resource : Cleap.Bridge.ResourceProgress e5sched2 :=
  Cleap.Bridge.defaultSchedule_resource

/--
info: registration: attribute `logic_schedule_fact`: recorded 0, types 0, source 0, auxiliaries 0, known 0, remainder 0
-/
#guard_msgs in
#registration_check attribute logic_schedule_fact in
attribute [logic_schedule_fact] e5sched_resource

theorem e5laws : type_of% Cleap.Bridge.B5Tests.oneTwoB_laws := Cleap.Bridge.B5Tests.oneTwoB_laws

/--
info: registration: attribute `logic_view`: recorded 0, types 0, source 0, auxiliaries 0, known 0, remainder 0
-/
#guard_msgs in
#registration_check attribute logic_view in
attribute [logic_view Cleap.Bridge.B5Tests.oneTwoB replaces Cleap.Bridge.B5Tests.oneTwoB_laws'] e5laws

/-! ### The registry of negative claims (step NEG3) -/

-- Since step NEG4 (N5) a claim registered twice is refused, so the fixture registers a claim not yet
-- registered: the refutation completeness of NEG3's `low` (`x ≤ 1`).
theorem e5negRefComplete : KicsLean.Complement.RefComplete Cleap.Bridge.NEG3Complement.low :=
  Cleap.Bridge.NEG3Complement.atom_refComplete _ _ _

/--
info: registration: attribute `logic_neg_claim`: recorded 0, types 0, source 0, auxiliaries 0, known 0, remainder 0
-/
#guard_msgs in
#registration_check attribute logic_neg_claim in
attribute [logic_neg_claim refComplete Cleap.Bridge.NEG3Complement.low] e5negRefComplete

/--
info: negative claims of Cleap.Bridge.NEG3Complement.le3:
  negSound (R⁻ → E⁻): registered Cleap.Bridge.NEG3Complement.le3_negSound
    run: NEG3Complement.negRun (fun x => True) [0] (NEG3Complement.Lin.le 3)
  coversRules (E⁻ → R⁻): registered Cleap.Bridge.NEG3Complement.le3_coversRules
    run: NEG3Complement.negRun (fun x => True) [0] (NEG3Complement.Lin.le 3)
  refComplete (¬G → E⁻): registered Cleap.Bridge.NEG3Complement.le3_refComplete
  complement (all three, one run): registered Cleap.Bridge.NEG3Complement.le3_complement
    run: NEG3Complement.negRun (fun x => True) [0] (NEG3Complement.Lin.le 3)
  refutesAll (¬G → R⁻): offered by KicsLean.Complement.IsComplement.refutesAll, for the registered complement
    run: NEG3Complement.negRun (fun x => True) [0] (NEG3Complement.Lin.le 3)
---
info: registration: command `Cleap.Meta.«_aux_Cleap_Meta_NegClaim___elabRules_Cleap_Meta_command#logic_neg_claims__1»`: recorded 0, types 0, source 0, auxiliaries 0, known 0, remainder 0
-/
#guard_msgs in
#registration_check command Cleap.Meta.«_aux_Cleap_Meta_NegClaim___elabRules_Cleap_Meta_command#logic_neg_claims__1» in
#logic_neg_claims Cleap.Bridge.NEG3Complement.le3

/-! ## Reports: commands that read the environment -/

/--
info: Cleap.Bridge.E5Registration.e5q:
  iterates: proved by Cleap.Bridge.E5Registration.e5q.R (Refining.refines); axioms: none
  good: proved by Cleap.Bridge.E5Registration.e5q.good (generated); axioms: propext + Quot.sound
  exact: proved by KicsLean.Capability.exact_of (iterates, good); axioms: propext + Quot.sound
  source: unsupported: no paired source theorem (step S2's bridge)
  reading: binding
  rigid callees: none
  axioms of Cleap.Bridge.E5Registration.e5q.R: none; computational: none
---
info: registration: command `Cleap.Meta.«_aux_Cleap_Meta_Capability___elabRules_Cleap_Meta_command#logic_capabilities__1»`: recorded 0, types 0, source 0, auxiliaries 0, known 0, remainder 0
-/
#guard_msgs in
#registration_check command Cleap.Meta.«_aux_Cleap_Meta_Capability___elabRules_Cleap_Meta_command#logic_capabilities__1» in
#logic_capabilities e5q

/--
info: Cleap.Bridge.E5Registration.e5q:
  certified: proved by Cleap.Bridge.E5Registration.e5q.certified (registered); typed certification: the conjunction with typing (`Cleap.Bridge.E5Registration.e5q.typed`, generated)
  covered: proved by Cleap.Bridge.E5Registration.e5q.covered (registered); schedule: Cleap.Bridge.defaultSchedule; specification: the reader's; every observation; threshold: per observation and fee slice; it gives a witnessed label and a representing valuation, not a displayed model
  sound: proved by Cleap.Bridge.E5Registration.e5q.sound (registered); every schedule; specification: the reader's
  certified and covered (the literal conjunction of the two, not correctness): derived (`Cleap.Bridge.certified_covered`), for every observation
  correct: correct for the reader's relation (`source% Cleap.Bridge.E5Registration.e5q` with the registered encoding); schedule: Cleap.Bridge.defaultSchedule
---
info: registration: command `Cleap.Meta.«_aux_Cleap_Meta_Capability___elabRules_Cleap_Meta_command#logic_claims__1»`: recorded 0, types 0, source 0, auxiliaries 0, known 0, remainder 0
-/
#guard_msgs in
#registration_check command Cleap.Meta.«_aux_Cleap_Meta_Capability___elabRules_Cleap_Meta_command#logic_claims__1» in
#logic_claims e5q

/--
info: N: faithful encoding instFaithfulNNat as Source.Ty.nat; constructors Cleap.Std.N.zero, Cleap.Std.N.succ read by the reader as the source constructors
---
info: registration: command `Cleap.Meta.«_aux_Cleap_Meta_Capability___elabRules_Cleap_Meta_command#logic_encoding__1»`: recorded 0, types 0, source 0, auxiliaries 0, known 0, remainder 0
-/
#guard_msgs in
#registration_check command Cleap.Meta.«_aux_Cleap_Meta_Capability___elabRules_Cleap_Meta_command#logic_encoding__1» in
#logic_encoding Cleap.Std.N

/--
info: Cleap.Bridge.E5Registration.e5q: by hand for the query 0, uses of reusable items 1
reusable declarations, each counted once: 1 [Cleap.Bridge.instFaithfulNNat] (estimated where no `@[logic_evidence]` states it)
---
info: registration: command `Cleap.Meta.«_aux_Cleap_Meta_Capability___elabRules_Cleap_Meta_command#logic_evidence_census__1»`: recorded 0, types 0, source 0, auxiliaries 0, known 0, remainder 0
-/
#guard_msgs in
#registration_check command Cleap.Meta.«_aux_Cleap_Meta_Capability___elabRules_Cleap_Meta_command#logic_evidence_census__1» in
#logic_evidence_census e5q

/--
info: Cleap.Bridge.E5Registration.e5q: the claim instances select 34 declarations; the bound proof's probe is the search's; no owned lift outside its owner
---
info: registration: command `Cleap.Meta.«_aux_Cleap_Meta_Capability___elabRules_Cleap_Meta_command#logic_instances__1»`: recorded 0, types 0, source 0, auxiliaries 0, known 0, remainder 0
-/
#guard_msgs in
#registration_check command Cleap.Meta.«_aux_Cleap_Meta_Capability___elabRules_Cleap_Meta_command#logic_instances__1» in
#logic_instances e5q

/--
info: Cleap.Bridge.E5Registration.e5q: iterates proved, good proved, exact proved, source unsupported
---
info: registration: command `Cleap.Meta.«_aux_Cleap_Meta_Capability___elabRules_Cleap_Meta_command#logic_outcomes__1»`: recorded 0, types 0, source 0, auxiliaries 0, known 0, remainder 0
-/
#guard_msgs in
#registration_check command Cleap.Meta.«_aux_Cleap_Meta_Capability___elabRules_Cleap_Meta_command#logic_outcomes__1» in
#logic_outcomes e5q

/--
info: Cleap.Bridge.E5Registration.e5q: program Cleap.Bridge.E5Registration.e5q.L; typing context: generated (Cleap.Bridge.E5Registration.e5q.ctx)
  relation proved: joint (certified, covered, sound)
  classification (the reader's, of the query): binding
  certified: Cleap.Bridge.E5Registration.e5q.certified; scope: every witnessed entry, at every schedule, stopping mode, list of indices and fee slice; typed certification: the conjunction with typing (`Cleap.Bridge.E5Registration.e5q.typed`, generated); declaration: generated by `#logic_derive_claims`; registration: by `#logic_derive_claims`; evidence by hand: [Cleap.Bridge.E5Registration.e5q.certified]; generated: [Cleap.Bridge.E5Registration.e5q.good, Cleap.Bridge.E5Registration.e5q.typed]; kind: an instance of the universal theorem `Cleap.Bridge.Certified.of_good_typed` at `Cleap.Bridge.E5Registration.e5q.good`, `Cleap.Bridge.E5Registration.e5q.typed`; direct premises (one application of `Cleap.Bridge.Certified.of_good_typed`): generated 2, schedule evidence 0, by hand 0; transitive: generated 2, reusable 0, by hand for the query 0; axioms: propext + Quot.sound; typed certification axioms (with `Cleap.Bridge.E5Registration.e5q.typed`): propext + Quot.sound
  covered: Cleap.Bridge.E5Registration.e5q.covered; specification: the reader's term `source% Cleap.Bridge.E5Registration.e5q` with the registered encoding; observations: every observation of the specification (a universal statement); schedule: Cleap.Bridge.defaultSchedule (closer: Linear.intervalCloser); threshold: per observation and fee slice; it gives a witnessed label and a representing valuation, not a displayed model; declaration: generated by `#logic_derive_claims`; registration: by `#logic_derive_claims`; evidence by hand: [Cleap.Bridge.E5Registration.e5q.covered, Cleap.Bridge.instFaithfulNNat]; generated: [Cleap.Bridge.E5Registration.e5q.R, Cleap.Bridge.E5Registration.e5q.cmpF, Cleap.Bridge.E5Registration.e5q.natOnly, Cleap.Bridge.E5Registration.e5q.good, Cleap.Bridge.E5Registration.e5q.typed, Cleap.Bridge.E5Registration.e5q.keyCons, Cleap.Bridge.E5Registration.e5q.legal, Cleap.Bridge.E5Registration.e5q.bbranching]; kind: an instance of the universal theorem `Cleap.Bridge.PairRoute.covered_of_pairing_at` at `Cleap.Bridge.defaultSchedule_resource`, `Cleap.Bridge.defaultSchedule_leaf`, `Cleap.Bridge.E5Registration.e5q.R`, `Cleap.Bridge.E5Registration.e5q.cmpF`, `Cleap.Bridge.E5Registration.e5q.natOnly`, `Cleap.Bridge.E5Registration.e5q.good`, `Cleap.Bridge.E5Registration.e5q.typed`, `Cleap.Bridge.E5Registration.e5q.keyCons`, `Cleap.Bridge.E5Registration.e5q.legal`, `Cleap.Bridge.E5Registration.e5q.bbranching`; direct premises (one application of `Cleap.Bridge.PairRoute.covered_of_pairing_at`): generated 7, schedule evidence 2, by hand 0; transitive: generated 8, reusable 1, by hand for the query 0 (estimated where no `@[logic_evidence]` states it); axioms: propext + Quot.sound
  sound: Cleap.Bridge.E5Registration.e5q.sound; specification: the reader's term `source% Cleap.Bridge.E5Registration.e5q` with the registered encoding; candidates: every candidate of every round, at every schedule and fee slice, under every valuation and instance it represents; declaration: generated by `#logic_derive_claims`; registration: by `#logic_derive_claims`; evidence by hand: [Cleap.Bridge.E5Registration.e5q.sound, Cleap.Bridge.instFaithfulNNat]; generated: [Cleap.Bridge.E5Registration.e5q.good, Cleap.Bridge.E5Registration.e5q.typed, Cleap.Bridge.E5Registration.e5q.snd]; kind: an instance of the universal theorem `Cleap.Bridge.PairRoute.sourceSound_of_snd` at `Cleap.Bridge.E5Registration.e5q.good`, `Cleap.Bridge.E5Registration.e5q.typed`, `Cleap.Bridge.E5Registration.e5q.snd`; direct premises (one application of `Cleap.Bridge.PairRoute.sourceSound_of_snd`): generated 3, schedule evidence 0, by hand 0; transitive: generated 3, reusable 1, by hand for the query 0 (estimated where no `@[logic_evidence]` states it); axioms: propext + Quot.sound
  certified and covered (the literal conjunction of the two, not correctness): derived (`Cleap.Bridge.certified_covered`), for every observation, not registered
  correct: correct for the reader's relation (`source% Cleap.Bridge.E5Registration.e5q` with the registered encoding); schedule: Cleap.Bridge.defaultSchedule; assembled: Cleap.Bridge.Correct.of_claims Cleap.Bridge.E5Registration.e5q.certified Cleap.Bridge.E5Registration.e5q.sound Cleap.Bridge.E5Registration.e5q.covered; axioms: propext + Quot.sound
---
info: registration: command `Cleap.Meta.«_aux_Cleap_Meta_Capability___elabRules_Cleap_Meta_command#logic_record__1»`: recorded 0, types 0, source 0, auxiliaries 0, known 0, remainder 0
-/
#guard_msgs in
#registration_check command Cleap.Meta.«_aux_Cleap_Meta_Capability___elabRules_Cleap_Meta_command#logic_record__1» in
#logic_record e5q

-- The owner scan (step E5.2) reports and adds nothing.
/--
info: owner scan: 103 instances of library classes on owned lifts (100 runtime, 3 bridge), 0 outside their owner
---
info: registration: command `Cleap.Meta.«_aux_Cleap_Meta_Capability___elabRules_Cleap_Meta_command#logic_owner_scanAll_1»`: recorded 0, types 0, source 0, auxiliaries 0, known 0, remainder 0
-/
#guard_msgs in
#registration_check command Cleap.Meta.«_aux_Cleap_Meta_Capability___elabRules_Cleap_Meta_command#logic_owner_scanAll_1» in
#logic_owner_scan

-- The audit's own commands are outside the enumeration (Fable's ruling, 5); two of them add nothing.
/--
info: registration: command `Cleap.Meta.Audit`: recorded 0, types 0, source 0, auxiliaries 0, known 0, remainder 0
-/
#guard_msgs in
#registration_check excluded Cleap.Meta.Audit in
#audit_decls e5q.L

/--
info: Cleap.Bridge.E5Registration.e5q.L: none
---
info: registration: command `Cleap.Meta.Audit`: recorded 0, types 0, source 0, auxiliaries 0, known 0, remainder 0
-/
#guard_msgs in
#registration_check excluded Cleap.Meta.Audit in
#axiom_profile e5q.L

/-! ## The count gate -/

@[logic] def e5h : N := N.zero <|> N.zero

open Cleap.Std.N.L (NoVar) in
theorem e5h_holeFree : HoleFreeRuns e5h.R := fun _ => NoVar.choice fun j => by
  rcases j with _ | _ | j <;> first | exact NoVar.zero | exact NoVar.fail

-- Step E9 (doc/TASK-E9.md W1, criterion 1): a generator that emits one declaration owes a rollback check too.
/--
info: rollback: command `Cleap.Meta.elabCountGate`: the injected kernel failure after its own work left nothing (no declaration, no recovery axiom, no extension entry); the retry under the same names adds 1 declarations
-/
#guard_msgs in
#e8_rollback command Cleap.Meta.elabCountGate in
count_gate e5h := e5h_holeFree

/--
info: registration: command `Cleap.Meta.elabCountGate`: recorded 1, types 0, source 0, auxiliaries 0, known 0, remainder 0
  recorded Cleap.Bridge.E5Registration.e5h.countGate (Cleap.Meta.gateDeclExt)
-/
#guard_msgs in
#registration_check command Cleap.Meta.elabCountGate in
count_gate e5h := e5h_holeFree

/--
info: Cleap.Bridge.E5Registration.e5h
  count gate: checked by the generator (a trusted metaprogram reads the source; not kernel-proved)
  definitions checked: [Cleap.Bridge.E5Registration.e5h]
  gate: declared: `Cleap.Bridge.E5Registration.e5h.countGate`
---
info: registration: command `Cleap.Meta.elabCountGateReport`: recorded 0, types 0, source 0, auxiliaries 0, known 0, remainder 0
-/
#guard_msgs in
#registration_check command Cleap.Meta.elabCountGateReport in
#count_gate e5h

/--
info: count gate audit: 6 gates declared by `count_gate`; made without it: []
---
info: registration: command `Cleap.Meta.elabCountGateAudit`: recorded 0, types 0, source 0, auxiliaries 0, known 0, remainder 0
-/
#guard_msgs in
#registration_check command Cleap.Meta.elabCountGateAudit in
#count_gate_audit

-- Step E12.3 (doc/TASK-E12.md F5): the hint for a selective open of a logic definition declares and
-- records nothing; on an accepted open it falls through to Lean's own elaborator.
/--
info: registration: command `Cleap.Meta.elabOpenLogicHint`: recorded 0, types 0, source 0, auxiliaries 0, known 0, remainder 0
-/
#guard_msgs in
#registration_check command Cleap.Meta.elabOpenLogicHint in
open KicsLean (num)

/-! ## C1: a generator that emits two declarations and records one

A synthetic generator, local to this test: it declares `e5bad1` and `e5bad2` and records only the
first. The check fails, naming `e5bad2` (J1). Its second form adds a declaration whose name extends
a recorded one, and a definition by `match` it does not record: neither is admitted by prefix, and
the matcher of an unrecorded definition remains with it (J2). -/

open Lean Elab Command in
elab "#e5_bad_gen" : command => do
  elabCommand (← `(def $(mkIdent `e5bad1) : Nat := 1))
  elabCommand (← `(def $(mkIdent `e5bad2) : Nat := 2))
  Cleap.Meta.recordGenerated #[`Cleap.Bridge.E5Registration.e5bad1]

open Lean Elab Command in
elab "#e5_bad_gen2" : command => do
  elabCommand (← `(def $(mkIdent `e5bad3) : Nat := 3))
  elabCommand (← `(def $(mkIdent `e5bad3.extra) : Nat := 4))
  elabCommand (← `(def $(mkIdent `e5bad4) (n : Nat) : Nat := match n, n with | 0, _ => 0 | _, _ => 1))
  Cleap.Meta.recordGenerated #[`Cleap.Bridge.E5Registration.e5bad3]

/--
error: registration: the command `e5BadGen` emitted 1 declaration(s) that no recording extension holds and no clause accounts for: [Cleap.Bridge.E5Registration.e5bad2] (J1 of doc/TASK-E5.md)
recorded 1, types 0, source 0, auxiliaries 0, known 0, remainder 1
  recorded Cleap.Bridge.E5Registration.e5bad1 (Cleap.Meta.generatedExt)
  REMAINDER Cleap.Bridge.E5Registration.e5bad2
-/
#guard_msgs in
#registration_check excluded e5BadGen in
#e5_bad_gen

/--
error: registration: the command `e5BadGen2` emitted 3 declaration(s) that no recording extension holds and no clause accounts for: [Cleap.Bridge.E5Registration.e5bad4,
 Cleap.Bridge.E5Registration.e5bad3.extra,
 Cleap.Bridge.E5Registration.e5bad4.match_1] (J1 of doc/TASK-E5.md)
recorded 1, types 0, source 0, auxiliaries 0, known 0, remainder 3
  recorded Cleap.Bridge.E5Registration.e5bad3 (Cleap.Meta.generatedExt)
  REMAINDER Cleap.Bridge.E5Registration.e5bad4
  REMAINDER Cleap.Bridge.E5Registration.e5bad3.extra
  REMAINDER Cleap.Bridge.E5Registration.e5bad4.match_1
-/
#guard_msgs in
#registration_check excluded e5BadGen2 in
#e5_bad_gen2

/-! ## C3: an entry point with no fixture fails, named; so does a stale known gap -/

open Audit.Registration in
#guard missingChecks #[(.command, `a), (.attribute, `b)] #[(.command, `a)] [] [] ==
  ["J3: the generator attribute `b` has no registration fixture (`#registration_check`)"]

open Audit.Registration in
#guard missingChecks #[(.command, `a)] #[(.command, `a), (.deriving, `c)] [`k] [] ==
  ["J3: a registration fixture checks the deriving handler `c`, which is not an entry point of the generator",
   "J1: the known unrecorded declaration `k` was not met by any check: remove it from `knownUnrecorded`"]

open Audit.Registration in
#guard missingChecks #[(.command, `a)] #[(.command, `a)] [`k] [`k] == []

-- The enumeration and `#registration_complete` run in `Cleap/Bridge/E9Tests.lean` since step E9.1,
-- which imports these fixtures and those of the generator modules outside the library list.

end Cleap.Bridge.E5Registration
