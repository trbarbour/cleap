import Request
import Cleap.Bridge.A4Tests
import Cleap.Bridge.A5Tests
import Cleap.Bridge.E5Fixtures.Confirm
import Cleap.Bridge.M10Tests
import Cleap.Bridge.M11Tests
import Cleap.Bridge.M12Tests
import Cleap.Bridge.M13Tests
import Cleap.Bridge.M15Tests
import Cleap.Bridge.M16Tests
import Cleap.Bridge.M1Client
import Cleap.Bridge.M1Tests
import Cleap.Bridge.M21Tests
import Cleap.Bridge.M25Tests
import Cleap.Bridge.M2Client
import Cleap.Bridge.M2Tests
import Cleap.Bridge.M3Client
import Cleap.Bridge.M3Tests
import Cleap.Bridge.M4Client
import Cleap.Bridge.M4Tests
import Cleap.Bridge.M5Client
import Cleap.Bridge.M5Tests
import Cleap.Bridge.M6Client
import Cleap.Bridge.M6Tests
import Cleap.Bridge.M7MaxTests
import Cleap.Bridge.M7Tests
import Cleap.Bridge.M8Tests
import Cleap.Bridge.M9Tests
import Cleap.Bridge.R1Client
import Cleap.Bridge.R1Tests
import Cleap.Bridge.R2Tests
import Cleap.Bridge.R3Tests
import Cleap.Bridge.R4Tests
import Cleap.Tests.M19Tests

/-!
# The requests of the checked-in files (step M33)

Written by `client.py` from the text of `Cleap/` at the commit that `PROTOCOL.md` names. **Not edited by hand.** A line has the query, whether a value or
any result is asked for, and the request as it stands in the file. A request that isn't a closed term there is logged and left out.
-/

section
set_option m33.file "Cleap/Bridge/A4Tests.lean"
namespace Cleap.Bridge.A4Tests
open Cleap.Std (N)
open Cleap.Source (Ctx Ty Tm Env Val Total Derives)
open Cleap.Bridge.AbsRules (Excl leadAtoms)
open Cleap.Bridge.NegTable
open Cleap.Bridge.AbsCases
open Cleap.Bridge.ValRule (libXV libXVChecker rsXV)
open Cleap.Bridge.M2Client
client_any between at31
client_value between at31v2
client_value between at13v4
client_any between at13
client_any par2 p3
client_value par2 p3v3
client_any cs c0
client_any cs c1
client_any three t0
client_any threeH th0
client_any twoRows tr0
end Cleap.Bridge.A4Tests
end

section
set_option m33.file "Cleap/Bridge/A5Tests.lean"
namespace Cleap.Bridge.A5Tests
open Cleap.Std (N)
open Cleap.Source (Ctx Ty Tm Env Val)
open Cleap.Bridge.NegTable
open Cleap.Bridge.AbsCases
open Cleap.Bridge.ValRule (libXV libXVChecker rsXV)
open Cleap.Bridge.AbsRules (Root Cert AdmA)
open Cleap.Source (Rel Var)
client_any threeRows any3
client_any twoSat any2
client_any cutFull anyF
client_any cutLess anyL
client_any badHint anyB
end Cleap.Bridge.A5Tests
end

section
set_option m33.file "Cleap/Bridge/E5Fixtures/Confirm.lean"
namespace Cleap.Bridge.E5Fixtures.Confirm
open Cleap.Bridge.NegTable Cleap.Bridge.M13Client
client_any round3 (Request.any round3.input)
client_value pinned (Request.value pinned.input (.ofNat 1))
end Cleap.Bridge.E5Fixtures.Confirm
end

section
set_option m33.file "Cleap/Bridge/M10Tests.lean"
namespace Cleap.Bridge.M10Tests
open Cleap.Bridge.NegTable
open Cleap.Bridge.LeastPoint
open Cleap.Bridge.Diff (Edge Origin cycleOk lowered loweredOf cycleOf?)
open Cleap.Bridge.M9Client
open Cleap.Bridge.M10Client
open Cleap.Bridge.ValRule (ValCert)
client_any part (Request.any i)
client_any part (Request.any (part.input 64 100 100))
client_any part (Request.any (part.input 100 10 200))
client_any part (Request.any (part.input 100 200 10))
client_any part (Request.any (part.input 100 60 60))
client_any part (Request.any (part.input 1000 499 499))
client_any part (Request.any (part.input 100 10 10))
client_any grow (Request.any grow.input)
client_any later (Request.any (later.input 1))
client_value under (Request.value (under.input 100 200) (.ofNat 60))
client_value under (Request.value (under.input 100 200) (.ofNat 49))
end Cleap.Bridge.M10Tests
end

section
set_option m33.file "Cleap/Bridge/M11Tests.lean"
namespace Cleap.Bridge.M11Tests
open Cleap.Bridge.NegTable
open Cleap.Bridge.LeastPoint
open Cleap.Bridge.Diff (Edge Origin cycleOk ceilDiv factor divided? divided?_holds rounds roundsDone extra edges lowered)
open Cleap.Bridge.M10Client
open Cleap.Bridge.M11Client
client_any three (Request.any i)
client_any doubled (Request.any (doubled.input 5))
client_any doubled (Request.any (doubled.input 4))
client_any three (Request.any (three.input 3 1))
client_any three (Request.any (three.input 4 1))
client_any three (Request.any (three.input 100 40))
client_value three (Request.value (three.input 3 1) (.ofNat 2))
client_any later (Request.any (later.input 1))
client_any later (Request.any (later.input 0))
end Cleap.Bridge.M11Tests
end

section
set_option m33.file "Cleap/Bridge/M12Tests.lean"
namespace Cleap.Bridge.M12Tests
open Cleap.Bridge.NegTable
open Cleap.Bridge.LeastPoint
open Cleap.Bridge.M11Client
open Cleap.Bridge.M12Client
client_any three (Request.any i)
client_value crowded (Request.value (crowded.input 30) (.ofNat 1))
client_value three (Request.value (three.input 100 40) (.ofNat 80))
client_any crowded (Request.any (crowded.input 30))
client_any three (Request.any (three.input 100 33))
client_any gap (Request.any gap.input)
client_any gapSum (Request.any gapSum.input)
end Cleap.Bridge.M12Tests
end

section
set_option m33.file "Cleap/Bridge/M13Tests.lean"
namespace Cleap.Bridge.M13Tests
open Cleap.Bridge.NegTable
open Cleap.Bridge.LeastPoint
open Cleap.Bridge.M13Sum
open Cleap.Bridge.M13Client
open Cleap.Bridge.AbsCases (pairProposer fmProposer refutesN rowsOf)
client_any round3 (Request.any round3.input)
client_any round3H (Request.any round3H.input)
client_any control (Request.any control.input)
client_any halves (Request.any halves.input)
client_value pinned (Request.value pinned.input (.ofNat 1))
client_value pinned (Request.value pinned.input (.ofNat 0))
end Cleap.Bridge.M13Tests
end

section
set_option m33.file "Cleap/Bridge/M15Tests.lean"
namespace Cleap.Bridge.M15Tests
open Cleap.Bridge.NegTable
open Cleap.Bridge.LeastPoint
open Cleap.Bridge.M13Sum
open Cleap.Bridge.M15Sum
open Cleap.Bridge.M15Client
open Cleap.Bridge.M13Client
open Cleap.Bridge.AbsCases (pairProposer fmProposer supplied)
open Cleap.Source (Total Derives)
client_value pinned (Request.value pinned.input (.ofNat 1))
client_value pinnedCap (Request.value pinnedCap.input (.ofNat 5))
client_value pinned (Request.value pinned.input (.ofNat 0))
client_value pinnedOff (Request.value pinnedOff.input (.ofNat 1))
client_value chased (Request.value chased.input (.ofNat 1))
client_value pinned2 (Request.value pinned2.input (.ofNat 1))
client_value pinnedBy (Request.value (pinnedBy.input 1) (.ofNat 1))
client_value pinnedBy (Request.value (pinnedBy.input 2) (.ofNat 1))
client_value pinnedSum (Request.value pinnedSum.input (.ofNat 1))
client_value round3H (Request.value round3H.input (.ofNat 5))
end Cleap.Bridge.M15Tests
end

section
set_option m33.file "Cleap/Bridge/M16Tests.lean"
namespace Cleap.Bridge.M16Tests
open Cleap.Bridge.NegTable
open Cleap.Bridge.LeastPoint
open Cleap.Bridge.M13Sum
open Cleap.Bridge.M16Root
open Cleap.Bridge.M16Client
open Cleap.Bridge.AbsCases (pairProposer fmProposer)
client_any rounded (Request.any rounded.input)
end Cleap.Bridge.M16Tests
end

section
set_option m33.file "Cleap/Bridge/M1Client.lean"
namespace Cleap.Bridge.M1Client
open Cleap.Std (N)
open Cleap.Source (Val Total Derives)
open Cleap.Bridge.NegTable
client_any bounded at2
client_value bounded at2v4
client_any bounded at4
client_value bounded at3v2
client_value bounded at3v4
end Cleap.Bridge.M1Client
end

section
set_option m33.file "Cleap/Bridge/M1Tests.lean"
namespace Cleap.Bridge.M1Tests
open Cleap.Std (N)
open KicsLean (Valuation Supply)
open Cleap.Source (Val Total Derives)
open Cleap.Bridge.Graph (selGraph CandRep LateRep Dom iface numGraph)
open Cleap.Bridge (scalarView defaultSchedule)
open Cleap.Bridge.NegTable
open Cleap.Bridge.M1Client
client_any bounded at2
client_value bounded at2v4
client_any bounded at4
client_value bounded at3v2
client_value bounded at3v4
client_value nb nb4
end Cleap.Bridge.M1Tests
end

section
set_option m33.file "Cleap/Bridge/M21Tests.lean"
namespace Cleap.Bridge.M21Tests
open Cleap.Source (Env Tm Val Total Derives)
open Cleap.Bridge.NegTable
open Cleap.Bridge.LeastPoint
open Cleap.Bridge.M21Client
open Cleap.Bridge.M21Point
open Cleap.Bridge.ValRule (libXVChecker)
client_value priced (Request.value (priced.input 2 3) (.ofNat 3))
end Cleap.Bridge.M21Tests
end

section
set_option m33.file "Cleap/Bridge/M25Tests.lean"
namespace Cleap.Bridge.M25Tests
open Cleap.Bridge.NegTable
open Cleap.Bridge.LeastPoint
open Cleap.Bridge.M13Sum
open Cleap.Bridge.M15Sum (valueSumOk)
open Cleap.Bridge.M25Box
open Cleap.Bridge.M25Client
open Cleap.Source (Total Derives)
client_value halves (Request.value (halves.input 7) (.ofNat 0))
end Cleap.Bridge.M25Tests
end

section
set_option m33.file "Cleap/Bridge/M2Client.lean"
namespace Cleap.Bridge.M2Client
open Cleap.Std (N)
open Cleap.Source (Val Total Derives)
open Cleap.Bridge.NegTable
client_any between at13
client_value between at13v0
client_value between at13v4
client_any between at22
client_value between at22v1
client_value between at22v3
client_any between at31
client_any between' (Request.any (between'.input 3 1))
end Cleap.Bridge.M2Client
end

section
set_option m33.file "Cleap/Bridge/M2Tests.lean"
namespace Cleap.Bridge.M2Tests
open Cleap.Std (N)
open KicsLean (Valuation)
open Cleap.Source (Val Total Derives)
open Cleap.Bridge.Graph (selGraph CandRep LateRep Dom ifaceN)
open Cleap.Bridge (scalarView defaultSchedule)
open Cleap.Bridge.NegTable
open Cleap.Bridge.M2Client
client_any between at13
client_any between at31
client_value between at13v0
client_value between at13v4
client_any between' (Request.any (between'.input 3 1))
client_value between' (Request.value (between'.input 1 3) (.ofNat 4))
client_value between' (Request.value (between'.input 2 2) (.ofNat 1))
client_value between at22v1
client_any between at22
client_value between at22v3
client_value between at31v2
client_any between (Request.any (.ofNat 2) : AnyRequest Cleap.Bridge.M1Client.bounded.negQuery.body)
end Cleap.Bridge.M2Tests
end

section
set_option m33.file "Cleap/Bridge/M3Client.lean"
namespace Cleap.Bridge.M3Client
open Cleap.Std (N)
open Cleap.Bridge.NegTable
client_any shifted at03
client_value shifted at03v0
client_any shifted at13
client_value shifted at13v5
client_any shifted at31
end Cleap.Bridge.M3Client
end

section
set_option m33.file "Cleap/Bridge/M3Tests.lean"
namespace Cleap.Bridge.M3Tests
open Cleap.Std (N)
open KicsLean (Valuation)
open Cleap.Source (Val Total Derives)
open Cleap.Bridge.Graph (selGraph CandRep LateRep Dom ifaceN)
open Cleap.Bridge (scalarView defaultSchedule)
open Cleap.Bridge.NegTable
open Cleap.Bridge.M3Client
client_any shifted at03
client_any shifted at13
client_any shifted (Request.any (shifted.input 2 2))
client_value shifted at03v0
client_value shifted at13v5
client_any shifted at31
client_value shifted at31v2
client_any shifted' (Request.any (shifted'.input 1 3))
client_value shifted' (Request.value (shifted'.input 0 3) (.ofNat 0))
client_value shifted' (Request.value (shifted'.input 1 3) (.ofNat 5))
client_any shifted' (Request.any (shifted'.input 3 1))
client_value shifted (Request.value (shifted.input 2 2) (.ofNat 2))
client_value shifted (Request.value (shifted.input 2 2) (.ofNat 4))
client_any shifted (Request.any (shifted.input 0 3))
client_value shifted (Request.value (shifted.input 0 3) (.ofNat 0))
client_value shifted (Request.value (shifted.input 0 3) (.ofNat 5))
client_any shifted (Request.any (shifted.input 1 3))
client_value shifted (Request.value (shifted.input 1 3) (.ofNat 0))
client_value shifted (Request.value (shifted.input 1 3) (.ofNat 5))
client_value shifted (Request.value (shifted.input 2 2) (.ofNat 0))
client_value shifted (Request.value (shifted.input 2 2) (.ofNat 5))
client_any shifted (Request.any (shifted.input 3 1))
client_value shifted (Request.value (shifted.input 3 1) (.ofNat 0))
client_value shifted (Request.value (shifted.input 3 1) (.ofNat 5))
end Cleap.Bridge.M3Tests
end

section
set_option m33.file "Cleap/Bridge/M4Client.lean"
namespace Cleap.Bridge.M4Client
open Cleap.Std (N)
open Cleap.Bridge.NegTable
client_any plusLo at24
client_value plusLo (Request.value (plusLo.input 2 4) (.ofNat 1))
client_value plusLo (Request.value (plusLo.input 2 4) (.ofNat 2))
client_value plusLo (Request.value (plusLo.input 2 4) (.ofNat 7))
client_any plusLo (Request.any (plusLo.input 4 2))
end Cleap.Bridge.M4Client
end

section
set_option m33.file "Cleap/Bridge/M4Tests.lean"
namespace Cleap.Bridge.M4Tests
open Cleap.Std (N)
open Cleap.Source (Val Total Derives Tm Var Env Ctx Ty)
open Cleap.Bridge.Graph (selGraph)
open Cleap.Bridge.NegTable
open Cleap.Bridge.ValRule (reason outcomeReason Reason ReasonKind OutWhy AtomAt)
open Cleap.Bridge.M4Client
client_any plusLo at24
client_value plusLo (v24 1)
client_value plusLo (v24 2)
client_value plusLo (v24 4)
client_value plusLo (v24 6)
client_value plusLo (v24 7)
client_value plusLo (Request.make (plusLo.input 0 hi) (.ofNat v) ((isTotal_iff _).mpr (Total.ofNat v)))
client_value Cleap.Bridge.M2Client.between (Request.make (Cleap.Bridge.M2Client.between.input 0 hi) (.ofNat v) ((isTotal_iff _).mpr (Total.ofNat v)))
client_any plusLo (Request.any (plusLo.input 0 hi))
client_any Cleap.Bridge.M2Client.between (Request.any (Cleap.Bridge.M2Client.between.input 0 hi))
client_any plusLo (Request.any (plusLo.input 3 3))
client_value plusLo (Request.make (plusLo.input 3 3) (.ofNat 2))
client_value plusLo (Request.make (plusLo.input 3 3) (.ofNat 5))
client_value plusLo (Request.make (plusLo.input 3 3) (.ofNat 7))
client_any plusLo (Request.any (plusLo.input 4 2))
client_value plusLoR (Request.make (plusLoR.input 2 4) (.ofNat v) ((isTotal_iff _).mpr (Total.ofNat v)))
client_value plusLo (v24 v)
client_value plusLoR (Request.make (plusLoR.input 2 4) (.ofNat 2))
client_any retLo (Request.any (retLo.input 2 4))
client_value retLo (Request.make (retLo.input 2 4) (.ofNat 3))
client_value retLo (Request.make (retLo.input 2 4) (.ofNat 2))
client_value maxLo (Request.make (maxLo.input 2 4) (.ofNat 1))
end Cleap.Bridge.M4Tests
end

section
set_option m33.file "Cleap/Bridge/M5Client.lean"
namespace Cleap.Bridge.M5Client
open Cleap.Std (N)
open Cleap.Bridge.NegTable
client_any sum2 (Request.any (sum2.input 2))
client_value sum2 (Request.value (sum2.input 2) (.ofNat 0))
client_value sum2 (Request.value (sum2.input 2) (.ofNat 3))
client_value sum2 (Request.value (sum2.input 2) (.ofNat 4))
end Cleap.Bridge.M5Client
end

section
set_option m33.file "Cleap/Bridge/M5Tests.lean"
namespace Cleap.Bridge.M5Tests
open Cleap.Std (N)
open Cleap.Source (Val Total Derives Tm Var Env Ctx Ty linVal)
open Cleap.Bridge.Graph (selGraph)
open Cleap.Bridge.NegTable
open Cleap.Bridge.ValRule (reason outcomeReason Reason ReasonKind OutWhy AtomAt PieceAt ValCert)
open Cleap.Bridge.SumFibre
open Cleap.Bridge.M5Client
open Cleap.Bridge.WitnessLaw (resVal resVal_derives)
open Cleap.Bridge.GraphRead (Tm.det dev derives_iff_dev PEnv)
client_any sum2 (Request.any (sum2.input 2))
client_value sum2 (v2 0)
client_value sum2 (v2 1)
client_value sum2 (v2 2)
client_value sum2 (v2 3)
client_value sum2 (v2 4)
client_value sum2 (v2 5)
client_any sum2 (Request.any (sum2.input 0))
client_value sum2 (Request.make (sum2.input 0) (.ofNat v) ((isTotal_iff _).mpr (Total.ofNat v)))
client_any sum2U (Request.any (sum2U.input 2 3))
client_value sum2U (Request.make (sum2U.input 2 3) (.ofNat 3))
client_value sum2U (Request.make (sum2U.input 2 3) (.ofNat v) ((isTotal_iff _).mpr (Total.ofNat v)))
client_value sum2U (Request.make (sum2U.input 2 3) (.ofNat 7))
client_any sum2U (Request.any (sum2U.input 3 2))
client_value dbl (Request.make (dbl.input 2) (.ofNat 3))
client_value sumSS (Request.make (sumSS.input 2) (.ofNat 1))
client_value sumSS (Request.make (sumSS.input 2) (.ofNat 5))
client_any two2 (Request.any (two2.input 1 3 5))
client_any two2 (Request.any (two2.input 3 1 5))
client_any two2 (Request.any (two2.input 2 2 5))
client_value rel2 (Request.make (rel2.input 2) (.ofNat 5))
end Cleap.Bridge.M5Tests
end

section
set_option m33.file "Cleap/Bridge/M6Client.lean"
namespace Cleap.Bridge.M6Client
open Cleap.Std (N)
open Cleap.Bridge.NegTable
client_value capped (Request.value (capped.input 2 5) (.ofNat 5))
client_value capped (Request.value (capped.input 2 4) (.ofNat 5))
client_value capped (Request.value (capped.input 2 4) (.ofNat 4))
client_value upTo (Request.value (upTo.input 2) (.ofNat 5))
client_value upTo (Request.value (upTo.input 2) (.ofNat 3))
client_value downTo (Request.value (downTo.input 10) (.ofNat 3))
client_value coins (Request.value (coins.input 12) (.ofNat 5))
client_value coins (Request.value (coins.input 12) (.ofNat 7))
client_value parity (Request.value (parity.input 10) (.ofNat 3))
end Cleap.Bridge.M6Client
end

section
set_option m33.file "Cleap/Bridge/M6Tests.lean"
namespace Cleap.Bridge.M6Tests
open Cleap.Std (N)
open Cleap.Source (Val Total Derives Tm Var Env Ctx Ty)
open Cleap.Bridge.NegTable
open Cleap.Bridge.SumFibre
open Cleap.Bridge.ValueAnswer
open Cleap.Bridge.M5Client
open Cleap.Bridge.M5Tests
open Cleap.Bridge.M6Client
client_value sum2 (ask (sum2.input 2) v)
client_value capped (ask (capped.input 2 5) 5)
client_value capped (ask (capped.input 2 4) 5)
client_value capped (ask (capped.input 2 4) 4)
client_value upTo (ask (upTo.input 2) v)
client_value downTo (ask (downTo.input 10) v)
client_value coins (ask (coins.input 12) v)
client_value parity (ask (parity.input 10) v)
client_value sum2U (ask (sum2U.input 2 3) v)
client_value sum2U (ask (sum2U.input 2 3) 6)
client_value sum2U (ask (sum2U.input 2 3) 7)
client_value twiceOnce (ask (twiceOnce.input 2) 5)
end Cleap.Bridge.M6Tests
end

section
set_option m33.file "Cleap/Bridge/M7MaxTests.lean"
namespace Cleap.Bridge.M7MaxTests
open Cleap.Source (Val Total Derives Tm Env Ctx Ty)
open Cleap.Bridge.NegTable
open Cleap.Bridge.Graph (selGraph)
open Cleap.Bridge.Alts
open Cleap.Bridge.LineMember
open Cleap.Bridge.M7Max
open Cleap.Bridge.M7Tests (Said said saidAny ask)
open Cleap.Bridge.ValRule (ValCert LineCert linesOk linesCert?)
client_value maxF (ask (maxF.input 9 3) 5)
client_value maxF (ask (maxF.input 3 9) 5)
client_value maxF (ask (maxF.input 3 3) 5)
client_value maxF (ask (maxF.input 2 3) v)
client_any maxF (Request.any (maxF.input 3 3))
client_value max3 (ask i 5)
client_value exchanged (ask (exchanged.input 3 9) 5)
client_value exchanged (ask (exchanged.input 9 9) 5)
client_value oneList (ask (oneList.input 3 9) 5)
client_value oneList (ask (oneList.input 9 9) 5)
client_value once (ask (once.input 1) v)
client_value twiceChosen (ask (twiceChosen.input 1) v)
client_value twiceChosen (ask (twiceChosen.input 1) 3)
client_value maxF (Request.value (maxF.input 9 3) (.ofNat 5))
client_value maxF (Request.value (maxF.input 3 9) (.ofNat 5))
client_value maxF (Request.value (maxF.input 3 3) (.ofNat 5))
client_value exchanged (Request.value (exchanged.input 3 9) (.ofNat 5))
client_value once (Request.value (once.input 1) (.ofNat 3))
client_value twiceChosen (Request.value (twiceChosen.input 1) (.ofNat 3))
end Cleap.Bridge.M7MaxTests
end

section
set_option m33.file "Cleap/Bridge/M7Tests.lean"
namespace Cleap.Bridge.M7Tests
open Cleap.Std (N)
open Cleap.Source (Val Total Derives Tm Env Ctx Ty)
open Cleap.Bridge.NegTable
open Cleap.Bridge.LeastPoint
open Cleap.Bridge.AnyWitness
open Cleap.Bridge.M7Client
open Cleap.Bridge.ValRule (OutWhy Reason ValCert outcomeReason)
client_value twice (ask (twice.input 0 9) v)
client_value twice (ask (twice.input 3 9) 4)
client_value odd (ask (odd.input 0) v)
client_value twice (ask (twice.input 0 9) 5)
client_value odd (ask (odd.input 0) 4)
client_value odd (ask (odd.input 0) 0)
client_value twiceBeside (ask (twiceBeside.input 2) v)
client_value twiceBeside (ask (twiceBeside.input 2) 4)
client_value M5Tests.dbl (ask (M5Tests.dbl.input 2) v)
client_any capped (Request.any (capped.input 2 4))
client_any capped (Request.any (capped.input 2 3))
client_any ordered (Request.any (ordered.input 3 1))
client_any ordered (Request.any (ordered.input 1 3))
client_any climb (Request.any (climb.input 0))
client_any parity (Request.any (parity.input 0))
client_any together (Request.any (together.input 5))
client_any together (Request.any (together.input 0))
client_value twice (Request.value (twice.input 0 9) (.ofNat 4))
client_value twice (Request.value (twice.input 0 9) (.ofNat 5))
client_value twice (Request.value (twice.input 3 9) (.ofNat 4))
client_value odd (Request.value (odd.input 0) (.ofNat 5))
client_value odd (Request.value (odd.input 0) (.ofNat 4))
client_value odd (Request.value (odd.input 0) (.ofNat 0))
client_value twiceBeside (Request.value (twiceBeside.input 1) (.ofNat 4))
client_value twiceBeside (Request.value (twiceBeside.input 2) (.ofNat 4))
client_value twiceBeside (Request.value (twiceBeside.input 2) (.ofNat 7))
end Cleap.Bridge.M7Tests
end

section
set_option m33.file "Cleap/Bridge/M8Tests.lean"
namespace Cleap.Bridge.M8Tests
open Cleap.Source (Val Total Derives Tm Env Ctx Ty)
open Cleap.Bridge.NegTable
open Cleap.Bridge.Alts
open Cleap.Bridge.LineMember
open Cleap.Bridge.Diff
open Cleap.Bridge.AnyWitness (outcomeWhy)
open Cleap.Bridge.M8Client
open Cleap.Bridge.M7Tests (Said said SaidAny ask)
open Cleap.Bridge.ValRule (ValCert LineCert guardsCert? linesGuards? linesOk)
client_any sides (Request.any (sides.input 3 2))
client_any sides (Request.any (sides.input 2 3))
client_any readTwice (Request.any (readTwice.input lo))
client_any unreadSide (Request.any (unreadSide.input 3 2))
client_any sidesBare (Request.any (sidesBare.input 3 2))
client_any M7Client.climb (Request.any (M7Client.climb.input lo))
client_any M7Client.parity (Request.any (M7Client.parity.input 0))
client_any level (Request.any (level.input 2))
client_any chain (Request.any (chain.input 3 5))
client_any chain (Request.any (chain.input 5 3))
client_any tail (Request.any tail.input)
client_any shared (Request.any (shared.input 2 1))
client_any M7Client.together (Request.any (M7Client.together.input 5))
client_any sharedTwice (Request.any (sharedTwice.input 3 2))
client_any shared (Request.any (shared.input 5 1))
client_any shared (Request.any (shared.input 100 10))
client_any threeUp (Request.any (threeUp.input 1))
client_any shared (Request.any (shared.input k h))
client_value sides (Request.value (sides.input 3 2) (.ofNat 1))
client_any readTwice (Request.any (readTwice.input 4))
client_any M7Client.climb (Request.any (M7Client.climb.input 0))
client_value M7Client.climb (Request.value (M7Client.climb.input 0) (.ofNat 3))
client_any tail (Request.any (tail.input))
client_any shared (Request.any (shared.input 100 90))
end Cleap.Bridge.M8Tests
end

section
set_option m33.file "Cleap/Bridge/M9Tests.lean"
namespace Cleap.Bridge.M9Tests
open Cleap.Source (Val Total Derives Tm Env Ctx Ty)
open Cleap.Bridge.NegTable
open Cleap.Bridge.LeastPoint
open Cleap.Bridge.AnyWitness (outcomeWhy outcomeAnyLeftOut leftOut? leftOut?_spec Why)
open Cleap.Bridge.M9Client
open Cleap.Bridge.ValRule (ValCert LineCert guardsCert?)
client_any part (Request.any (part.input 5 1 1))
client_any part (Request.any (part.input 5 1 4))
client_any nested (Request.any (nested.input 2 1))
client_any nested (Request.any (nested.input 2 2))
client_any evens (Request.any (evens.input 1))
client_any part (Request.any (part.input k g h))
client_any nested (Request.any (nested.input 13 12))
client_any part (Request.any (part.input 64 1 1))
client_value upTo (ask upTo.input v)
client_any upTo (Request.any upTo.input)
client_value under (ask (under.input 5 9) v)
client_any under (Request.any (under.input 5 9))
client_value underOr (ask (underOr.input 5 7) 2)
client_value underOr (ask (underOr.input 5 2) 2)
client_value underOr (ask (underOr.input 5 7) 3)
open Cleap.Bridge.AbsCases (RootX) in client_any M11Client.odd (Request.any M11Client.odd.input)
open Cleap.Bridge.AbsCases (RootX) in client_any M8Client.threeUp (Request.any (M8Client.threeUp.input 1))
client_any partBare (Request.any (partBare.input 5 1 1))
client_any evens (Request.any (evens.input 6))
client_any chase (Request.any chase.input)
client_value under (Request.value (under.input 5 9) (.ofNat 2))
client_value under (Request.value (under.input 5 9) (.ofNat 3))
client_value upTo (Request.value upTo.input (.ofNat 2))
client_value underOr (Request.value (underOr.input 5 7) (.ofNat 2))
client_any M11Client.odd (Request.any M11Client.odd.input)
end Cleap.Bridge.M9Tests
end

section
set_option m33.file "Cleap/Bridge/R1Client.lean"
namespace Cleap.Bridge.R1Client
open Cleap.Std (N)
open Cleap.Source (Val Total Derives)
open KicsLean.Complement
open Cleap.Bridge.NegTable
open Cleap.Bridge.NEG4Absence (AbsName absRule?)
open Cleap.Bridge.G4Tutorial
client_value qa req07
client_value qa req28
client_value qa req28d
end Cleap.Bridge.R1Client
end

section
set_option m33.file "Cleap/Bridge/R1Tests.lean"
namespace Cleap.Bridge.R1Tests
open Cleap.Std (N)
open Cleap.Source (Ctx Ty Tm Env Val Total Derives)
open KicsLean.Complement
open Cleap.Bridge.NegTable
open Cleap.Bridge.NEG4Absence (AbsName AbsRule AbsRuleN absRule? absRule?_soundN absRule?_sound)
open Cleap.Bridge.G4Tutorial
open Cleap.Bridge.R1Client
open Cleap.Bridge.AbsCases (libX RootX CertX checkX_leaf_iff)
client_value qa req07
client_value qa reqBot
client_value qt6 req6
client_value qt6 req6d
client_value qt7 req7
end Cleap.Bridge.R1Tests
end

section
set_option m33.file "Cleap/Bridge/R2Tests.lean"
namespace Cleap.Bridge.R2Tests
open Cleap.Std (N)
open Cleap.Source (Ctx Ty Tm Env Val Total Derives)
open Cleap.Bridge.AbsRules
open Cleap.Bridge.NegTable
open Cleap.Bridge.G4Tutorial
open Cleap.Bridge.R1Client
client_value Cleap.Bridge.R1Tests.qt6 Cleap.Bridge.R1Tests.req6d
client_value qa Cleap.Bridge.R1Tests.reqBot
client_value qa req07
client_value Cleap.Bridge.R1Tests.qt6 Cleap.Bridge.R1Tests.req6
client_value qa req07all
end Cleap.Bridge.R2Tests
end

section
set_option m33.file "Cleap/Bridge/R3Tests.lean"
namespace Cleap.Bridge.R3Tests
open Cleap.Source (Ctx Ty Tm Env Val Total Derives)
open Cleap.Bridge.NegTable
open Cleap.Bridge.ValRule
open Cleap.Bridge.M1Client
open Cleap.Bridge.AbsRules (Root Cert absCert?)
client_any bounded at2
client_value bounded at2v4
client_any bounded at4
client_any bounded at2bare
client_any bounded anyBot
client_value bounded valBot
client_value bounded v44z
end Cleap.Bridge.R3Tests
end

section
set_option m33.file "Cleap/Bridge/R4Tests.lean"
namespace Cleap.Bridge.R4Tests
open Cleap.Std (N)
open KicsLean (Valuation)
open Cleap.Source (Val Total Derives Env)
open Cleap.Bridge.Graph (selGraph holeB numB iface)
open Cleap.Bridge.NegTable
open Cleap.Bridge.M1Client
client_any twoPub (Request.any (twoPub.input 3 1))
client_value twoPub (Request.value (twoPub.input 1 3) (.ofNat 2))
client_value bounded req
client_any bounded areq
client_value mutLo m13v2
client_value mutLo m31v3
client_value mutLo m31v2
client_value mutLo m13v1
open Cleap.Bridge.M2Client in client_any between (Request.any (between.input 1 3))
open Cleap.Bridge.M2Client in client_any between (Request.any (between.input 3 1))
client_value mutLo m31v2all
end Cleap.Bridge.R4Tests
end

section
set_option m33.file "Cleap/Tests/M19Tests.lean"
namespace Cleap.Tests.M19Tests
open Cleap.Bridge
open Cleap.Bridge.NegTable
open Cleap.Bridge.M12Client Cleap.Bridge.M13Client Cleap.Bridge.M14Client Cleap.Bridge.M15Client Cleap.Bridge.M19Client
open Cleap.Bridge.M19Cert
open Cleap.Bridge.ValRule (libXV libXVChecker)
open Cleap.Source (Total Derives)
client_any round3 (Request.any round3.input)
client_value pinned (Request.value pinned.input (.ofNat 1))
client_value pinned (Request.value pinned.input (.ofNat 1) rfl (some ⟨pinned.not1.excluded⟩))
client_any equation (Request.any equation.input)
client_any raised (Request.any raised.input)
client_any summed (Request.any summed.input)
client_value raised (Request.value raised.input (.ofNat 0) (listAll := true))
client_any control (Request.any control.input)
client_value pinned (Request.value pinned.input (.ofNat 0))
client_value pinned2 (Request.value pinned2.input (.ofNat 1))
client_value pinnedOff (Request.value pinnedOff.input (.ofNat 1))
end Cleap.Tests.M19Tests
end

client_requests all
