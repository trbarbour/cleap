import Cleap.Bridge.LU3Client

/-! # The desk's questions that need the whole problem again (step LU3)

Lean's default limit isn't enough for `#logic_graph` here, so each has five times as much. -/

open Cleap.Std (N)
open Cleap.Bridge.NegTable
open Cleap.Bridge.LU3Client

namespace LU3Repeat

/-- **How many hours can Ada have in all?** The result of a query is one expression, so a question about another one is another query. All 32 guards are repeated. -/
@[logic] def adaHours : N :=
  let needMon : N := free; let needTue : N := free; let needWed : N := free; let needThu : N := free
  let ada : N := free; let ben : N := free; let cyn : N := free; let budget : N := free
  let laMon : N := free; let laTue : N := free; let laWed : N := free; let laThu : N := free
  let lbMon : N := free; let lbTue : N := free; let lbWed : N := free; let lbThu : N := free
  let lcMon : N := free; let lcTue : N := free; let lcWed : N := free; let lcThu : N := free
  let maMon : N := free; let maTue : N := free; let maWed : N := free; let maThu : N := free
  let mbMon : N := free; let mbTue : N := free; let mbWed : N := free; let mbThu : N := free
  let mcMon : N := free; let mcTue : N := free; let mcWed : N := free; let mcThu : N := free
  let aMon : N := free; let aTue : N := free; let aWed : N := free; let aThu : N := free
  let bMon : N := free; let bTue : N := free; let bWed : N := free; let bThu : N := free
  let cMon : N := free; let cTue : N := free; let cWed : N := free; let cThu : N := free
  atom!(laMon ≤ aMon) &> atom!(aMon ≤ maMon) &> atom!(laTue ≤ aTue) &> atom!(aTue ≤ maTue) &>
  atom!(laWed ≤ aWed) &> atom!(aWed ≤ maWed) &> atom!(laThu ≤ aThu) &> atom!(aThu ≤ maThu) &>
  atom!(lbMon ≤ bMon) &> atom!(bMon ≤ mbMon) &> atom!(lbTue ≤ bTue) &> atom!(bTue ≤ mbTue) &>
  atom!(lbWed ≤ bWed) &> atom!(bWed ≤ mbWed) &> atom!(lbThu ≤ bThu) &> atom!(bThu ≤ mbThu) &>
  atom!(lcMon ≤ cMon) &> atom!(cMon ≤ mcMon) &> atom!(lcTue ≤ cTue) &> atom!(cTue ≤ mcTue) &>
  atom!(lcWed ≤ cWed) &> atom!(cWed ≤ mcWed) &> atom!(lcThu ≤ cThu) &> atom!(cThu ≤ mcThu) &>
  atom!(needMon ≤ aMon + bMon + cMon) &> atom!(needTue ≤ aTue + bTue + cTue) &>
  atom!(needWed ≤ aWed + bWed + cWed) &> atom!(needThu ≤ aThu + bThu + cThu) &>
  atom!(aMon + aTue + aWed + aThu ≤ ada) &> atom!(bMon + bTue + bWed + bThu ≤ ben) &>
  atom!(cMon + cTue + cWed + cThu ≤ cyn) &>
  atom!(3 * aMon + 3 * aTue + 3 * aWed + 3 * aThu + 2 * bMon + 2 * bTue + 2 * bWed + 2 * bThu + 2 * cMon + 2 * cTue + 2 * cWed + 2 * cThu ≤ budget) &>
  Cleap.Std.add (Cleap.Std.add aMon aTue) (Cleap.Std.add aWed aThu)
set_option maxHeartbeats 1000000 in
#logic_graph adaHours public needMon needTue needWed needThu ada ben cyn budget
  laMon laTue laWed laThu lbMon lbTue lbWed lbThu lcMon lcTue lcWed lcThu
  maMon maTue maWed maThu mbMon mbTue mbWed mbThu mcMon mcTue mcWed mcThu
set_option maxHeartbeats 1000000 in
#logic_neg_table adaHours rules [guardAtom, letFree, valueClash, guardsClash]

/-- Is there a plan besides `g…`, asked with choices, as in step LU1? -/
@[logic] def other : N :=
  let gaMon : N := free; let gaTue : N := free; let gaWed : N := free; let gaThu : N := free
  let gbMon : N := free; let gbTue : N := free; let gbWed : N := free; let gbThu : N := free
  let gcMon : N := free; let gcTue : N := free; let gcWed : N := free; let gcThu : N := free
  let needMon : N := free; let needTue : N := free; let needWed : N := free; let needThu : N := free
  let ada : N := free; let ben : N := free; let cyn : N := free; let budget : N := free
  let laMon : N := free; let laTue : N := free; let laWed : N := free; let laThu : N := free
  let lbMon : N := free; let lbTue : N := free; let lbWed : N := free; let lbThu : N := free
  let lcMon : N := free; let lcTue : N := free; let lcWed : N := free; let lcThu : N := free
  let maMon : N := free; let maTue : N := free; let maWed : N := free; let maThu : N := free
  let mbMon : N := free; let mbTue : N := free; let mbWed : N := free; let mbThu : N := free
  let mcMon : N := free; let mcTue : N := free; let mcWed : N := free; let mcThu : N := free
  let aMon : N := free; let aTue : N := free; let aWed : N := free; let aThu : N := free
  let bMon : N := free; let bTue : N := free; let bWed : N := free; let bThu : N := free
  let cMon : N := free; let cTue : N := free; let cWed : N := free; let cThu : N := free
  atom!(laMon ≤ aMon) &> atom!(aMon ≤ maMon) &> atom!(laTue ≤ aTue) &> atom!(aTue ≤ maTue) &>
  atom!(laWed ≤ aWed) &> atom!(aWed ≤ maWed) &> atom!(laThu ≤ aThu) &> atom!(aThu ≤ maThu) &>
  atom!(lbMon ≤ bMon) &> atom!(bMon ≤ mbMon) &> atom!(lbTue ≤ bTue) &> atom!(bTue ≤ mbTue) &>
  atom!(lbWed ≤ bWed) &> atom!(bWed ≤ mbWed) &> atom!(lbThu ≤ bThu) &> atom!(bThu ≤ mbThu) &>
  atom!(lcMon ≤ cMon) &> atom!(cMon ≤ mcMon) &> atom!(lcTue ≤ cTue) &> atom!(cTue ≤ mcTue) &>
  atom!(lcWed ≤ cWed) &> atom!(cWed ≤ mcWed) &> atom!(lcThu ≤ cThu) &> atom!(cThu ≤ mcThu) &>
  atom!(needMon ≤ aMon + bMon + cMon) &> atom!(needTue ≤ aTue + bTue + cTue) &>
  atom!(needWed ≤ aWed + bWed + cWed) &> atom!(needThu ≤ aThu + bThu + cThu) &>
  atom!(aMon + aTue + aWed + aThu ≤ ada) &> atom!(bMon + bTue + bWed + bThu ≤ ben) &>
  atom!(cMon + cTue + cWed + cThu ≤ cyn) &>
  atom!(3 * aMon + 3 * aTue + 3 * aWed + 3 * aThu + 2 * bMon + 2 * bTue + 2 * bWed + 2 * bThu + 2 * cMon + 2 * cTue + 2 * cWed + 2 * cThu ≤ budget) &>
  ((atom!(aMon + 1 ≤ gaMon) &> aMon) <|> (atom!(gaMon + 1 ≤ aMon) &> aMon) <|>
   (atom!(aTue + 1 ≤ gaTue) &> aMon) <|> (atom!(gaTue + 1 ≤ aTue) &> aMon) <|>
   (atom!(aWed + 1 ≤ gaWed) &> aMon) <|> (atom!(gaWed + 1 ≤ aWed) &> aMon) <|>
   (atom!(aThu + 1 ≤ gaThu) &> aMon) <|> (atom!(gaThu + 1 ≤ aThu) &> aMon) <|>
   (atom!(bMon + 1 ≤ gbMon) &> aMon) <|> (atom!(gbMon + 1 ≤ bMon) &> aMon) <|>
   (atom!(bTue + 1 ≤ gbTue) &> aMon) <|> (atom!(gbTue + 1 ≤ bTue) &> aMon) <|>
   (atom!(bWed + 1 ≤ gbWed) &> aMon) <|> (atom!(gbWed + 1 ≤ bWed) &> aMon) <|>
   (atom!(bThu + 1 ≤ gbThu) &> aMon) <|> (atom!(gbThu + 1 ≤ bThu) &> aMon) <|>
   (atom!(cMon + 1 ≤ gcMon) &> aMon) <|> (atom!(gcMon + 1 ≤ cMon) &> aMon) <|>
   (atom!(cTue + 1 ≤ gcTue) &> aMon) <|> (atom!(gcTue + 1 ≤ cTue) &> aMon) <|>
   (atom!(cWed + 1 ≤ gcWed) &> aMon) <|> (atom!(gcWed + 1 ≤ cWed) &> aMon) <|>
   (atom!(cThu + 1 ≤ gcThu) &> aMon) <|> (atom!(gcThu + 1 ≤ cThu) &> aMon))
set_option maxHeartbeats 1000000 in
#logic_graph other public gaMon gaTue gaWed gaThu gbMon gbTue gbWed gbThu gcMon gcTue gcWed gcThu
  needMon needTue needWed needThu ada ben cyn budget
  laMon laTue laWed laThu lbMon lbTue lbWed lbThu lcMon lcTue lcWed lcThu
  maMon maTue maWed maThu mbMon mbTue mbWed mbThu mcMon mcTue mcWed mcThu
set_option maxHeartbeats 1000000 in
#logic_neg_table other rules [guardAtom, letFree, guardsClash, alternatives, freeN]

def runHours : RunReport adaHours.ctx adaHours.L := ⟨0, Cleap.Bridge.defaultSchedule, 2⟩
def runOther : RunReport other.ctx other.L := ⟨0, Cleap.Bridge.defaultSchedule, 2⟩

/-- Can Ada have `h` hours in all? -/
noncomputable def hours (d : Desk) (h : Nat) := adaHours.reply ⟨d.input, .ofNat h, .ofNat h, none, false⟩ runHours

noncomputable def another (d : Desk) (p : Hours) :=
  other.replyAny (Request.any (other.input p.aMon p.aTue p.aWed p.aThu p.bMon p.bTue p.bWed p.bThu p.cMon p.cTue p.cWed p.cThu
    d.needMon d.needTue d.needWed d.needThu d.ada d.ben d.cyn d.budget
    d.least.aMon d.least.aTue d.least.aWed d.least.aThu d.least.bMon d.least.bTue d.least.bWed d.least.bThu d.least.cMon d.least.cTue d.least.cWed d.least.cThu
    d.most.aMon d.most.aTue d.most.aWed d.most.aThu d.most.bMon d.most.bTue d.most.bWed d.most.bThu d.most.cMon d.most.cTue d.most.cWed d.most.cThu)) runOther

/-! ## A choice after guards

Thursday alone: either Ada opens with at least one hour, or Ben works at least four. **`loose` lacks the brackets**, and then its second alternative has no guard but its own. -/

@[logic] def tight : N :=
  let need : N := free; let ma : N := free; let mb : N := free; let a : N := free; let b : N := free
  atom!(a ≤ ma) &> atom!(b ≤ mb) &> atom!(need ≤ a + b) &> ((atom!(1 ≤ a) &> b) <|> (atom!(4 ≤ b) &> b))
#logic_graph tight public need ma mb
#logic_neg_table tight rules [guardAtom, letFree, guardsClash, alternatives]
def runTight : RunReport tight.ctx tight.L := ⟨0, Cleap.Bridge.defaultSchedule, 2⟩

set_option linter.cleap.choiceScope false in
@[logic] def loose : N :=
  let need : N := free; let ma : N := free; let mb : N := free; let a : N := free; let b : N := free
  atom!(a ≤ ma) &> atom!(b ≤ mb) &> atom!(need ≤ a + b) &> atom!(1 ≤ a) &> b <|> atom!(4 ≤ b) &> b
#logic_graph loose public need ma mb
#logic_neg_table loose rules [guardAtom, letFree, guardsClash, alternatives]
def runLoose : RunReport loose.ctx loose.L := ⟨0, Cleap.Bridge.defaultSchedule, 2⟩

end LU3Repeat
