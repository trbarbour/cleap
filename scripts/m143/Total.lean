import Cleap.Bridge.LU3Client

/-! # Ada's hours in all, by a guard (step M143)

Step LU3's `adaHours` with one change: the total is an unknown of its own, and a guard says what it is. The result is then one unknown, which `#logic_neg_find` reads as it is today. -/

open Cleap.Std (N)
open Cleap.Bridge.NegTable
open Cleap.Bridge.LU3Client

namespace M143.Total

@[logic] def adaTotal : N :=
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
  let total : N := free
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
  atom!(aMon + aTue + aWed + aThu = total) &>
  total
set_option maxHeartbeats 1000000 in
#logic_graph adaTotal public needMon needTue needWed needThu ada ben cyn budget
  laMon laTue laWed laThu lbMon lbTue lbWed lbThu lcMon lcTue lcWed lcThu
  maMon maTue maWed maThu mbMon mbTue mbWed mbThu mcMon mcTue mcWed mcThu
set_option maxHeartbeats 1000000 in
#logic_neg_table adaTotal rules [guardAtom, letFree, valueClash, guardsClash]


def runTotal : RunReport adaTotal.ctx adaTotal.L := ⟨0, Cleap.Bridge.defaultSchedule, 2⟩

/-- Can Ada have `h` hours in all? -/
noncomputable def hours (d : Desk) (h : Nat) := adaTotal.reply ⟨d.input, .ofNat h, .ofNat h, none, false⟩ runTotal

end M143.Total
