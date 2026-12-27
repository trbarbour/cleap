import Cleap.Bridge.NegFind
import Cleap.Bridge.AddRefRec
import Cleap.Bridge.GraphGenPair

/-!
# Cleap.Bridge.LU3Client: a desk for three people over four days (step LU3)

doc/reports/REPORT-LU3.md. Each day needs its own number of hours. Ada, Ben and Cyn are free for some hours a day, each works at most so many hours in all, some assignments are fixed, and there is
a budget: Ada's hour costs 3, the others' cost 2.

**Each hour count has a least and a most.** So one query is enough for a fixed assignment (both are the same), for a question about one value, and for a plan besides a given one (`Desk.less?`, `Desk.more`).
-/

open Cleap.Std (N)
open Cleap.Bridge.NegTable

namespace Cleap.Bridge.LU3Client

/-! ## The problem -/

/-- Hours of each person on each day: `a` for Ada, `b` for Ben, `c` for Cyn. -/
structure Hours where
  (aMon aTue aWed aThu : Nat)
  (bMon bTue bWed bThu : Nat)
  (cMon cTue cWed cThu : Nat)
  deriving Repr, DecidableEq

structure Desk where
  (needMon needTue needWed needThu : Nat)
  (ada ben cyn : Nat)
  budget : Nat
  least : Hours
  most : Hours

/-! ## The question

Is there a plan? The result is Ada's Monday, and the reply names the other hours. -/

@[logic] def desk : N :=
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
  aMon
#logic_graph desk public needMon needTue needWed needThu ada ben cyn budget
  laMon laTue laWed laThu lbMon lbTue lbWed lbThu lcMon lcTue lcWed lcThu
  maMon maTue maWed maThu mbMon mbTue mbWed mbThu mcMon mcTue mcWed mcThu
#logic_neg_table desk rules [guardAtom, letFree, guardsClash, freeN]
def run : RunReport desk.ctx desk.L := ⟨0, Cleap.Bridge.defaultSchedule, 2⟩

/-- The desk as the query's input. **By name**: an unknown name is refused, and the order doesn't matter. -/
def Desk.input (d : Desk) := desk.input (needMon := d.needMon) (needTue := d.needTue) (needWed := d.needWed) (needThu := d.needThu)
  (ada := d.ada) (ben := d.ben) (cyn := d.cyn) (budget := d.budget)
  (laMon := d.least.aMon) (laTue := d.least.aTue) (laWed := d.least.aWed) (laThu := d.least.aThu)
  (lbMon := d.least.bMon) (lbTue := d.least.bTue) (lbWed := d.least.bWed) (lbThu := d.least.bThu)
  (lcMon := d.least.cMon) (lcTue := d.least.cTue) (lcWed := d.least.cWed) (lcThu := d.least.cThu)
  (maMon := d.most.aMon) (maTue := d.most.aTue) (maWed := d.most.aWed) (maThu := d.most.aThu)
  (mbMon := d.most.bMon) (mbTue := d.most.bTue) (mbWed := d.most.bWed) (mbThu := d.most.bThu)
  (mcMon := d.most.cMon) (mcTue := d.most.cTue) (mcWed := d.most.cWed) (mcThu := d.most.cThu)

/-- Is there a plan? -/
noncomputable def Desk.plan (d : Desk) := desk.replyAny (Request.any d.input) run

/-- Is there a plan with so many hours for Ada on Monday? -/
noncomputable def Desk.adaMonday (d : Desk) (h : Nat) := desk.reply ⟨d.input, .ofNat h, .ofNat h, none, false⟩ run

/-! ## A plan besides a given one, without another query

It differs in one of the twelve numbers, by an hour less or an hour more. Each case is the same desk with one bound moved, so there are 24 requests and no choice in the query. -/

def Hours.toList (h : Hours) : List Nat := [h.aMon, h.aTue, h.aWed, h.aThu, h.bMon, h.bTue, h.bWed, h.bThu, h.cMon, h.cTue, h.cWed, h.cThu]
def Hours.ofFn (f : Nat → Nat) : Hours := ⟨f 0, f 1, f 2, f 3, f 4, f 5, f 6, f 7, f 8, f 9, f 10, f 11⟩
def Hours.at (h : Hours) (i : Nat) : Nat := h.toList.getD i 0

/-- The desk where hour count `i` is less than in `p`, or more. Less than nothing is no desk. -/
def Desk.less? (d : Desk) (p : Hours) (i : Nat) : Option Desk :=
  if p.at i = 0 then none else some { d with most := .ofFn fun j => if j = i then min (d.most.at j) (p.at i - 1) else d.most.at j }
def Desk.more (d : Desk) (p : Hours) (i : Nat) : Desk := { d with least := .ofFn fun j => if j = i then max (d.least.at j) (p.at i + 1) else d.least.at j }

/-! ## The desk -/

def base : Desk where
  needMon := 6; needTue := 4; needWed := 7; needThu := 5
  ada := 9; ben := 8; cyn := 8; budget := 52
  least := ⟨0, 0, 0, 0,  0, 0, 3, 0,  0, 0, 0, 0⟩
  most  := ⟨4, 3, 4, 2,  3, 0, 3, 4,  2, 4, 3, 2⟩

/-! ## A table that leaves a rule out: the whole problem again, too -/

@[logic] def deskBare : N :=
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
  aMon
#logic_graph deskBare public needMon needTue needWed needThu ada ben cyn budget
  laMon laTue laWed laThu lbMon lbTue lbWed lbThu lcMon lcTue lcWed lcThu
  maMon maTue maWed maThu mbMon mbTue mbWed mbThu mcMon mcTue mcWed mcThu
#logic_neg_table deskBare rules [guardAtom, letFree]
def runBare : RunReport deskBare.ctx deskBare.L := ⟨0, Cleap.Bridge.defaultSchedule, 2⟩
noncomputable def Desk.bare (d : Desk) := deskBare.replyAny (Request.any d.input) runBare

end Cleap.Bridge.LU3Client
