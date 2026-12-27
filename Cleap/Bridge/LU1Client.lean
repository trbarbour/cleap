import Cleap.Bridge.AddRefRec
import Cleap.Bridge.GraphGenPair
import Cleap.Bridge.NegTableGen

/-!
# Cleap.Bridge.LU1Client: a week's work for two people (step LU1)

The next test of doc/LEAN-OUTLOOK.md; doc/reports/REPORT-LU1.md. Each day from Monday to Friday needs `need` hours of cover. Ada and Ben are each
free for some hours a day, and each works at most so many hours a week. **A plan says who works how many hours on which day.**

1. `Caps`, `Plan` and `Allowed` state the problem in ordinary Lean, without CLeaP.
2. `week`, `given` and `other` ask about it: is there a plan, is this one allowed, and is there one besides it?
3. `ask`, `check` and `another` put the questions to one week.

The answers are in `LU1Tests`, beside a list of all plans that doesn't use CLeaP.
-/

open Cleap.Std (N)
open Cleap.Bridge.NegTable

namespace Cleap.Bridge.LU1Client

/-! ## The problem -/

/-- What is known about the week, in hours. -/
structure Caps where
  need : Nat
  adaWeek : Nat
  benWeek : Nat
  (adaMon adaTue adaWed adaThu adaFri : Nat)
  (benMon benTue benWed benThu benFri : Nat)
/-- Who works how many hours on which day: `a` for Ada, `b` for Ben. -/
structure Plan where
  (aMon aTue aWed aThu aFri : Nat)
  (bMon bTue bWed bThu bFri : Nat)
/-- **The problem**: the plan `p` keeps to the hours of the week `c`. -/
structure Allowed (c : Caps) (p : Plan) : Prop where
  aMon : p.aMon ≤ c.adaMon
  bMon : p.bMon ≤ c.benMon
  dayMon : c.need ≤ p.aMon + p.bMon
  aTue : p.aTue ≤ c.adaTue
  bTue : p.bTue ≤ c.benTue
  dayTue : c.need ≤ p.aTue + p.bTue
  aWed : p.aWed ≤ c.adaWed
  bWed : p.bWed ≤ c.benWed
  dayWed : c.need ≤ p.aWed + p.bWed
  aThu : p.aThu ≤ c.adaThu
  bThu : p.bThu ≤ c.benThu
  dayThu : c.need ≤ p.aThu + p.bThu
  aFri : p.aFri ≤ c.adaFri
  bFri : p.bFri ≤ c.benFri
  dayFri : c.need ≤ p.aFri + p.bFri
  ada : p.aMon + p.aTue + p.aWed + p.aThu + p.aFri ≤ c.adaWeek
  ben : p.bMon + p.bTue + p.bWed + p.bThu + p.bFri ≤ c.benWeek

/-! ## The questions

The result is Ada's Monday, since a table answers for one number. The reply names the other nine. -/

/-- Is there a plan? -/
@[logic] def week : N :=
  let need : N := free; let adaWeek : N := free; let benWeek : N := free
  let adaMon : N := free; let adaTue : N := free; let adaWed : N := free; let adaThu : N := free; let adaFri : N := free
  let benMon : N := free; let benTue : N := free; let benWed : N := free; let benThu : N := free; let benFri : N := free
  let aMon : N := free; let aTue : N := free; let aWed : N := free; let aThu : N := free; let aFri : N := free
  let bMon : N := free; let bTue : N := free; let bWed : N := free; let bThu : N := free; let bFri : N := free
  atom!(aMon ≤ adaMon) &> atom!(bMon ≤ benMon) &> atom!(need ≤ aMon + bMon) &>
  atom!(aTue ≤ adaTue) &> atom!(bTue ≤ benTue) &> atom!(need ≤ aTue + bTue) &>
  atom!(aWed ≤ adaWed) &> atom!(bWed ≤ benWed) &> atom!(need ≤ aWed + bWed) &>
  atom!(aThu ≤ adaThu) &> atom!(bThu ≤ benThu) &> atom!(need ≤ aThu + bThu) &>
  atom!(aFri ≤ adaFri) &> atom!(bFri ≤ benFri) &> atom!(need ≤ aFri + bFri) &>
  atom!(aMon + aTue + aWed + aThu + aFri ≤ adaWeek) &>
  atom!(bMon + bTue + bWed + bThu + bFri ≤ benWeek) &>
  aMon
#logic_graph week public
  need adaWeek benWeek adaMon adaTue adaWed adaThu adaFri benMon benTue benWed benThu benFri
#logic_neg_table week rules [guardAtom, letFree, guardsClash, freeN]
def weekRun : RunReport week.ctx week.L := ⟨0, Cleap.Bridge.defaultSchedule, 2⟩

/-- Is this plan allowed? The plan is an input, and the rest is `week` again. -/
@[logic] def given : N :=
  let gaMon : N := free; let gaTue : N := free; let gaWed : N := free; let gaThu : N := free; let gaFri : N := free
  let gbMon : N := free; let gbTue : N := free; let gbWed : N := free; let gbThu : N := free; let gbFri : N := free
  let need : N := free; let adaWeek : N := free; let benWeek : N := free
  let adaMon : N := free; let adaTue : N := free; let adaWed : N := free; let adaThu : N := free; let adaFri : N := free
  let benMon : N := free; let benTue : N := free; let benWed : N := free; let benThu : N := free; let benFri : N := free
  let aMon : N := free; let aTue : N := free; let aWed : N := free; let aThu : N := free; let aFri : N := free
  let bMon : N := free; let bTue : N := free; let bWed : N := free; let bThu : N := free; let bFri : N := free
  atom!(aMon ≤ adaMon) &> atom!(bMon ≤ benMon) &> atom!(need ≤ aMon + bMon) &>
  atom!(aTue ≤ adaTue) &> atom!(bTue ≤ benTue) &> atom!(need ≤ aTue + bTue) &>
  atom!(aWed ≤ adaWed) &> atom!(bWed ≤ benWed) &> atom!(need ≤ aWed + bWed) &>
  atom!(aThu ≤ adaThu) &> atom!(bThu ≤ benThu) &> atom!(need ≤ aThu + bThu) &>
  atom!(aFri ≤ adaFri) &> atom!(bFri ≤ benFri) &> atom!(need ≤ aFri + bFri) &>
  atom!(aMon + aTue + aWed + aThu + aFri ≤ adaWeek) &>
  atom!(bMon + bTue + bWed + bThu + bFri ≤ benWeek) &>
  atom!(aMon = gaMon) &> atom!(aTue = gaTue) &> atom!(aWed = gaWed) &> atom!(aThu = gaThu) &> atom!(aFri = gaFri) &>
  atom!(bMon = gbMon) &> atom!(bTue = gbTue) &> atom!(bWed = gbWed) &> atom!(bThu = gbThu) &> atom!(bFri = gbFri) &> aMon
#logic_graph given public
  gaMon gaTue gaWed gaThu gaFri gbMon gbTue gbWed gbThu gbFri need adaWeek benWeek adaMon adaTue adaWed adaThu
  adaFri benMon benTue benWed benThu benFri
#logic_neg_table given rules [guardAtom, letFree, guardsClash, freeN]
def givenRun : RunReport given.ctx given.L := ⟨0, Cleap.Bridge.defaultSchedule, 2⟩

/-- Is there a plan besides this one? It differs somewhere, by an hour less or an hour more. **The brackets around the choices matter**:
without them the guards belong to the first choice alone. -/
@[logic] def other : N :=
  let gaMon : N := free; let gaTue : N := free; let gaWed : N := free; let gaThu : N := free; let gaFri : N := free
  let gbMon : N := free; let gbTue : N := free; let gbWed : N := free; let gbThu : N := free; let gbFri : N := free
  let need : N := free; let adaWeek : N := free; let benWeek : N := free
  let adaMon : N := free; let adaTue : N := free; let adaWed : N := free; let adaThu : N := free; let adaFri : N := free
  let benMon : N := free; let benTue : N := free; let benWed : N := free; let benThu : N := free; let benFri : N := free
  let aMon : N := free; let aTue : N := free; let aWed : N := free; let aThu : N := free; let aFri : N := free
  let bMon : N := free; let bTue : N := free; let bWed : N := free; let bThu : N := free; let bFri : N := free
  atom!(aMon ≤ adaMon) &> atom!(bMon ≤ benMon) &> atom!(need ≤ aMon + bMon) &>
  atom!(aTue ≤ adaTue) &> atom!(bTue ≤ benTue) &> atom!(need ≤ aTue + bTue) &>
  atom!(aWed ≤ adaWed) &> atom!(bWed ≤ benWed) &> atom!(need ≤ aWed + bWed) &>
  atom!(aThu ≤ adaThu) &> atom!(bThu ≤ benThu) &> atom!(need ≤ aThu + bThu) &>
  atom!(aFri ≤ adaFri) &> atom!(bFri ≤ benFri) &> atom!(need ≤ aFri + bFri) &>
  atom!(aMon + aTue + aWed + aThu + aFri ≤ adaWeek) &>
  atom!(bMon + bTue + bWed + bThu + bFri ≤ benWeek) &>
  ((atom!(aMon + 1 ≤ gaMon) &> aMon) <|> (atom!(gaMon + 1 ≤ aMon) &> aMon) <|>
   (atom!(aTue + 1 ≤ gaTue) &> aMon) <|> (atom!(gaTue + 1 ≤ aTue) &> aMon) <|>
   (atom!(aWed + 1 ≤ gaWed) &> aMon) <|> (atom!(gaWed + 1 ≤ aWed) &> aMon) <|>
   (atom!(aThu + 1 ≤ gaThu) &> aMon) <|> (atom!(gaThu + 1 ≤ aThu) &> aMon) <|>
   (atom!(aFri + 1 ≤ gaFri) &> aMon) <|> (atom!(gaFri + 1 ≤ aFri) &> aMon) <|>
   (atom!(bMon + 1 ≤ gbMon) &> aMon) <|> (atom!(gbMon + 1 ≤ bMon) &> aMon) <|>
   (atom!(bTue + 1 ≤ gbTue) &> aMon) <|> (atom!(gbTue + 1 ≤ bTue) &> aMon) <|>
   (atom!(bWed + 1 ≤ gbWed) &> aMon) <|> (atom!(gbWed + 1 ≤ bWed) &> aMon) <|>
   (atom!(bThu + 1 ≤ gbThu) &> aMon) <|> (atom!(gbThu + 1 ≤ bThu) &> aMon) <|>
   (atom!(bFri + 1 ≤ gbFri) &> aMon) <|> (atom!(gbFri + 1 ≤ bFri) &> aMon))
#logic_graph other public
  gaMon gaTue gaWed gaThu gaFri gbMon gbTue gbWed gbThu gbFri need adaWeek benWeek adaMon adaTue adaWed adaThu
  adaFri benMon benTue benWed benThu benFri
#logic_neg_table other rules [guardAtom, letFree, guardsClash, alternatives, freeN]
def otherRun : RunReport other.ctx other.L := ⟨0, Cleap.Bridge.defaultSchedule, 2⟩

/-! ## The questions about one week -/

noncomputable def ask (c : Caps) :=
  week.replyAny (Request.any (week.input
    c.need c.adaWeek c.benWeek c.adaMon c.adaTue c.adaWed c.adaThu c.adaFri c.benMon c.benTue c.benWed c.benThu c.benFri)) weekRun
noncomputable def check (c : Caps) (p : Plan) :=
  given.replyAny (Request.any (given.input
    p.aMon p.aTue p.aWed p.aThu p.aFri p.bMon p.bTue p.bWed p.bThu p.bFri
    c.need c.adaWeek c.benWeek c.adaMon c.adaTue c.adaWed c.adaThu c.adaFri c.benMon c.benTue c.benWed c.benThu c.benFri)) givenRun
noncomputable def another (c : Caps) (p : Plan) :=
  other.replyAny (Request.any (other.input
    p.aMon p.aTue p.aWed p.aThu p.aFri p.bMon p.bTue p.bWed p.bThu p.bFri
    c.need c.adaWeek c.benWeek c.adaMon c.adaTue c.adaWed c.adaThu c.adaFri c.benMon c.benTue c.benWed c.benThu c.benFri)) otherRun

end Cleap.Bridge.LU1Client
