import Cleap.Bridge.PairComplete
import Cleap.Bridge.PairRec
library_module bridge

/-!
# Cleap.Bridge.NoAtomRules: a program without atoms, structurally (step B7, B7.2)

doc/TASK-B7.md Y2, H4. A query whose program never posts an atom has an empty log on every path,
so its coverage needs growth of resources alone (`covered_of_pairing_noAtom`, step B6). Step B6
took the premise `q.noAtom : ∀ n, NoAtom (q.R.run n root)` from a hand line. Here are the rules the
generator uses to prove it, one per reference construct of a generated pairing's target `q.T`
(`Cleap.Meta.PairTarget`), in the same shape as the support rules (`Supp`): the constructors of
`NoAtom`, a binary choice, the reference recursion and the reference case. A guard over an atom
(`ensure.L (linAtom …)`) has no rule: the proof fails there, which is how a wrong classification
is caught (Y2: the reader's classification only triggers the attempt).
-/

namespace Cleap.Bridge.NoAtomRules

open KicsLean (ID)
open KicsLean.N.L (NoAtom)
open Cleap.Bridge.PairRec (recG recL)
open Cleap.Bridge.PVal (caseG caseL)

/-- A binary program choice of two terms without atoms has none. -/
theorem choice2 {c : ID} {a b : Unit → KicsLean.N.L} (ha : NoAtom (a ())) (hb : NoAtom (b ())) :
    NoAtom (Cleap.choice2 c a b) :=
  .choice fun
    | 0 => ha
    | 1 => hb
    | _ + 2 => .fail

/-- Narrowing a hole with a continuation that keeps terms without atoms. -/
theorem narrow {i : ID} {k : KicsLean.N.L → KicsLean.N.L} (hk : ∀ p, NoAtom p → NoAtom (k p)) :
    NoAtom (KicsLean.N.L.narrow i k) :=
  .choice fun
    | 0 => hk _ .zero
    | 1 => hk _ (.succ .hole)
    | _ + 2 => .fail

theorem recG_noAtom {k : KicsLean.N.L → KicsLean.N.L} {z : KicsLean.N.L}
    {st : KicsLean.N.L → KicsLean.N.L → KicsLean.N.L} (hk : ∀ p, NoAtom p → NoAtom (k p))
    (hz : NoAtom z) (hst : ∀ p q, NoAtom p → NoAtom q → NoAtom (st p q)) :
    ∀ {x : KicsLean.N.L}, NoAtom x → NoAtom (recG k z st x)
  | _, .zero => hz
  | _, .succ hp => hst _ _ hp (recG_noAtom hk hz hst hp)
  | _, .choice ha => .choice fun j => recG_noAtom hk hz hst (ha j)
  | _, .fail => .fail
  | _, .hole => narrow hk
  | _, .guard hx => .guard (recG_noAtom hk hz hst hx)
  | _, .cut => .cut

/-- **The reference recursion** keeps terms without atoms. -/
theorem recL {tz : Nat → KicsLean.N.L} {st : Nat → KicsLean.N.L → KicsLean.N.L → KicsLean.N.L}
    (hzs : ∀ n, NoAtom (tz n)) (hfs : ∀ n p q, NoAtom p → NoAtom q → NoAtom (st n p q)) :
    ∀ (n : Nat) {x : KicsLean.N.L}, NoAtom x → NoAtom (recL tz st n x)
  | 0, _, h => recG_noAtom (fun _ _ => .cut) (hzs 0) (hfs 0) h
  | n + 1, _, h => recG_noAtom (fun _ hy => recL hzs hfs n hy) (hzs _) (hfs _) h

theorem caseG_noAtom {k : KicsLean.N.L → KicsLean.N.L} {z : KicsLean.N.L}
    {f : KicsLean.N.L → KicsLean.N.L} (hk : ∀ p, NoAtom p → NoAtom (k p)) (hz : NoAtom z)
    (hf : ∀ p, NoAtom p → NoAtom (f p)) : ∀ {x : KicsLean.N.L}, NoAtom x → NoAtom (caseG k z f x)
  | _, .zero => hz
  | _, .succ hx => hf _ hx
  | _, .choice ha => .choice fun j => caseG_noAtom hk hz hf (ha j)
  | _, .fail => .fail
  | _, .hole => narrow hk
  | _, .guard hx => .guard (caseG_noAtom hk hz hf hx)
  | _, .cut => .cut

/-- **The reference case** keeps terms without atoms. -/
theorem caseL {tz : KicsLean.N.L} {tf : KicsLean.N.L → KicsLean.N.L} (hz : NoAtom tz)
    (hf : ∀ p, NoAtom p → NoAtom (tf p)) :
    ∀ (n : Nat) {t : KicsLean.N.L}, NoAtom t → NoAtom (caseL n tz tf t)
  | 0, _, h => caseG_noAtom (fun _ _ => .cut) hz hf h
  | n + 1, _, h => caseG_noAtom (fun _ hx => caseL hz hf n hx) hz hf h

/-! ## Pins -/

/-- info: 'Cleap.Bridge.NoAtomRules.recL' does not depend on any axioms -/
#guard_msgs in #print axioms recL
/-- info: 'Cleap.Bridge.NoAtomRules.caseL' does not depend on any axioms -/
#guard_msgs in #print axioms caseL
/-- info: 'Cleap.Bridge.NoAtomRules.choice2' does not depend on any axioms -/
#guard_msgs in #print axioms choice2

end Cleap.Bridge.NoAtomRules
