import Cleap.Bridge.AddRefRec
import Cleap.Bridge.M202Find

/-! The queries of step M202, written by `measure.py`. -/

open Cleap.Std (N)
open Cleap.Bridge Cleap.Bridge.NegTable

namespace M202.Held

@[logic] def once : N :=
  let need : N := free
  let y : N := (let z : N := free; atom!(need ≤ z) &> atom!(z ≤ 4) &> z); N.succ y
#logic_graph once public need
#logic_neg_table once rules [guardAtom, letFree, guardsClash, alternatives, parity, freeN]

@[logic] def twice : N :=
  let need : N := free
  let y : N := (let z : N := free; atom!(need ≤ z) &> atom!(z ≤ 4) &> z); Cleap.Std.add y y
#logic_graph twice public need
#logic_neg_table twice rules [guardAtom, letFree, guardsClash, alternatives, parity, freeN]

@[logic] def pair : N :=
  let need : N := free
  let y : N := (let z : N := free; let w : N := free; atom!(4 * z + 6 * w = need) &> Cleap.Std.add z w); Cleap.Std.add y y
#logic_graph pair public need
#logic_neg_table pair rules [guardAtom, letFree, guardsClash, alternatives, parity, freeN]

@[logic] def guarded : N :=
  let need : N := free
  let b : N := free; let y : N := (let z : N := free; atom!(need ≤ z) &> atom!(z ≤ 4) &> z); atom!(b + y = 6) &> atom!(y ≤ b) &> b
#logic_graph guarded public need
#logic_neg_table guarded rules [guardAtom, letFree, guardsClash, alternatives, parity, freeN]

@[logic] def two : N :=
  let need : N := free
  let y : N := (let z : N := free; atom!(need ≤ z) &> atom!(z ≤ 4) &> z); let w : N := (let z : N := free; atom!(need ≤ z) &> atom!(z ≤ 4) &> z); Cleap.Std.add y w
#logic_graph two public need
#logic_neg_table two rules [guardAtom, letFree, guardsClash, alternatives, parity, freeN]

@[logic] def unequal : N :=
  let need : N := free
  let y : N := (let z : N := free; atom!(need ≤ z) &> atom!(z ≤ 4) &> z); let w : N := (let z : N := free; atom!(need ≤ z) &> atom!(z ≤ 4) &> z); atom!(y + 2 ≤ w) &> Cleap.Std.add y (Cleap.Std.add y w)
#logic_graph unequal public need
#logic_neg_table unequal rules [guardAtom, letFree, guardsClash, alternatives, parity, freeN]

@[logic] def chain : N :=
  let need : N := free
  let y : N := (let z : N := free; atom!(need ≤ z) &> atom!(z ≤ 4) &> z); let w : N := (let z : N := free; atom!(z + 1 ≤ y) &> Cleap.Std.add z y); Cleap.Std.add w y
#logic_graph chain public need
#logic_neg_table chain rules [guardAtom, letFree, guardsClash, alternatives, parity, freeN]

@[logic] def nested : N :=
  let need : N := free
  let y : N := (let w : N := (let z : N := free; atom!(need ≤ z) &> Cleap.Std.add z z); let z : N := free; atom!(w + z ≤ 9) &> N.succ (Cleap.Std.add w z)); Cleap.Std.add y y
#logic_graph nested public need
#logic_neg_table nested rules [guardAtom, letFree, guardsClash, alternatives, parity, freeN]

@[logic] def hidden : N :=
  let need : N := free
  let z : N := free; let y : N := (let z : N := free; atom!(need ≤ z) &> atom!(z ≤ 4) &> z); atom!(5 ≤ z) &> atom!(z ≤ 6) &> Cleap.Std.add z y
#logic_graph hidden public need
#logic_neg_table hidden rules [guardAtom, letFree, guardsClash, alternatives, parity, freeN]

@[logic] def outer : N :=
  let need : N := free
  let b : N := free; let y : N := (let z : N := free; atom!(z + need ≤ b) &> Cleap.Std.add z b); atom!(b ≤ 5) &> Cleap.Std.add y b
#logic_graph outer public need
#logic_neg_table outer rules [guardAtom, letFree, guardsClash, alternatives, parity, freeN]

@[logic] def beside : N :=
  let need : N := free
  (let y : N := (let z : N := free; atom!(need ≤ z) &> atom!(z ≤ 4) &> z); Cleap.Std.add y y) <|> (let z : N := free; atom!(z + 3 = need) &> z)
#logic_graph beside public need
#logic_neg_table beside rules [guardAtom, letFree, guardsClash, alternatives, parity, freeN]

@[logic] def inside : N :=
  let need : N := free
  let y : N := ((let z : N := free; atom!(need ≤ z) &> atom!(z ≤ 4) &> z) <|> (let z : N := free; atom!(z = need + 5) &> z)); Cleap.Std.add y y
#logic_graph inside public need
#logic_neg_table inside rules [guardAtom, letFree, guardsClash, alternatives, parity, freeN]

@[logic] def partner : N :=
  let need : N := free
  let b : N := free; (atom!(need ≤ b) &> atom!(b ≤ 20) &> (match b with | .zero => N.succ .zero | .succ w => w)) <|> (let y : N := (let z : N := free; atom!(need ≤ z) &> atom!(z ≤ 4) &> z); Cleap.Std.add y y)
#logic_graph partner public need
#logic_neg_table partner rules [guardAtom, letFree, guardsClash, alternatives, parity, freeN]

@[logic] def idle : N :=
  let need : N := free
  (let b : N := free; let y : N := (let z : N := free; atom!(z + 1 ≤ z) &> z); atom!(b = need) &> b) <|> (let y : N := (let z : N := free; atom!(need ≤ z) &> atom!(z ≤ 4) &> z); Cleap.Std.add y y)
#logic_graph idle public need
#logic_neg_table idle rules [guardAtom, letFree, guardsClash, alternatives, parity, freeN]

@[logic] def value : N :=
  let need : N := free
  let y : N := (let b : N := free; atom!(need ≤ b) &> atom!(b ≤ 6) &> (match b with | .zero => N.succ .zero | .succ w => w)); Cleap.Std.add y y
#logic_graph value public need
#logic_neg_table value rules [guardAtom, letFree, guardsClash, alternatives, parity, freeN]

@[logic] def unsure : N :=
  let need : N := free
  let b : N := free; let y : N := (let z : N := free; atom!(need ≤ z) &> atom!(z ≤ 4) &> z); atom!(b = need) &> (match b with | .zero => y | .succ w => w)
#logic_graph unsure public need
#logic_neg_table unsure rules [guardAtom, letFree, guardsClash, alternatives, parity, freeN]

@[logic] def nine : N :=
  let need : N := free
  let y : N := (let z : N := free; atom!(need ≤ z) &> atom!(z ≤ 4) &> z); Cleap.Std.add y y <|> (atom!(y = 0) &> y <|> (atom!(y = 1) &> y <|> (atom!(y = 2) &> y <|> (atom!(y = 3) &> y <|> (atom!(y = 4) &> y <|> (atom!(y = 5) &> y <|> (atom!(y = 6) &> y <|> (atom!(y = 7) &> y))))))))
#logic_graph nine public need
#logic_neg_table nine rules [guardAtom, letFree, guardsClash, alternatives, parity, freeN]

@[logic] def easy_ABH : N :=
  let need : N := free
  let a : N := free; let b : N := free; let x : N := free
  (atom!(need ≤ a) &> atom!(a ≤ 3) &> Cleap.Std.add a a) <|>
    ((atom!(need ≤ 2 * a) &> atom!(a ≤ 5) &> atom!(b ≤ 2) &> N.succ (Cleap.Std.add a b)) <|>
    ((let y : N := (let z : N := free; atom!(need ≤ 3 * z) &> atom!(z ≤ 7) &> z); Cleap.Std.add y y)))
#logic_graph easy_ABH public need
#logic_neg_table easy_ABH rules [guardAtom, letFree, guardsClash, alternatives, parity, freeN]

@[logic] def easy_AHB : N :=
  let need : N := free
  let a : N := free; let b : N := free; let x : N := free
  (atom!(need ≤ a) &> atom!(a ≤ 3) &> Cleap.Std.add a a) <|>
    ((let y : N := (let z : N := free; atom!(need ≤ 3 * z) &> atom!(z ≤ 7) &> z); Cleap.Std.add y y) <|>
    ((atom!(need ≤ 2 * a) &> atom!(a ≤ 5) &> atom!(b ≤ 2) &> N.succ (Cleap.Std.add a b))))
#logic_graph easy_AHB public need
#logic_neg_table easy_AHB rules [guardAtom, letFree, guardsClash, alternatives, parity, freeN]

@[logic] def easy_BAH : N :=
  let need : N := free
  let a : N := free; let b : N := free; let x : N := free
  (atom!(need ≤ 2 * a) &> atom!(a ≤ 5) &> atom!(b ≤ 2) &> N.succ (Cleap.Std.add a b)) <|>
    ((atom!(need ≤ a) &> atom!(a ≤ 3) &> Cleap.Std.add a a) <|>
    ((let y : N := (let z : N := free; atom!(need ≤ 3 * z) &> atom!(z ≤ 7) &> z); Cleap.Std.add y y)))
#logic_graph easy_BAH public need
#logic_neg_table easy_BAH rules [guardAtom, letFree, guardsClash, alternatives, parity, freeN]

@[logic] def easy_BHA : N :=
  let need : N := free
  let a : N := free; let b : N := free; let x : N := free
  (atom!(need ≤ 2 * a) &> atom!(a ≤ 5) &> atom!(b ≤ 2) &> N.succ (Cleap.Std.add a b)) <|>
    ((let y : N := (let z : N := free; atom!(need ≤ 3 * z) &> atom!(z ≤ 7) &> z); Cleap.Std.add y y) <|>
    ((atom!(need ≤ a) &> atom!(a ≤ 3) &> Cleap.Std.add a a)))
#logic_graph easy_BHA public need
#logic_neg_table easy_BHA rules [guardAtom, letFree, guardsClash, alternatives, parity, freeN]

@[logic] def easy_HAB : N :=
  let need : N := free
  let a : N := free; let b : N := free; let x : N := free
  (let y : N := (let z : N := free; atom!(need ≤ 3 * z) &> atom!(z ≤ 7) &> z); Cleap.Std.add y y) <|>
    ((atom!(need ≤ a) &> atom!(a ≤ 3) &> Cleap.Std.add a a) <|>
    ((atom!(need ≤ 2 * a) &> atom!(a ≤ 5) &> atom!(b ≤ 2) &> N.succ (Cleap.Std.add a b))))
#logic_graph easy_HAB public need
#logic_neg_table easy_HAB rules [guardAtom, letFree, guardsClash, alternatives, parity, freeN]

@[logic] def easy_HBA : N :=
  let need : N := free
  let a : N := free; let b : N := free; let x : N := free
  (let y : N := (let z : N := free; atom!(need ≤ 3 * z) &> atom!(z ≤ 7) &> z); Cleap.Std.add y y) <|>
    ((atom!(need ≤ 2 * a) &> atom!(a ≤ 5) &> atom!(b ≤ 2) &> N.succ (Cleap.Std.add a b)) <|>
    ((atom!(need ≤ a) &> atom!(a ≤ 3) &> Cleap.Std.add a a)))
#logic_graph easy_HBA public need
#logic_neg_table easy_HBA rules [guardAtom, letFree, guardsClash, alternatives, parity, freeN]

@[logic] def hard_EH : N :=
  let need : N := free
  let a : N := free; let b : N := free; let x : N := free
  (atom!(4 * a + 6 * b = need) &> Cleap.Std.add a b) <|>
    ((let y : N := (let z : N := free; atom!(need ≤ 3 * z) &> atom!(z ≤ 7) &> z); Cleap.Std.add y y))
#logic_graph hard_EH public need
#logic_neg_table hard_EH rules [guardAtom, letFree, guardsClash, alternatives, parity, freeN]

@[logic] def hard_HE : N :=
  let need : N := free
  let a : N := free; let b : N := free; let x : N := free
  (let y : N := (let z : N := free; atom!(need ≤ 3 * z) &> atom!(z ≤ 7) &> z); Cleap.Std.add y y) <|>
    ((atom!(4 * a + 6 * b = need) &> Cleap.Std.add a b))
#logic_graph hard_HE public need
#logic_neg_table hard_HE rules [guardAtom, letFree, guardsClash, alternatives, parity, freeN]

@[logic] def hard_SH : N :=
  let need : N := free
  let a : N := free; let b : N := free; let x : N := free
  (atom!(need ≤ a + b) &> atom!(a + b ≤ 9) &> atom!(b ≤ 2 * a) &> atom!(2 * a ≤ b + 1) &> Cleap.Std.add a (Cleap.Std.add a b)) <|>
    ((let y : N := (let z : N := free; atom!(need ≤ 3 * z) &> atom!(z ≤ 7) &> z); Cleap.Std.add y y))
#logic_graph hard_SH public need
#logic_neg_table hard_SH rules [guardAtom, letFree, guardsClash, alternatives, parity, freeN]

@[logic] def hard_HS : N :=
  let need : N := free
  let a : N := free; let b : N := free; let x : N := free
  (let y : N := (let z : N := free; atom!(need ≤ 3 * z) &> atom!(z ≤ 7) &> z); Cleap.Std.add y y) <|>
    ((atom!(need ≤ a + b) &> atom!(a + b ≤ 9) &> atom!(b ≤ 2 * a) &> atom!(2 * a ≤ b + 1) &> Cleap.Std.add a (Cleap.Std.add a b)))
#logic_graph hard_HS public need
#logic_neg_table hard_HS rules [guardAtom, letFree, guardsClash, alternatives, parity, freeN]

@[logic] def two_AMH : N :=
  let need : N := free
  let a : N := free; let b : N := free; let x : N := free
  (atom!(need ≤ a) &> atom!(a ≤ 3) &> Cleap.Std.add a a) <|>
    ((atom!(need ≤ b) &> atom!(b ≤ 20) &> (match b with | .zero => N.succ .zero | .succ w => w)) <|>
    ((let y : N := (let z : N := free; atom!(need ≤ 3 * z) &> atom!(z ≤ 7) &> z); Cleap.Std.add y y)))
#logic_graph two_AMH public need
#logic_neg_table two_AMH rules [guardAtom, letFree, guardsClash, alternatives, parity, freeN]

@[logic] def two_AHM : N :=
  let need : N := free
  let a : N := free; let b : N := free; let x : N := free
  (atom!(need ≤ a) &> atom!(a ≤ 3) &> Cleap.Std.add a a) <|>
    ((let y : N := (let z : N := free; atom!(need ≤ 3 * z) &> atom!(z ≤ 7) &> z); Cleap.Std.add y y) <|>
    ((atom!(need ≤ b) &> atom!(b ≤ 20) &> (match b with | .zero => N.succ .zero | .succ w => w))))
#logic_graph two_AHM public need
#logic_neg_table two_AHM rules [guardAtom, letFree, guardsClash, alternatives, parity, freeN]

@[logic] def two_MAH : N :=
  let need : N := free
  let a : N := free; let b : N := free; let x : N := free
  (atom!(need ≤ b) &> atom!(b ≤ 20) &> (match b with | .zero => N.succ .zero | .succ w => w)) <|>
    ((atom!(need ≤ a) &> atom!(a ≤ 3) &> Cleap.Std.add a a) <|>
    ((let y : N := (let z : N := free; atom!(need ≤ 3 * z) &> atom!(z ≤ 7) &> z); Cleap.Std.add y y)))
#logic_graph two_MAH public need
#logic_neg_table two_MAH rules [guardAtom, letFree, guardsClash, alternatives, parity, freeN]

@[logic] def two_MHA : N :=
  let need : N := free
  let a : N := free; let b : N := free; let x : N := free
  (atom!(need ≤ b) &> atom!(b ≤ 20) &> (match b with | .zero => N.succ .zero | .succ w => w)) <|>
    ((let y : N := (let z : N := free; atom!(need ≤ 3 * z) &> atom!(z ≤ 7) &> z); Cleap.Std.add y y) <|>
    ((atom!(need ≤ a) &> atom!(a ≤ 3) &> Cleap.Std.add a a)))
#logic_graph two_MHA public need
#logic_neg_table two_MHA rules [guardAtom, letFree, guardsClash, alternatives, parity, freeN]

@[logic] def two_HAM : N :=
  let need : N := free
  let a : N := free; let b : N := free; let x : N := free
  (let y : N := (let z : N := free; atom!(need ≤ 3 * z) &> atom!(z ≤ 7) &> z); Cleap.Std.add y y) <|>
    ((atom!(need ≤ a) &> atom!(a ≤ 3) &> Cleap.Std.add a a) <|>
    ((atom!(need ≤ b) &> atom!(b ≤ 20) &> (match b with | .zero => N.succ .zero | .succ w => w))))
#logic_graph two_HAM public need
#logic_neg_table two_HAM rules [guardAtom, letFree, guardsClash, alternatives, parity, freeN]

@[logic] def two_HMA : N :=
  let need : N := free
  let a : N := free; let b : N := free; let x : N := free
  (let y : N := (let z : N := free; atom!(need ≤ 3 * z) &> atom!(z ≤ 7) &> z); Cleap.Std.add y y) <|>
    ((atom!(need ≤ b) &> atom!(b ≤ 20) &> (match b with | .zero => N.succ .zero | .succ w => w)) <|>
    ((atom!(need ≤ a) &> atom!(a ≤ 3) &> Cleap.Std.add a a)))
#logic_graph two_HMA public need
#logic_neg_table two_HMA rules [guardAtom, letFree, guardsClash, alternatives, parity, freeN]

@[logic] def none_MH : N :=
  let need : N := free
  let a : N := free; let b : N := free; let x : N := free
  (atom!(need ≤ b) &> atom!(b ≤ 20) &> (match b with | .zero => N.succ .zero | .succ w => w)) <|>
    ((let y : N := (let z : N := free; atom!(need ≤ 3 * z) &> atom!(z ≤ 7) &> z); Cleap.Std.add y y))
#logic_graph none_MH public need
#logic_neg_table none_MH rules [guardAtom, letFree, guardsClash, alternatives, parity, freeN]

end M202.Held
