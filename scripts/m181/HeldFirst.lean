import Cleap.Bridge.AddRefRec
import Cleap.Bridge.NegFind

/-! # The held-out queries of step M181, written by `held.py`. -/

open Cleap.Std (N)
open Cleap.Bridge Cleap.Bridge.NegTable

namespace M181.Held

@[logic] def drawn0 : N :=
  let p : N := free; let a : N := free; let b : N := free; let c : N := free; let d : N := free; let e : N := free; let f : N := free; let g : N := free
  atom!(14 + p ≤ 2 * a) &> atom!(6 * g ≤ 2 * b + 4 * c + 1) &> atom!(6 * a ≤ 7 * b + 7 * f + 3 * g + 4) &> atom!(5 ≤ c + e + 2 * g) &> atom!(4 * d + 6 * g + 14 ≤ 4 * a + 5 * b) &> atom!(3 * a + b + 2 * g ≤ 6 * f + 3) &> atom!(0 ≤ 3 * g + 5) &> atom!(3 * c ≤ 3 * d + 5 * e + 5 * f + 14) &> atom!(6 * c ≤ 7 * b + 4 * d + 15) &> atom!(4 * a + 3 * f + 9 ≤ 7 * b) &> atom!(15 ≤ 7 * f) &> Cleap.Std.add a g
#logic_graph drawn0 public p
#logic_neg_table drawn0 rules [guardAtom, letFree, guardsClash]

@[logic] def drawn1 : N :=
  let p : N := free; let a : N := free; let b : N := free; let c : N := free; let d : N := free; let e : N := free; let f : N := free; let g : N := free
  atom!(5 * b + 6 + p ≤ 2 * c + 7 * e) &> atom!(4 * e ≤ 7) &> atom!(3 * b + d + 5 * e + 14 ≤ 5 * a) &> atom!(c + 4 * d ≤ 5 * g + 9) &> atom!(4 * b + f ≤ 2) &> atom!(a ≤ 7 * b + 6 * d + 4 * e + 7) &> atom!(a + 14 ≤ 3 * f) &> atom!(6 * g + 10 ≤ 6 * c) &> atom!(5 * c + 2 * d ≤ 5 * b + 5) &> atom!(6 * d + 3 * f ≤ e + 3 * g + 4) &> atom!(g ≤ a + 3 * b + 4 * f + 1) &> atom!(0 ≤ 7 * d) &> Cleap.Std.add a g
#logic_graph drawn1 public p
#logic_neg_table drawn1 rules [guardAtom, letFree, guardsClash]

@[logic] def drawn2 : N :=
  let p : N := free; let a : N := free; let b : N := free; let c : N := free; let d : N := free; let e : N := free; let f : N := free
  atom!(6 * a + 7 * f + 9 + p ≤ d) &> atom!(0 ≤ b + 1) &> atom!(14 ≤ 3 * a) &> atom!(4 * d + 4 ≤ 5 * a + 3 * e) &> atom!(4 * d + 12 ≤ c + f) &> atom!(7 * a + 11 ≤ b + 4 * d + 2 * f) &> atom!(c + 4 ≤ 4 * b + 7 * e + 2 * f) &> atom!(5 * d + 2 * f ≤ 3 * a + 5) &> atom!(12 ≤ 5 * b) &> Cleap.Std.add a f
#logic_graph drawn2 public p
#logic_neg_table drawn2 rules [guardAtom, letFree, guardsClash]

@[logic] def drawn3 : N :=
  let p : N := free; let a : N := free; let b : N := free; let c : N := free; let d : N := free; let e : N := free; let f : N := free
  atom!(b + 14 + p ≤ 6 * a + 3 * d) &> atom!(5 * a + f ≤ 5 * c + 6 * d + 13) &> atom!(7 * a + 8 ≤ 6 * e + f) &> atom!(5 * d ≤ 4 * b + 2 * c + 2) &> atom!(0 ≤ 4 * d + 1) &> atom!(5 * a + 3 * c + 7 * e + 2 ≤ 2 * b) &> atom!(0 ≤ a + 5 * c + 6 * e + 8) &> atom!(6 * f ≤ d + 5) &> Cleap.Std.add a f
#logic_graph drawn3 public p
#logic_neg_table drawn3 rules [guardAtom, letFree, guardsClash]

@[logic] def drawn4 : N :=
  let p : N := free; let a : N := free; let b : N := free; let c : N := free
  atom!(6 * a + 7 * c + p ≤ 5) &> atom!(c ≤ 2 * a + b + 7) &> atom!(5 ≤ 4 * b) &> atom!(7 * c ≤ 3) &> atom!(7 ≤ 6 * b) &> atom!(0 ≤ 4 * b) &> atom!(0 ≤ a + 2 * b + 6 * c + 15) &> atom!(1 ≤ 4 * c) &> atom!(0 ≤ 6 * a + 4 * b + 2 * c + 8) &> atom!(7 * b + c ≤ 3 * a + 11) &> atom!(a + 8 ≤ 3 * c) &> Cleap.Std.add a c
#logic_graph drawn4 public p
#logic_neg_table drawn4 rules [guardAtom, letFree, guardsClash]

@[logic] def drawn5 : N :=
  let p : N := free; let a : N := free; let b : N := free; let c : N := free; let d : N := free; let e : N := free; let f : N := free; let g : N := free
  atom!(6 * b + 7 * c + p ≤ 3 * a + 4 * g + 9) &> atom!(4 * a + 5 * e + 5 ≤ 2 * g) &> atom!(4 ≤ a + 3 * e + g) &> atom!(5 * b ≤ 6 * c + 5 * e + g + 8) &> atom!(2 * g ≤ 6 * e + 15) &> atom!(3 * e + 6 * f ≤ g + 11) &> atom!(2 * b + 13 ≤ 3 * a) &> atom!(0 ≤ 3 * b + 1) &> atom!(14 ≤ 6 * c) &> atom!(5 * a ≤ 2 * d + 5 * g + 15) &> Cleap.Std.add a g
#logic_graph drawn5 public p
#logic_neg_table drawn5 rules [guardAtom, letFree, guardsClash]

@[logic] def drawn6 : N :=
  let p : N := free; let a : N := free; let b : N := free; let c : N := free; let d : N := free; let e : N := free; let f : N := free
  atom!(5 * b + p ≤ 4 * e + 5) &> atom!(4 * b + 10 ≤ 7 * d) &> atom!(4 * b + 2 * c + 3 * f ≤ 5 * d + 11) &> atom!(3 * e + 6 ≤ c + 5 * d + 7 * f) &> atom!(3 * d ≤ b) &> atom!(7 * a + 7 * c + 2 * e ≤ 4 * d + 15) &> atom!(2 * b + 5 * c ≤ 5 * d + 2 * e + 11) &> Cleap.Std.add a f
#logic_graph drawn6 public p
#logic_neg_table drawn6 rules [guardAtom, letFree, guardsClash]

@[logic] def drawn7 : N :=
  let p : N := free; let a : N := free; let b : N := free; let c : N := free; let d : N := free
  atom!(b + 5 * d + 5 + p ≤ 7 * c) &> atom!(6 * b + 11 ≤ 2 * a + 2 * c) &> atom!(0 ≤ 3 * c + d + 7) &> atom!(5 ≤ 2 * c) &> atom!(5 * a + 7 * c ≤ 13) &> atom!(6 * a + b + 7 * c + 7 * d ≤ 15) &> atom!(2 * d + 10 ≤ 3 * c) &> Cleap.Std.add a d
#logic_graph drawn7 public p
#logic_neg_table drawn7 rules [guardAtom, letFree, guardsClash]

@[logic] def drawn8 : N :=
  let p : N := free; let a : N := free; let b : N := free; let c : N := free
  atom!(2 * b + p ≤ 4 * c + 2) &> atom!(0 ≤ 7 * a + 5 * b + 3 * c + 3) &> atom!(0 ≤ a + 5 * b + 3) &> atom!(b + 12 ≤ 4 * c) &> atom!(3 * c + 8 ≤ a + 6 * b) &> atom!(3 * b + 4 * c ≤ 2 * a + 6) &> atom!(3 * b ≤ 5 * c + 2) &> atom!(c ≤ 2 * b + 1) &> atom!(6 * a ≤ b + 3 * c + 14) &> atom!(3 * a ≤ 3 * c + 12) &> Cleap.Std.add a c
#logic_graph drawn8 public p
#logic_neg_table drawn8 rules [guardAtom, letFree, guardsClash]

@[logic] def drawn9 : N :=
  let p : N := free; let a : N := free; let b : N := free; let c : N := free
  atom!(6 + p ≤ 2 * a + 7 * b) &> atom!(5 * c ≤ 5 * b) &> atom!(3 ≤ b) &> atom!(9 ≤ 2 * a + 7 * b) &> atom!(3 ≤ 2 * a + 5 * c) &> atom!(0 ≤ 2 * b + 5) &> atom!(0 ≤ 5 * b + 3) &> atom!(6 * a + 3 * b ≤ 5) &> atom!(10 ≤ 2 * c) &> atom!(5 * b ≤ 7) &> atom!(14 ≤ 2 * b) &> atom!(5 ≤ 5 * a + 5 * c) &> Cleap.Std.add a c
#logic_graph drawn9 public p
#logic_neg_table drawn9 rules [guardAtom, letFree, guardsClash]

@[logic] def drawn10 : N :=
  let p : N := free; let a : N := free; let b : N := free; let c : N := free
  atom!(2 * b + p ≤ 4 * a + 4 * c + 12) &> atom!(14 ≤ 7 * b) &> atom!(5 * a + 13 ≤ 7 * b) &> atom!(6 * a + 3 * c ≤ 5 * b + 3) &> atom!(2 * b + 2 * c ≤ 12) &> atom!(3 ≤ 7 * b) &> atom!(6 * c ≤ 2) &> atom!(3 ≤ 5 * c) &> atom!(4 * c ≤ 14) &> atom!(15 ≤ 2 * a + 5 * b) &> Cleap.Std.add a c
#logic_graph drawn10 public p
#logic_neg_table drawn10 rules [guardAtom, letFree, guardsClash]

@[logic] def drawn11 : N :=
  let p : N := free; let a : N := free; let b : N := free; let c : N := free
  atom!(5 * a + p ≤ 7 * c + 12) &> atom!(7 * a + 5 * c ≤ 13) &> atom!(5 * c ≤ 4 * a + 2 * b) &> atom!(7 * a + 5 * b + 10 ≤ 7 * c) &> atom!(3 * b + 6 * c ≤ 5 * a + 9) &> atom!(6 * b + 5 * c ≤ 4 * a + 8) &> Cleap.Std.add a c
#logic_graph drawn11 public p
#logic_neg_table drawn11 rules [guardAtom, letFree, guardsClash]

@[logic] def drawn12 : N :=
  let p : N := free; let a : N := free; let b : N := free; let c : N := free; let d : N := free; let e : N := free
  atom!(7 * a + 6 * c + 7 * e + 8 + p ≤ 2 * b) &> atom!(7 * b + 5 * e + 8 ≤ 5 * a + 5 * d) &> atom!(0 ≤ 2 * a + 14) &> atom!(7 * d + 14 ≤ e) &> atom!(4 * d + 1 ≤ 6 * a + c) &> atom!(c + 3 * e + 15 ≤ 6 * a + 4 * d) &> atom!(2 * a + 4 ≤ 7 * c + 5 * e) &> atom!(e ≤ b + 15) &> atom!(2 * c + 2 * e ≤ 6 * b + 7 * d + 4) &> atom!(2 * b + 13 ≤ 5 * d) &> Cleap.Std.add a e
#logic_graph drawn12 public p
#logic_neg_table drawn12 rules [guardAtom, letFree, guardsClash]

@[logic] def drawn13 : N :=
  let p : N := free; let a : N := free; let b : N := free; let c : N := free; let d : N := free; let e : N := free; let f : N := free; let g : N := free
  atom!(5 * g + p ≤ 7 * a + 7) &> atom!(0 ≤ 5 * e + 14) &> atom!(2 * c ≤ 6 * e + 7) &> atom!(a + 2 * b + 4 * e ≤ 14) &> atom!(d ≤ 6) &> atom!(a + 3 * d ≤ c + 12) &> atom!(g + 12 ≤ 5 * c + 6 * d + 2 * f) &> Cleap.Std.add a g
#logic_graph drawn13 public p
#logic_neg_table drawn13 rules [guardAtom, letFree, guardsClash]

@[logic] def drawn14 : N :=
  let p : N := free; let a : N := free; let b : N := free; let c : N := free; let d : N := free
  atom!(c + 13 + p ≤ 2 * a + 5 * b + 7 * d) &> atom!(4 * b + 7 * d ≤ 4 * a + 3 * c + 8) &> atom!(7 * b + 6 ≤ d) &> atom!(8 ≤ 6 * a + 2 * c) &> atom!(5 * a + 5 * b + 5 * c ≤ 7 * d + 10) &> atom!(6 * a + 4 * b ≤ 11) &> Cleap.Std.add a d
#logic_graph drawn14 public p
#logic_neg_table drawn14 rules [guardAtom, letFree, guardsClash]

@[logic] def drawn15 : N :=
  let p : N := free; let a : N := free; let b : N := free; let c : N := free; let d : N := free; let e : N := free; let f : N := free; let g : N := free
  atom!(2 * b + 7 * d + 7 * g + p ≤ 5 * e + 5) &> atom!(1 ≤ g) &> atom!(4 ≤ 3 * d) &> atom!(14 ≤ 4 * d + 7 * g) &> atom!(7 * d + 4 * f + 2 * g ≤ 6 * e + 8) &> atom!(4 * a + d + 15 ≤ 4 * b) &> atom!(7 * b + 2 * f + 7 ≤ 5 * g) &> atom!(4 * c + d ≤ 3 * a + 11) &> Cleap.Std.add a g
#logic_graph drawn15 public p
#logic_neg_table drawn15 rules [guardAtom, letFree, guardsClash]

@[logic] def drawn16 : N :=
  let p : N := free; let a : N := free; let b : N := free; let c : N := free
  atom!(6 * a + p ≤ 14) &> atom!(5 * c ≤ 7 * a + 4 * b + 13) &> atom!(5 * b ≤ 2 * a + 1) &> atom!(0 ≤ 3 * a + 6 * b + 12) &> atom!(6 * c ≤ 2) &> atom!(4 * a + 7 ≤ 3 * b + 3 * c) &> atom!(0 ≤ 3 * a + 5 * b + 7 * c) &> atom!(9 ≤ 2 * b) &> Cleap.Std.add a c
#logic_graph drawn16 public p
#logic_neg_table drawn16 rules [guardAtom, letFree, guardsClash]

@[logic] def drawn17 : N :=
  let p : N := free; let a : N := free; let b : N := free; let c : N := free
  atom!(3 * c + p ≤ 0) &> atom!(2 * b + 4 ≤ 7 * a + 6 * c) &> atom!(a + 2 * b ≤ 5 * c + 14) &> atom!(6 * b + 6 * c + 8 ≤ 2 * a) &> atom!(14 ≤ 6 * a) &> atom!(1 ≤ 3 * c) &> Cleap.Std.add a c
#logic_graph drawn17 public p
#logic_neg_table drawn17 rules [guardAtom, letFree, guardsClash]

@[logic] def drawn18 : N :=
  let p : N := free; let a : N := free; let b : N := free; let c : N := free
  atom!(p ≤ 3 * a + 7 * c + 10) &> atom!(4 * b ≤ a + 6 * c + 15) &> atom!(5 ≤ 6 * c) &> atom!(7 ≤ 3 * b) &> atom!(3 * c ≤ 5 * b + 3) &> atom!(2 * b ≤ 10) &> atom!(3 * b ≤ 5 * a + 4 * c + 11) &> atom!(5 * c ≤ 15) &> atom!(a ≤ 3 * b) &> atom!(13 ≤ 7 * a) &> atom!(7 * a + 6 ≤ 2 * b + 3 * c) &> atom!(0 ≤ 3 * a + 7 * b + 5) &> Cleap.Std.add a c
#logic_graph drawn18 public p
#logic_neg_table drawn18 rules [guardAtom, letFree, guardsClash]

@[logic] def drawn19 : N :=
  let p : N := free; let a : N := free; let b : N := free; let c : N := free; let d : N := free; let e : N := free
  atom!(7 * a + 5 + p ≤ 3 * e) &> atom!(2 * d + 4 ≤ 5 * c) &> atom!(7 * a + 7 * b + 11 ≤ 4 * c + 5 * d) &> atom!(a + d + 10 ≤ 2 * c + 3 * e) &> atom!(4 * d + 2 * e ≤ b + 10) &> atom!(3 * c ≤ b + 4 * d + 12) &> atom!(9 ≤ 5 * c + 4 * e) &> atom!(0 ≤ 4 * a + 6 * d + 8) &> Cleap.Std.add a e
#logic_graph drawn19 public p
#logic_neg_table drawn19 rules [guardAtom, letFree, guardsClash]

@[logic] def drawn20 : N :=
  let p : N := free; let a : N := free; let b : N := free; let c : N := free; let d : N := free; let e : N := free
  atom!(14 + p ≤ 2 * c) &> atom!(5 * e + 6 ≤ 5 * b) &> atom!(2 * b ≤ 2 * a + 4 * c + 9) &> atom!(b ≤ 6 * c + 7 * e) &> atom!(a + 5 ≤ 4 * b) &> atom!(2 * e ≤ 5 * c + d) &> atom!(3 * c ≤ 7 * d + 9) &> atom!(5 * c + 3 * e ≤ 12) &> atom!(2 * a + 3 * e ≤ 7 * d + 13) &> atom!(7 * a + 3 * b ≤ 5 * d + 2 * e) &> atom!(6 * a + 5 * b + 12 ≤ d + 7 * e) &> Cleap.Std.add a e
#logic_graph drawn20 public p
#logic_neg_table drawn20 rules [guardAtom, letFree, guardsClash]

@[logic] def drawn21 : N :=
  let p : N := free; let a : N := free; let b : N := free; let c : N := free
  atom!(5 * c + 2 + p ≤ a + 3 * b) &> atom!(2 ≤ 6 * b) &> atom!(3 * a + c ≤ 6 * b + 14) &> atom!(9 ≤ 7 * a + 4 * b) &> atom!(c ≤ 3) &> atom!(4 * b + 4 * c + 3 ≤ 7 * a) &> atom!(0 ≤ 6 * b + 5) &> atom!(0 ≤ 7 * b + c + 12) &> atom!(7 * a + 3 * c + 5 ≤ 6 * b) &> atom!(9 ≤ 3 * b) &> atom!(7 * c + 1 ≤ 7 * a + 2 * b) &> Cleap.Std.add a c
#logic_graph drawn21 public p
#logic_neg_table drawn21 rules [guardAtom, letFree, guardsClash]

@[logic] def drawn22 : N :=
  let p : N := free; let a : N := free; let b : N := free; let c : N := free
  atom!(p ≤ 2 * a + 5 * b + 6 * c + 12) &> atom!(a ≤ 11) &> atom!(5 ≤ 5 * a + 4 * b) &> atom!(0 ≤ 5 * a + 2 * b + 1) &> atom!(5 ≤ b) &> atom!(5 * a + 3 * b + 7 * c ≤ 5) &> atom!(0 ≤ 6 * b) &> atom!(0 ≤ 6 * a + 8) &> Cleap.Std.add a c
#logic_graph drawn22 public p
#logic_neg_table drawn22 rules [guardAtom, letFree, guardsClash]

@[logic] def drawn23 : N :=
  let p : N := free; let a : N := free; let b : N := free; let c : N := free; let d : N := free
  atom!(p ≤ 7 * b + 3) &> atom!(3 * c + 4 * d + 12 ≤ 2 * a + b) &> atom!(6 * a + c + 7 * d ≤ 3) &> atom!(2 * b ≤ 6 * a + 5 * c + 1) &> atom!(7 * a ≤ b + 5) &> atom!(6 * c + 11 ≤ 3 * b) &> atom!(6 * b + 7 * c + 5 ≤ 2 * a) &> atom!(0 ≤ 7 * b + 1) &> atom!(b + 4 * c + d ≤ 0) &> Cleap.Std.add a d
#logic_graph drawn23 public p
#logic_neg_table drawn23 rules [guardAtom, letFree, guardsClash]

@[logic] def drawn24 : N :=
  let p : N := free; let a : N := free; let b : N := free; let c : N := free; let d : N := free; let e : N := free; let f : N := free
  atom!(3 * a + 2 * e + p ≤ 6 * d + 5 * f + 14) &> atom!(2 * e + 12 ≤ 5 * b + 6 * c + d) &> atom!(7 * b ≤ 5 * a + 6 * d + 5 * e + 12) &> atom!(3 * a + 4 * b + 6 * f + 11 ≤ 4 * e) &> atom!(3 * d + 5 * f ≤ 6 * a + 5 * c + 8) &> atom!(12 ≤ e) &> atom!(7 ≤ 5 * d + 2 * e) &> atom!(0 ≤ 4 * e + 5) &> atom!(0 ≤ 5 * a + c + 6 * e + 2 * f + 15) &> atom!(7 * b + 4 * c + 7 * d + 7 * e ≤ 15) &> Cleap.Std.add a f
#logic_graph drawn24 public p
#logic_neg_table drawn24 rules [guardAtom, letFree, guardsClash]

@[logic] def drawn25 : N :=
  let p : N := free; let a : N := free; let b : N := free; let c : N := free
  atom!(6 * a + 7 * b + 5 + p ≤ 5 * c) &> atom!(0 ≤ a + 6 * b + c) &> atom!(0 ≤ 2 * a + 5) &> atom!(2 * c ≤ 12) &> atom!(0 ≤ 6 * b + 13) &> atom!(9 ≤ 3 * a + 4 * b + 2 * c) &> atom!(7 * c + 6 ≤ 5 * a) &> atom!(3 * c ≤ a + 6 * b + 4) &> Cleap.Std.add a c
#logic_graph drawn25 public p
#logic_neg_table drawn25 rules [guardAtom, letFree, guardsClash]

@[logic] def drawn26 : N :=
  let p : N := free; let a : N := free; let b : N := free; let c : N := free; let d : N := free; let e : N := free
  atom!(e + 14 + p ≤ 6 * b + d) &> atom!(3 * a ≤ 13) &> atom!(5 * a + 5 * d + 14 ≤ 2 * b + 3 * e) &> atom!(1 ≤ d) &> atom!(7 * b ≤ a + 6 * d + 7 * e + 13) &> atom!(0 ≤ 6 * a + 15) &> atom!(7 * a + 8 ≤ 7 * b + 2 * c + 6 * e) &> atom!(6 * b + 11 ≤ 7 * d) &> atom!(0 ≤ a + 6 * c + e + 1) &> atom!(3 * c ≤ 3 * a + 2 * b + 8) &> atom!(5 ≤ b) &> atom!(0 ≤ 2 * a + 14) &> Cleap.Std.add a e
#logic_graph drawn26 public p
#logic_neg_table drawn26 rules [guardAtom, letFree, guardsClash]

@[logic] def drawn27 : N :=
  let p : N := free; let a : N := free; let b : N := free; let c : N := free; let d : N := free
  atom!(1 + p ≤ 7 * c + 2 * d) &> atom!(5 * a + 3 * b ≤ 8) &> atom!(3 * a ≤ 2 * b + 13) &> atom!(7 * d + 5 ≤ 4 * b) &> atom!(3 * b + d ≤ 15) &> atom!(4 * d ≤ 1) &> atom!(4 * a + 4 * b + 9 ≤ c) &> atom!(10 ≤ 3 * d) &> atom!(5 * b + 2 * d + 15 ≤ 2 * c) &> atom!(3 ≤ 6 * b) &> atom!(0 ≤ 3 * b + 10) &> atom!(3 * d + 9 ≤ 5 * b + 2 * c) &> Cleap.Std.add a d
#logic_graph drawn27 public p
#logic_neg_table drawn27 rules [guardAtom, letFree, guardsClash]

@[logic] def forked0 : N :=
  let p : N := free; let a : N := free; let b : N := free; let c : N := free; let d : N := free; let e : N := free; let f : N := free
  (atom!(p ≤ 3 * b + 2 * e + 1) &> atom!(0 ≤ 2 * d + 5 * f + 15) &> atom!(10 ≤ 5 * f) &> atom!(2 * e + 3 ≤ 2 * a + 5 * b + c) &> atom!(7 * f + 10 ≤ 6 * c) &> atom!(7 * e + 4 * f + 2 ≤ b) &> Cleap.Std.add a f) <|>
  (atom!(b + 7 + p ≤ 7 * d + 4 * e + 7 * f) &> atom!(6 * b + 8 ≤ 7 * a) &> atom!(3 * e + 8 ≤ 2 * d) &> atom!(4 ≤ 4 * c + 2 * e) &> atom!(4 * c + 4 ≤ 3 * b) &> Cleap.Std.add a f)
#logic_graph forked0 public p
#logic_neg_table forked0 rules [guardAtom, letFree, guardsClash, alternatives]

@[logic] def forked1 : N :=
  let p : N := free; let a : N := free; let b : N := free; let c : N := free; let d : N := free; let e : N := free; let f : N := free
  (atom!(3 * a + 7 * c + 2 + p ≤ 2 * d) &> atom!(3 * c + 5 * e ≤ a + d + 12) &> atom!(4 ≤ 6 * c) &> atom!(3 * e ≤ 3 * a + 5 * d + f + 11) &> atom!(2 * a ≤ 2 * d + 7 * f + 15) &> atom!(2 * d ≤ 7 * a + 6 * b + 4 * f + 15) &> atom!(7 * a + 10 ≤ 5 * c + 6 * f) &> atom!(7 ≤ 3 * a) &> atom!(d + 7 * f ≤ 5 * c + e + 12) &> Cleap.Std.add a f) <|>
  (atom!(p ≤ 4 * d + 15) &> atom!(4 * a + 7 * f ≤ 5 * c + 4 * d + 5) &> atom!(2 * b + c + 7 * e ≤ 3 * a + 6) &> atom!(0 ≤ 4 * d + 12) &> atom!(2 * a + 7 * c ≤ 10) &> atom!(2 * c + 2 * e ≤ 1) &> atom!(b ≤ 4 * a + 7 * f + 10) &> atom!(2 * b ≤ 3 * c + 6 * d + 2 * e + 3) &> Cleap.Std.add a f)
#logic_graph forked1 public p
#logic_neg_table forked1 rules [guardAtom, letFree, guardsClash, alternatives]

@[logic] def forked2 : N :=
  let p : N := free; let a : N := free; let b : N := free; let c : N := free; let d : N := free; let e : N := free; let f : N := free
  (atom!(7 * f + p ≤ 7 * b + 6 * d + 15) &> atom!(7 * e ≤ 5 * c + d + 3) &> atom!(3 ≤ 4 * c + 4 * d) &> atom!(a ≤ 6 * d + 4 * e + 11) &> atom!(5 * c + 3 ≤ 7 * a) &> atom!(2 * a + 7 * b + 14 ≤ 6 * c + 3 * d) &> atom!(9 ≤ 2 * b + 5 * e) &> atom!(0 ≤ c + d) &> atom!(6 * e + 4 ≤ 2 * a + b + 6 * f) &> Cleap.Std.add a f) <|>
  (atom!(c + 11 + p ≤ 7 * f) &> atom!(7 * a ≤ 3 * c + 2) &> atom!(5 * c ≤ 7 * a + 7) &> atom!(7 * d ≤ a + 4 * b + 6 * f + 11) &> atom!(5 * a ≤ 6 * c + 4 * f + 13) &> atom!(6 * c ≤ 2 * d + 13) &> atom!(6 * b ≤ 4) &> Cleap.Std.add a f)
#logic_graph forked2 public p
#logic_neg_table forked2 rules [guardAtom, letFree, guardsClash, alternatives]

@[logic] def forked3 : N :=
  let p : N := free; let a : N := free; let b : N := free; let c : N := free; let d : N := free
  (atom!(5 * a + p ≤ 14) &> atom!(b + 4 * c ≤ 12) &> atom!(5 * a + c + 4 * d + 12 ≤ 2 * b) &> atom!(2 * b ≤ 2 * a + 2 * c + d + 13) &> atom!(6 * d ≤ 1) &> atom!(7 * a + 4 * c ≤ 4 * b + 14) &> atom!(4 * d ≤ 5 * c + 9) &> atom!(3 * d + 10 ≤ 7 * a + 6 * b + 7 * c) &> atom!(0 ≤ 6 * a + 3) &> Cleap.Std.add a d) <|>
  (atom!(7 * b + 3 + p ≤ 7 * a + 6 * d) &> atom!(d ≤ 4 * b + c + 2) &> atom!(5 * a + 6 * b + 2 * d + 13 ≤ 2 * c) &> atom!(c + 8 ≤ 5 * a) &> atom!(5 * c ≤ 14) &> atom!(3 * a + 7 * b + 6 ≤ 2 * c) &> atom!(5 * d ≤ 13) &> Cleap.Std.add a d)
#logic_graph forked3 public p
#logic_neg_table forked3 rules [guardAtom, letFree, guardsClash, alternatives]

@[logic] def forked4 : N :=
  let p : N := free; let a : N := free; let b : N := free; let c : N := free; let d : N := free; let e : N := free
  (atom!(a + 5 * b + 12 + p ≤ d + 3 * e) &> atom!(6 * a ≤ 7 * e + 7) &> atom!(b + 6 * e ≤ 12) &> atom!(5 * a + 7 * b + d ≤ 7 * e + 7) &> atom!(0 ≤ 5 * c + 8) &> atom!(3 * b + 2 * c + 3 * d + 6 * e ≤ 4) &> atom!(6 * e ≤ 2) &> Cleap.Std.add a e) <|>
  (atom!(6 * a + 8 + p ≤ b) &> atom!(3 * b + 7 * c + 3 * d + 13 ≤ 4 * e) &> atom!(6 * d ≤ 6 * b + 6) &> atom!(b + 2 * d ≤ 6 * a + 7 * e + 1) &> atom!(b + 3 * c ≤ 7) &> atom!(a + 12 ≤ 4 * b + d) &> atom!(6 * b + 5 * c ≤ 7 * a + 4 * d + 5) &> atom!(0 ≤ 2 * a + 2) &> Cleap.Std.add a e)
#logic_graph forked4 public p
#logic_neg_table forked4 rules [guardAtom, letFree, guardsClash, alternatives]

@[logic] def forked5 : N :=
  let p : N := free; let a : N := free; let b : N := free; let c : N := free; let d : N := free
  (atom!(p ≤ 4 * b + 10) &> atom!(1 ≤ 3 * c) &> atom!(3 * a + 2 * d + 11 ≤ 2 * b + 2 * c) &> atom!(0 ≤ 4 * c + 11) &> atom!(2 * a + 10 ≤ 5 * b + 4 * c + 5 * d) &> atom!(15 ≤ 3 * a) &> atom!(14 ≤ 5 * b) &> atom!(0 ≤ 6 * d) &> atom!(1 ≤ a + b + 6 * c + 5 * d) &> Cleap.Std.add a d) <|>
  (atom!(a + 6 * b + 6 * c + 2 * d + p ≤ 4) &> atom!(3 ≤ 5 * a + 3 * d) &> atom!(2 * a + 5 * b ≤ 7 * c + 2 * d + 9) &> atom!(15 ≤ 5 * b) &> atom!(12 ≤ 2 * b) &> atom!(2 * c ≤ 5 * a + 3 * d + 12) &> atom!(5 * b + 6 * c ≤ 2 * a + 2 * d + 11) &> atom!(0 ≤ 6 * a + 8) &> Cleap.Std.add a d)
#logic_graph forked5 public p
#logic_neg_table forked5 rules [guardAtom, letFree, guardsClash, alternatives]

@[logic] def forked6 : N :=
  let p : N := free; let a : N := free; let b : N := free; let c : N := free; let d : N := free; let e : N := free
  (atom!(p ≤ a + 3 * b + 13) &> atom!(5 ≤ 2 * c + 2 * e) &> atom!(12 ≤ 7 * c) &> atom!(6 * b + 12 ≤ 7 * c + 4 * e) &> atom!(5 ≤ 7 * e) &> Cleap.Std.add a e) <|>
  (atom!(7 * b + 3 + p ≤ a + 7 * d + 7 * e) &> atom!(4 ≤ 3 * c) &> atom!(3 * d ≤ 11) &> atom!(15 ≤ 6 * a + 3 * c + 6 * d) &> atom!(7 * d ≤ c + e + 7) &> atom!(3 * a + 2 ≤ 4 * d) &> Cleap.Std.add a e)
#logic_graph forked6 public p
#logic_neg_table forked6 rules [guardAtom, letFree, guardsClash, alternatives]

@[logic] def forked7 : N :=
  let p : N := free; let a : N := free; let b : N := free; let c : N := free; let d : N := free
  (atom!(6 * b + 5 * c + 2 * d + 10 + p ≤ a) &> atom!(d + 14 ≤ 4 * a + 3 * c) &> atom!(5 * a + 3 * c + d ≤ 4 * b + 11) &> atom!(2 * d ≤ 5 * a + 13) &> atom!(7 * b + 4 * c + 6 * d + 6 ≤ 5 * a) &> Cleap.Std.add a d) <|>
  (atom!(2 * a + 5 * b + p ≤ 0) &> atom!(d ≤ 5 * a + 5 * b + 2 * c + 14) &> atom!(6 * a + 5 * c + 3 * d + 2 ≤ b) &> atom!(2 * d ≤ 3 * a + 10) &> atom!(5 * a + 7 * c + 6 * d ≤ 6 * b) &> atom!(a + 6 * d ≤ 7 * b + 7) &> atom!(0 ≤ 2 * a + 7 * b + 7) &> atom!(7 * a ≤ 5 * b + c + d + 6) &> atom!(7 * c + 10 ≤ 7 * d) &> Cleap.Std.add a d)
#logic_graph forked7 public p
#logic_neg_table forked7 rules [guardAtom, letFree, guardsClash, alternatives]

@[logic] def forked8 : N :=
  let p : N := free; let a : N := free; let b : N := free; let c : N := free
  (atom!(p ≤ 2 * b + 2 * c + 9) &> atom!(0 ≤ 4 * c + 12) &> atom!(0 ≤ 6 * a + 7 * b + c + 6) &> atom!(4 * b ≤ 5 * c + 15) &> atom!(0 ≤ 2 * c + 9) &> atom!(7 ≤ 2 * a + c) &> atom!(5 * b + 10 ≤ 5 * a + c) &> Cleap.Std.add a c) <|>
  (atom!(7 * c + p ≤ 15) &> atom!(6 ≤ 3 * a + 3 * c) &> atom!(c ≤ 7) &> atom!(4 ≤ 5 * a + 3 * b + 5 * c) &> atom!(4 * a + 4 * b + 10 ≤ 2 * c) &> Cleap.Std.add a c)
#logic_graph forked8 public p
#logic_neg_table forked8 rules [guardAtom, letFree, guardsClash, alternatives]

@[logic] def forked9 : N :=
  let p : N := free; let a : N := free; let b : N := free; let c : N := free; let d : N := free; let e : N := free; let f : N := free
  (atom!(7 * e + 1 + p ≤ 4 * b + 6 * c + 3 * d) &> atom!(2 * f ≤ 3 * a + 15) &> atom!(0 ≤ 5 * a + 3 * b + 7 * e + 6 * f + 14) &> atom!(0 ≤ 4 * b + 4 * c + 3 * e + 2) &> atom!(0 ≤ d + 8) &> Cleap.Std.add a f) <|>
  (atom!(p ≤ 2 * c + 7) &> atom!(6 * d ≤ a + b + 2 * e + 8) &> atom!(2 * e + 2 * f ≤ 7 * b + 7 * c + 10) &> atom!(b + 15 ≤ 3 * d) &> atom!(0 ≤ 2 * c + 2 * d + 3 * e + 4 * f + 3) &> Cleap.Std.add a f)
#logic_graph forked9 public p
#logic_neg_table forked9 rules [guardAtom, letFree, guardsClash, alternatives]

@[logic] def missed : N :=
  let p : N := free; let a : N := free; let b : N := free; let c : N := free; let d : N := free; let e : N := free; let f : N := free
  atom!(9 + p ≤ 6 * a) &> atom!(13 ≤ 3 * a + 6 * d) &> atom!(6 * b ≤ 5 * a + 4 * c + 2 * e + 2) &> atom!(6 ≤ 2 * b + c) &> atom!(6 * b + 13 ≤ 6 * d) &> atom!(3 * c + 4 * d + 15 ≤ 7 * a + 3 * f) &> atom!(13 ≤ 4 * a + 3 * c + 2 * e + 7 * f) &> atom!(7 * f ≤ 2 * b + 6 * d + 6 * e + 14) &> Cleap.Std.add a f
#logic_graph missed public p
#logic_neg_table missed rules [guardAtom, letFree, guardsClash]

end M181.Held
