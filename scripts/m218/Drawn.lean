import Cleap.Bridge.AddRefRec
import Cleap.Bridge.GraphGenPair
import Cleap.Bridge.NegTableGen

/-! Step M218's drawn queries, written by `queries.py`. -/

open Cleap.Std
open Cleap.Bridge.NegTable

namespace Cleap.Bridge.M218Drawn

@[logic] def drawn0 : N :=
  let k : N := free; let a : N := free; let b : N := free
  atom!(k + 2 ≤ 3 * a + 2 * b) &> N.succ (add a b)
#logic_graph drawn0 public k
#logic_neg_table drawn0 rules [guardAtom, letFree, outsideImage, fibreCover, guardsClash]

@[logic] def drawn1 : N :=
  let k : N := free; let a : N := free; let b : N := free
  atom!(k + 2 ≤ 2 * a + 1 * b) &> N.succ (add a b)
#logic_graph drawn1 public k
#logic_neg_table drawn1 rules [guardAtom, letFree, outsideImage, fibreCover, guardsClash]

@[logic] def drawn2 : N :=
  let k : N := free; let a : N := free; let b : N := free
  atom!(k + 1 ≤ 2 * a + 3 * b) &> add a b
#logic_graph drawn2 public k
#logic_neg_table drawn2 rules [guardAtom, letFree, outsideImage, fibreCover, guardsClash]

@[logic] def drawn3 : N :=
  let k : N := free; let a : N := free; let b : N := free
  atom!(k + 1 ≤ 4 * a + 4 * b) &> N.succ (add a b)
#logic_graph drawn3 public k
#logic_neg_table drawn3 rules [guardAtom, letFree, outsideImage, fibreCover, guardsClash]

@[logic] def drawn4 : N :=
  let k : N := free; let a : N := free; let b : N := free
  atom!(k + 1 ≤ 4 * a + 2 * b) &> add a b
#logic_graph drawn4 public k
#logic_neg_table drawn4 rules [guardAtom, letFree, outsideImage, fibreCover, guardsClash]

@[logic] def drawn5 : N :=
  let k : N := free; let a : N := free; let b : N := free
  atom!(k + 3 ≤ 4 * a + 1 * b) &> N.succ (add a b)
#logic_graph drawn5 public k
#logic_neg_table drawn5 rules [guardAtom, letFree, outsideImage, fibreCover, guardsClash]

@[logic] def drawn6 : N :=
  let k : N := free; let a : N := free; let b : N := free
  atom!(k + 3 ≤ 3 * a + 1 * b) &> atom!(2 * a + 3 * b ≤ k + 1) &> N.succ (add a b)
#logic_graph drawn6 public k
#logic_neg_table drawn6 rules [guardAtom, letFree, outsideImage, fibreCover, guardsClash]

@[logic] def drawn7 : N :=
  let k : N := free; let a : N := free; let b : N := free
  atom!(1 * a + 2 * b ≤ k + 1) &> atom!(k + 1 ≤ 4 * a + 4 * b) &> add a b
#logic_graph drawn7 public k
#logic_neg_table drawn7 rules [guardAtom, letFree, outsideImage, fibreCover, guardsClash]

@[logic] def drawn8 : N :=
  let k : N := free; let a : N := free; let b : N := free
  atom!(1 * a + 2 * b ≤ k + 2) &> atom!(k + 1 ≤ 2 * a + 1 * b) &> add a b
#logic_graph drawn8 public k
#logic_neg_table drawn8 rules [guardAtom, letFree, outsideImage, fibreCover, guardsClash]

@[logic] def drawn9 : N :=
  let k : N := free; let a : N := free; let b : N := free
  atom!(k + 2 ≤ 4 * a + 1 * b) &> atom!(k + 0 ≤ 3 * a + 3 * b) &> add a b
#logic_graph drawn9 public k
#logic_neg_table drawn9 rules [guardAtom, letFree, outsideImage, fibreCover, guardsClash]

end Cleap.Bridge.M218Drawn
