{-# OPTIONS --safe --cubical-compatible #-}

-- `unknown` with a better upper limit, by name. Begin a direct count with `capped as` in place of `unknown as`, and go on with the same `turn` and `turns`.
-- `unknown` stays the default.
--
-- A union that shows j bits has at most 2^j different rows, whatever its blocks are. So the upper limit is cut to that, once, before anything is solved.
-- If the budget ends early, the upper limit is then never above 2^j. If it is enough, the number is the same, and no more is solved
-- (CA37G.CappedRight). It doesn't make a count that ends any faster (doc/reports/REPORT-CA38R.md).
--
-- The cap is that of step CA38D, and the count is CA37G's.
module CA37G.Capped where

open import Kics.Base
open import CA27F.Union using (Block)
open import CA29D.Forest using (Family)
open import CA37G.Packed public using (State ; low ; high ; paid ; empty ; work ; turn ; turns ; members ; total ; begin)
open import CA38D.Cap using (below)

private variable
  j n : Nat

capped : Family (Block j) n → State {j}
capped {j} as = from (members as)
  where
  from : List (Block j × Nat) → State
  from ms = begin 0 (below j (total ms)) ms
