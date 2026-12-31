{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA37G, EXECUTABLE SUPPORT: what the compiled comparison prints for each line of its input. The verified core doesn't import it. A line is a letter and
-- then CA36R.Program's numbers. Its two budgets of a turn are read as one budget, the first one.
--   D    the direct count with these turns, with no limits known before. It prints both limits, 1 if the work is done and else 0, the solves of two
--        blocks, how many of them found nothing, and how many blocks show something
--   L    the same, but it prints both limits, the solves and the empty ones after each turn, and before the first one
--   U    as D, but the whole joint block is carried on, and not the small one that shows the same. There is no theorem for this way
-- The other letters are CA36R's: o, F, P, J and A for the ordinary client and its fours, X and S for the direct counts without a theorem.
module CA37G.Program where

open import Kics.Base
open import CA12D.Program using (lines)
open import CA15C.Finite using (size)
open import CA26F.Program using (_&_ ; numbers)
open import CA27F.Union using (Block ; joint ; tuples)
open import CA29D.Forest using (Family)
open import CA30R.Program using (shown)
open import CA36R.Program using (Request ; request ; read-all) renaming (served to served-before)
open import CA37G.Packed
open import CA37G.Walk using (module Walk)
open import Agda.Builtin.Char using (Char)
open import Agda.Builtin.String using (String ; primStringToList)

private variable
  j n : Nat

------------------------------------------------------------------------
-- The whole joint blocks

with-number : Block j → Nat → Maybe (Block j × Nat)
with-number a zero    = nothing
with-number a (suc k) = just (a , suc k)

meet-whole : Block j → Block j → Maybe (Block j × Nat)
meet-whole a b = by (joint a b)
  where
  by : Block _ → Maybe (Block _ × Nat)
  by c = with-number c (tuples c)

whole : Family (Block j) n → List (Block j × Nat)
whole {n = zero}  _        = []
whole {n = suc n} (as , a) = with-one (with-number a (tuples a)) (whole as)

------------------------------------------------------------------------

module Told {j : Nat} (meet : Block j → Block j → Maybe (Block j × Nat)) where
  private
    module W = Walk meet

  finished : W.Work → Nat
  finished (W.done _)  = 1
  finished (W.still _) = 0

  after : List Nat → W.State → W.State
  after []       S = S
  after (g ∷ gs) S = after gs (W.turn g S)

  ended : List Nat → List W.Member → List Nat
  ended gs ms = by (after gs (W.begin 0 (W.total ms) ms))
    where
    by : W.State → List Nat
    by S = W.State.low S ∷ W.State.high S ∷ finished (W.State.work S) ∷ W.State.paid S ∷ W.State.empty S ∷ size ms ∷ []

  each-turn : List Nat → List W.Member → List Nat
  each-turn gs ms = along gs (W.begin 0 (W.total ms) ms)
    where
    along : List Nat → W.State → List Nat
    told : W.State → List Nat → List Nat
    told S ns = W.State.low S ∷ W.State.high S ∷ W.State.paid S ∷ W.State.empty S ∷ ns
    along []       S = told S []
    along (g ∷ gs) S = told S (along gs (W.turn g S))

firsts : List (Nat × Nat) → List Nat
firsts []             = []
firsts ((g , _) ∷ gs) = g ∷ firsts gs

served : Char → Request → String
served 'D' (request j n as _ _ _ gs) = shown (Told.ended meet-blocks (firsts gs) (members as))
served 'L' (request j n as _ _ _ gs) = shown (Told.each-turn meet-blocks (firsts gs) (members as))
served 'U' (request j n as _ _ _ gs) = shown (Told.ended meet-whole (firsts gs) (whole as))
served e   q                         = served-before e q

line : List Char → String
line []       = ""
line (e ∷ cs) = by (numbers (suc (size cs)) cs)
  where
  answered : Maybe Request → String
  answered nothing  = "not a request\n"
  answered (just q) = served e q
  by : Maybe (List Nat) → String
  by nothing   = "not a request\n"
  by (just ns) = answered (read-all ns)

program : String → String
program input = every (lines (primStringToList input))
  where
  every : List (List Char) → String
  every []       = ""
  every (l ∷ ls) = line l & every ls
