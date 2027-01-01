{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA37P, EXECUTABLE SUPPORT: what the compiled comparison prints for each line of its input. The verified core doesn't import it.
-- A request is a way, answers, a slash and six numbers: price, fee, b, c, the solver's budget and the fuel. An answer is x, y or z, a digit
-- and + or -: x2+ is "x is 2", y0- is "y isn't x", and y1+ is "y is one less than x". The newest answer comes first. The ways, all of CA37P.Till:
--   t T   the number that is due, typed in: the price, or with the fee
--   s S   price and fee as a lifted sum, with the number that it is, and as computed
--   l L   the fee is a choice, and its answer is among the decisions, no or yes: the new route        c C   the same, as computed
--   e E   the caller applies the answer about the fee first
--   q     nobody has said whether the fee is due
-- And the ordinary search:   o   price and fee      w W   the choice, with its answer      p   the choice, open
module CA37P.Program where

open import Kics.Base
open import Kics.Runtime using (Outcome ; search)
open import Asking using (_&_)
open import CA12D.Program using (numbers ; lines)
open import CA29Q.Program using (bad)
open import CA30Q.Program using (settled-text)
open import CA31A.Stock using (yes ; no)
open import CA34A.Asked using (Question ; x-is ; y-below-x ; z-is) renaming (Said to Answers)
open import CA34Q.Mapped using (derived-names)
open import CA37P.Laws using (with-fee-tree ; maybe-fee-tree)
open import CA37P.Till
open import Agda.Builtin.Char using (Char)
open import Agda.Builtin.String using (String ; primStringToList)

-- At the places below the supply []
reply : Char → Answers → (p e b c k m : Nat) → String
reply w l p e b c k m = by w
  where
  show : Outcome (Nat × Nat) → String
  show = settled-text
  by : Char → String
  by 't' = show (typed k m b c l (false ∷ []) p)
  by 'T' = show (typed k m b c l (false ∷ []) (p + e))
  by 's' = show (added k m b c l [] p e)
  by 'S' = show (added-computed k m b c l [] p e)
  by 'l' = show (late k m b c l [] p e false)
  by 'L' = show (late k m b c l [] p e true)
  by 'c' = show (late-computed k m b c l [] p e false)
  by 'C' = show (late-computed k m b c l [] p e true)
  by 'e' = show (early k m b c l [] p e false)
  by 'E' = show (early k m b c l [] p e true)
  by 'q' = show (open-fee k m b c l [] p e)
  by 'o' = show (search m (derived-names (false ∷ []) b (p + e) c l) (with-fee-tree [] b p e c))
  by 'w' = show (search m (all-answers k m b c l [] p e false) (maybe-fee-tree [] b p e c))
  by 'W' = show (search m (all-answers k m b c l [] p e true) (maybe-fee-tree [] b p e c))
  by 'p' = show (search m (derived-names (false ∷ true ∷ []) b p c l) (maybe-fee-tree [] b p e c))
  by _   = bad

asked-of : Char → Maybe (Nat → Question)
asked-of 'x' = just x-is
asked-of 'y' = just y-below-x
asked-of 'z' = just z-is
asked-of _   = nothing

said : Char → Maybe Bool
said '+' = just true
said '-' = just false
said _   = nothing

answers : List Char → Maybe Answers
answers []                 = just []
answers (q ∷ d ∷ a ∷ rest) = by (asked-of q) (numbers 1 (' ' ∷ d ∷ []) []) (said a) (answers rest)
  where
  by : Maybe (Nat → Question) → Maybe (List Nat) → Maybe Bool → Maybe Answers → Maybe Answers
  by (just q) (just (n ∷ [])) (just true)  (just l) = just ((q n , yes) ∷ l)
  by (just q) (just (n ∷ [])) (just false) (just l) = just ((q n , no) ∷ l)
  by _        _               _            _        = nothing
answers _                  = nothing

-- The numbers arrive with the last one first.
answered : Char → Maybe Answers → Maybe (List Nat) → String
answered w (just l) (just (m ∷ k ∷ c ∷ b ∷ e ∷ p ∷ [])) = reply w l p e b c k m
answered _ _        _                                   = bad

request : List Char → String
request (w ∷ cs) = to-slash cs []
  where
  back : List Char → List Char → List Char
  back []       ds = ds
  back (c ∷ cs) ds = back cs (c ∷ ds)
  to-slash : List Char → List Char → String
  to-slash []         ds = bad
  to-slash ('/' ∷ cs) ds = answered w (answers (back ds [])) (numbers 6 cs [])
  to-slash (c ∷ cs)   ds = to-slash cs (c ∷ ds)
request _ = bad

program : String → String
program input = each (lines (primStringToList input))
  where
  each : List (List Char) → String
  each []        = ""
  each ([] ∷ ls) = each ls
  each (l ∷ ls)  = request l & each ls
