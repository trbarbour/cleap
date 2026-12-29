{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA34M, `replay` and `early` as a compiled client, with the coin queries. A line of its input is
--
--   r <number> <pages>                                   what these pages need as credit
--   e <wanted> <longest> <budget> / <opening>            the pages of `early`, and what CA32M's second desk
--                                                        says of them, for people
--
-- and otherwise one of CA33M.Program, whose `d` has pages that are given. No proof is imported.
module CA34M.Program where

open import Kics.Base
open import Asking using (number; _&_)
open import CA22M.Program using (only; words)
open import CA25I.Desk using (Command)
open import CA33M.Planning using (pages-for)
import CA33M.Program as Planned
open import CA32M.Moving using (Budget)
open import CA34M.Schedules
open import Saved.Coins
open import Saved.Program using (none)
open import Agda.Builtin.Char using (Char)
open import Agda.Builtin.String using (String; primStringToList; primShowNat)

all-numbers : List (List Char) → Maybe (List Nat)
all-numbers []       = just []
all-numbers (w ∷ ws) = by (only (number w)) (all-numbers ws)
  where
  by : Maybe Nat → Maybe (List Nat) → Maybe (List Nat)
  by (just n) (just ns) = just (n ∷ ns)
  by _        _         = nothing

needed : Maybe (List Nat) → String
needed (just (T ∷ ns)) = primShowNat (replay T ns) & "\n"
needed _               = none

chosen : Maybe Nat → Maybe Nat → List (List Char) → String
chosen (just D) (just L) ws = Planned.given ws by
  where
  by : List Budget → List (Command coins) → String
  by (b ∷ []) cs = Planned.with-desk b cs (pages-for (early D L))
  by _        cs = none
chosen _ _ ws = none

perform : List (List Char) → String
perform (('r' ∷ []) ∷ ws)         = needed (all-numbers ws)
perform (('e' ∷ []) ∷ D ∷ L ∷ ws) = chosen (only (number D)) (only (number L)) ws
perform ws                        = Planned.perform ws

program : String → String
program input = perform (words (primStringToList input))
