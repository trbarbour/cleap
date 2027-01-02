{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA38O, EXECUTABLE SUPPORT: CA37O.Program behind the check. A request is two lines. The first one is for whoever
-- runs the client:
--
--   g <longest> <most>     the second line is checked with these limits, and then goes to CA37O.Program as it is
--   v <longest> <most>     the same check, and only its verdict is printed
--   n                      no check
--
-- The two limits are numerals, too. They go through the same check first, with limits of its own that are fixed here.
module CA38O.Program where

open import Kics.Base
open import CA22M.Program using (words ; codes)
open import CA31O.Program using (all-numbers)
import CA37O.Program as Limited
open import CA38O.Check
open import Agda.Builtin.Char using (Char)
open import Agda.Builtin.String using (String ; primStringToList)

verdict : (longest most : Nat) → String → Verdict
verdict longest most line = check longest most (codes (primStringToList line))

named : Verdict → String
named fine            = "fine\n"
named too-long        = "too long\n"
named malformed       = "malformed\n"
named too-many-digits = "too many digits\n"

-- CA37O's client sees the line only if it is fine.
passed : Verdict → String → String
passed fine line = Limited.program line
passed v    _    = named v

guarded : (longest most : Nat) → String → String
guarded longest most line = passed (verdict longest most line) line

-- At most 20 characters, and 6 digits for each of the two
limits-of : List Char → Maybe (Char × (Nat × Nat))
limits-of cs = by (check 20 6 (codes cs)) (words cs)
  where
  both : Char → Maybe (List Nat) → Maybe (Char × (Nat × Nat))
  both t (just (l ∷ m ∷ [])) = just (t , (l , m))
  both t _                   = nothing
  by : Verdict → List (List Char) → Maybe (Char × (Nat × Nat))
  by fine ((t ∷ []) ∷ ws) = both t (all-numbers ws)
  by _    _               = nothing

program : (limits line : String) → String
program limits line = by (primStringToList limits)
  where
  checked : Maybe (Char × (Nat × Nat)) → String
  checked (just ('g' , (l , m))) = guarded l m line
  checked (just ('v' , (l , m))) = named (verdict l m line)
  checked _                      = "no limits\n"
  by : List Char → String
  by ('n' ∷ []) = Limited.program line
  by cs         = checked (limits-of cs)
