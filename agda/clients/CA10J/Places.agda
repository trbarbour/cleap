{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA10J, the client that looks at labels, compiled with its evidence. The request
-- `<program> <n> <fuel> <extra>` is answered with the left-first answers at that fuel, and for each of
-- them the place of that very occurrence in the right-first list with `extra` more fuel. The client is CA10A's
-- own, unchanged, and it never sees which search it was given.
-- programs: u `upTo n`, z the pair of zeros (n is ignored), t `triangle n`, i `loose n`.
module CA10J.Places where

open import Kics.Base
open import Kics.Runtime using (Outcome)
open import Meaning.Demand using (Val)
open import Search.Programs using (up-to; two-zeros)
open import Asking using (number; last; showOutcome; _&_)
import CA10F.Workload as W
open import CA10A.Consumer using (provided; places)
open import CA10A.Served using (showPlaces)
open import CA10J.Linked
open import CA10J.RightFirst
open import Agda.Builtin.Char using (Char)
open import Agda.Builtin.String using (String; primStringToList)

programs : Char → Nat → Maybe Linked
programs 'u' n = just (query (up-to n))
programs 'z' n = just (query two-zeros)
programs 't' n = just (member W.full n)
programs 'i' n = just (member W.independent n)
programs _   _ = nothing

-- Both searches get the same fuel; `extra` more is given to the second.
answer : Linked → (fuel extra : Nat) → String
answer p fuel extra =
  showOutcome (ty p) (leftward p fuel) & showOutcome (ty p) (rightward p (fuel + extra))
  & showPlaces (places (provided _ (left-first p fuel)) (provided _ (right-first p (fuel + extra))))

program : String → String
program input = read (primStringToList input)
  where
  extra : Maybe Linked → Maybe (Nat × List Char) → String
  extra (just p) (just (fuel , ' ' ∷ cs)) with last cs
  ... | just more = answer p fuel more
  ... | nothing   = "not a request\n"
  extra _ _ = "not a request\n"

  read : List Char → String
  read (w ∷ ' ' ∷ cs) with number cs
  ... | just (n , ' ' ∷ ds) = extra (programs w n) (number ds)
  ... | _                   = "not a request\n"
  read _ = "not a request\n"
