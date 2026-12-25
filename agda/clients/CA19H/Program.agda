{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA19H, EXECUTABLE SUPPORT: what the compiled comparison prints for each line of its
-- input. The verified core doesn't import it. A request is a search, what is asked of it,
-- and the numbers t, b, c, the solver's budget and the fuel, such as `da 4 4 2 99 5`.
--   d    the pruned answers with the status by the rule
--   w    the control: the same, after a walk through the reference
--   s    step CA18B's settled report
--   r    the reference
--   e    the query outside the rule
-- `a` asks for the status and all payments, `s` for the status alone.
module CA19H.Program where

open import Kics.Base
open import Kics.Runtime using (Outcome; status; Status; exhausted; cut)
open import Asking using (_&_)
open import CA11H.Workload using (tied; result)
open import CA12D.Program using (numbers; print; lines)
open import CA18B.Payment using (settled-report)
open import CA19H.Direct
open import CA19H.Early using (outcome-of)
open import Agda.Builtin.Char using (Char)
open import Agda.Builtin.String using (String; primStringToList)

searched : Char → (t b c k m : Nat) → Maybe (Outcome (Nat × Nat))
searched 'd' t b c k m = just (direct t b c k m)
searched 'w' t b c k m = just (walking t b c k m)
searched 's' t b c k m = just (settled-report t b c k m)
searched 'r' t b c k m = just (result tied t b c m)
searched 'e' t b c k m = just (outcome-of t b c m)
searched _   t b c k m = nothing

showStatus : Status → String
showStatus exhausted = "exhausted\n"
showStatus cut       = "cut\n"

shown : Char → Maybe (Outcome (Nat × Nat)) → String
shown 'a' (just o) = print o
shown 's' (just o) = showStatus (status o)
shown _   _        = "not a request\n"

-- The numbers arrive with the last one first.
respond : Char → Char → Maybe (List Nat) → String
respond e d (just (m ∷ k ∷ c ∷ b ∷ t ∷ [])) = shown d (searched e t b c k m)
respond _ _ _                               = "not a request\n"

program : String → String
program input = each (lines (primStringToList input))
  where
  each : List (List Char) → String
  each []                  = ""
  each ([] ∷ ls)           = each ls
  each ((e ∷ d ∷ cs) ∷ ls) = respond e d (numbers 5 cs []) & each ls
  each ((_ ∷ []) ∷ ls)     = "not a request\n" & each ls
