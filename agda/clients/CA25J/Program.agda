{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA25J, a compiled client. A line of its input is that of CA24A.Program:
--
--   <way><tree> <n> <first> <store> <number> <credit> <event> <event> ...
--
-- and it prints what that one prints: for each event what is seen, and the transitions
-- charged. After each event it pauses, so that the driver can look at the memory. The way is
--
--   f    CA25J.Frugal
--   a    CA24A.Declining by the rule while-able: the same with counted requests
--   g    charges what was granted     (CA25J.Wrong)
--   r    a move gives the credit back (the same)
--
-- No proof is imported.
module CA25J.Program where

open import Kics.Base
open import Kics.Runtime using (Tree)
open import Asking using (number; _&_)
open import CA11J.RoundsStores using (Keeping)
open import CA21D.Reading using (Read; read; too-long; no-number) renaming (number to is-number)
open import CA23D.Limited
open import CA23D.Program using (tree; store; words; only; events; codes; none)
open import CA24A.Declining using (Seen; Guarded; _charging_leaving_; while-able; guarded)
open import CA24A.Program using (saw)
open import CA25J.Frugal
open import CA25J.Wrong
open import Agda.Builtin.Char using (Char)
open import Agda.Builtin.String using (String; primStringToList; primShowNat)

data Talk : Set where
  ended    : Talk
  says     : String → Talk → Talk
  at-pause : Talk → Talk

one-line : String → Talk
one-line text = says text ended

Way : Set
Way = (Nat → Tree Nat) → (first n credit : Nat) → Event → Client Nat → Guarded Nat

way : Char → Maybe Way
way 'f' = just λ build first n C → safely build first n
way 'a' = just λ build first n C → guarded while-able build first n
way 'g' = just λ build first n C → by-the-grant build first n
way 'r' = just λ build first n C → refreshing build first n C
way _   = nothing

talking : (Event → Client Nat → Guarded Nat) → List Event → Client Nat → Talk
talking f []       c = ended
talking f (e ∷ es) c = seen (f e c)
  where
  seen : Guarded Nat → Talk
  seen (o charging n leaving c) = says (saw o & " | " & primShowNat n & "\n") (at-pause (talking f es c))

talk : String → Talk
talk input = begin-with (words (primStringToList input))
  where
  started : (Nat → Talk) → Read → Talk
  started f (is-number T) = f T
  started f too-long      = one-line "too long\n"
  started f no-number     = one-line "no number\n"

  begin-with : List (List Char) → Talk
  begin-with ((w ∷ t ∷ []) ∷ n ∷ first ∷ (h ∷ []) ∷ T ∷ C ∷ es) with way w | tree t | only (number n) | only (number first) | store h | only (number C) | events es
  ... | just f | just build | just n | just m | just h | just C | just es = started (λ T → talking (f build m n C) es (begun build m n h T C)) (read 40 (codes T))
  ... | _      | _          | _      | _      | _      | _      | _       = one-line none
  begin-with _ = one-line none
