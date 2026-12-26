{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA24A, a compiled client. A line of its input is that of CA23D.Program:
--
--   <way><tree> <n> <first> <store> <number> <credit> <event> <event> ...
--
-- It prints for each event what is seen, and after a stroke the transitions charged. Trees,
-- stores and events are those of CA23D.Program. The way is
--
--   a    CA24A.Declining, by the rule while-able
--   o    the same, by the rule when-ready
--   n    CA23D.Limited, without a guard
--   l    compares too late        (CA24A.Compared, wrong on purpose)
--   s    compares with the number given at first  (the same)
--
-- No proof is imported.
module CA24A.Program where

open import Kics.Base
open import Kics.Runtime using (Tree)
open import Asking using (number; _&_)
open import CA11J.RoundsStores using (Keeping)
open import CA21D.Reading using (Read; read; too-long; no-number) renaming (number to is-number)
open import CA23D.Limited
open import CA23D.Program using (said; tree; store; words; only; events; codes; none)
open import CA24A.Declining
open import CA24A.Compared
open import Agda.Builtin.Char using (Char)
open import Agda.Builtin.String using (String; primStringToList; primShowNat)

saw : Seen Nat → String
saw (passed o)     = said o
saw (declined T C) = "declined " & primShowNat T & " " & primShowNat C

lines : List (Seen Nat × Nat) → String
lines []             = ""
lines ((o , n) ∷ os) = saw o & " | " & primShowNat n & "\n" & lines os

way : Char → Maybe ((Nat → Tree Nat) → (first n : Nat) → Keeping → (credit : Nat) → List Event → Nat → List (Seen Nat × Nat))
way 'a' = just λ build first n h C es T → see-all while-able build first n es (begun build first n h T C)
way 'o' = just λ build first n h C es T → see-all when-ready build first n es (begun build first n h T C)
way 'n' = just λ build first n h C es T → see-by (λ e c → let-through (step build first n e c)) es (begun build first n h T C)
way 'l' = just λ build first n h C es T → see-by (late build first n) es (begun build first n h T C)
way 's' = just λ build first n h C es T → see-by (stale build first n T) es (begun build first n h T C)
way _   = nothing

program : String → String
program input = begin-with (words (primStringToList input))
  where
  started : (Nat → List (Seen Nat × Nat)) → Read → String
  started f (is-number T) = lines (f T)
  started f too-long      = "too long\n"
  started f no-number     = "no number\n"

  begin-with : List (List Char) → String
  begin-with ((w ∷ t ∷ []) ∷ n ∷ first ∷ (h ∷ []) ∷ T ∷ C ∷ es) with way w | tree t | only (number n) | only (number first) | store h | only (number C) | events es
  ... | just f | just build | just n | just m | just h | just C | just es = started (f build m n h C es) (read 40 (codes T))
  ... | _      | _          | _      | _      | _      | _      | _       = none
  begin-with _ = none
