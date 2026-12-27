{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA26Q, the desk as a compiled client, with the coin queries. A line of its input is
--
--   <way> <credit> <input> <slots> <commands> <command> <command> ...
--
-- with the ways `r`, reserving, and `s`, sharing, and the commands of CA25I.Program. For each
-- it prints what is seen, and after strokes the transitions and the symbols charged. No proof
-- is imported.
module CA26Q.Program where

open import Kics.Base
open import Asking using (number; _&_)
open import CA22M.Program using (only; words)
open import CA24A.Declining as G using (passed; declined)
open import CA25I.Program using (said; why; commands)
open import Saved.Coins
open import Saved.Program using (letters; none)
open import CA26Q.Desk
open import Agda.Builtin.Char using (Char)
open import Agda.Builtin.String using (String; primStringToList; primStringFromList; primShowNat)

saw : Seen coins → String
saw (refused r)           = why r
saw out-of-input          = "out of input"
saw no-slot               = "no slot"
saw (unfunded T C)        = "unfunded " & primShowNat T & " " & primShowNat C
saw (opened n T)          = "opened " & primShowNat n & " " & primShowNat T
saw (told (passed o))     = said o
saw (told (declined T C)) = "declined " & primShowNat T & " " & primShowNat C
saw (its-text s)          = primStringFromList (letters s)
saw no-text               = "no text"
saw closed                = "closed"
saw nobody                = "nobody"
saw out-of-commands       = "out of commands"

line : Seen coins → (n m : Nat) → String
line o n m = saw o & " | " & primShowNat n & " | " & primShowNat m & "\n"

lines : List (Line coins) → String
lines []                   = ""
lines ((o , (n , m)) ∷ os) = line o n m & lines os

way : Char → Maybe Policy
way 'r' = just reserving
way 's' = just sharing
way _   = nothing

perform : List (List Char) → String
perform ((w ∷ []) ∷ C ∷ I ∷ S ∷ m ∷ ws) with way w | only (number C) | only (number I) | only (number S) | only (number m) | commands ws
... | just ρ | just C | just I | just S | just m | just cs = lines (serve coins ρ m (says coins cs) (opening-desk coins C I S))
... | _      | _      | _      | _      | _      | _       = none
perform _ = none

program : String → String
program input = perform (words (primStringToList input))
