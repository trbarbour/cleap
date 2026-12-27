{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA29K, the desk as a compiled client, with the coin queries. A line of its input is
--
--   <way> <credit> <allowance> <room> <input> <slots> <commands> <command> <command> ...
--
-- with the commands of CA25I.Program. The ways are
--
--   b    CA29K.Room. It prints the symbols that are sent and nothing else, not even an end of line.
--        So the length of what it prints is what `limits` is about
--   s    the same desk, for people: each line as CA27Q.Program prints it
--   c, w, r   the desks that are wrong on purpose, printed as `b`: `first-come`, `as-it-was`, `refunding`
--   p    `refunding`, printed as `s`
--   o    CA27Q's desk, which knows no room, with its words written in the same way
--
-- No proof is imported.
module CA29K.Program where

open import Kics.Base
open import Asking using (number; _&_)
open import CA22B.Text using (Symbol)
open import CA22M.Program using (only; words)
open import CA25I.Program using (commands)
open import CA25I.Desk using (Command)
open import CA26Q.Desk using (reserving)
open import CA27Q.Program using () renaming (saw to saw-before)
open import CA27Q.Shared as S using ()
open import Saved.Coins
open import Saved.Program using (letters; none)
open import CA29K.Room
import CA29K.Frames as W
open import CA29K.Compared
open import Agda.Builtin.Char using (Char)
open import Agda.Builtin.String using (String; primStringToList; primStringFromList; primShowNat)

frame : S.Seen coins → List Symbol
frame = W.frame coins λ { (x , y) → x ∷ y ∷ [] }

open Sending coins frame W.notice W.full
open Wrong coins frame W.notice W.full

saw : Shows coins → String
saw (passed o)  = saw-before o
saw withheld    = "withheld"
saw out-of-room = "out of room"

for-people : List (Line coins) → String
for-people []                         = ""
for-people ((o , (n , (a , i))) ∷ ls) = saw o & " | " & primShowNat n & " | " & primShowNat a & " | " & primShowNat i & "\n" & for-people ls

as-letters : List (Line coins) → String
as-letters ls = primStringFromList (letters (sent ls))

by-desk : (Command coins → Desk coins → Served) → (m : Nat) → Start → List (Command coins) → List (Line coins)
by-desk f m d@(too-small _) cs = all-lines m (says coins cs) d
by-desk f m (started d)     cs = serve-by f m (says coins cs) d

served : Char → (C P R I S m : Nat) → List (Command coins) → String
served 'b' C P R I S m cs = as-letters (all-lines m (says coins cs) (start C P R I S))
served 's' C P R I S m cs = for-people (all-lines m (says coins cs) (start C P R I S))
served 'c' C P R I S m cs = as-letters (by-desk first-come m (start C P R I S) cs)
served 'w' C P R I S m cs = as-letters (by-desk as-it-was m (start C P R I S) cs)
served 'r' C P R I S m cs = as-letters (by-desk refunding m (start C P R I S) cs)
served 'p' C P R I S m cs = for-people (by-desk refunding m (start C P R I S) cs)
served 'o' C P R I S m cs = as-letters (as-lines (S.serve coins reserving m (S.says coins cs) (S.opening-desk coins C P I S)))
served _   C P R I S m cs = none

perform : List (List Char) → String
perform ((w ∷ []) ∷ C ∷ P ∷ R ∷ I ∷ S ∷ m ∷ ws) with only (number C) | only (number P) | only (number R) | only (number I) | only (number S) | only (number m) | commands ws
... | just C | just P | just R | just I | just S | just m | just cs = served w C P R I S m cs
... | _      | _      | _      | _      | _      | _      | _       = none
perform _ = none

program : String → String
program input = perform (words (primStringToList input))
