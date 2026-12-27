{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA27Q, the desk as a compiled client, with the coin queries. A line of its input is
--
--   <way> <credit> <allowance> <input> <slots> <commands> <command> <command> ...
--
-- with the ways `r`, reserving, and `s`, sharing, and the commands of CA25I.Program. For each it
-- prints what is seen, and after strokes the transitions made again, the new ones, and the
-- symbols read. The way `o` is CA26Q's desk, reserving, which has no allowance: it is here to be timed
-- with the same printing, and shows no new transitions. No proof is imported.
module CA27Q.Program where

open import Kics.Base
open import Asking using (number; _&_)
open import CA22M.Program using (only; words)
open import CA23D.Limited using (answered)
open import CA24A.Declining as G using ()
open import CA25I.Program using (said; commands)
open import CA25I.Desk using (Command)
import CA26Q.Desk as D
import CA26Q.Program as Q
open import Kics.Runtime using (cut)
open import Saved.Coins
open import Saved.Program using (letters; none)
open import CA27Q.Shared
open import Agda.Builtin.Char using (Char)
open import Agda.Builtin.String using (String; primStringToList; primStringFromList; primShowNat)

ended : Last coins → String
ended (its-text s) = primStringFromList (letters s)
ended wrong-number = "wrong number"
ended (unpaid m)   = "unpaid " & primShowNat m

saw : Seen coins → String
saw (passed o)          = Q.saw o
saw (out-of-pages vs T) = "out of pages " & said (answered vs T cut)
saw (at-the-end n l)    = "end " & primShowNat n & " " & ended l

line : Seen coins → (n a m : Nat) → String
line o n a m = saw o & " | " & primShowNat n & " | " & primShowNat a & " | " & primShowNat m & "\n"

lines : List (Line coins) → String
lines []                         = ""
lines ((o , (n , (a , m))) ∷ os) = line o n a m & lines os

old-lines : List (D.Line coins) → String
old-lines []                   = ""
old-lines ((o , (n , m)) ∷ os) = line (passed o) n 0 m & old-lines os

served : Char → (C P I S m : Nat) → List (Command coins) → String
served 'r' C P I S m cs = lines (serve coins D.reserving m (says coins cs) (opening-desk coins C P I S))
served 's' C P I S m cs = lines (serve coins D.sharing m (says coins cs) (opening-desk coins C P I S))
served 'o' C P I S m cs = old-lines (D.serve coins D.reserving m (D.says coins cs) (D.opening-desk coins C I S))
served _   C P I S m cs = none

perform : List (List Char) → String
perform ((w ∷ []) ∷ C ∷ P ∷ I ∷ S ∷ m ∷ ws) with only (number C) | only (number P) | only (number I) | only (number S) | only (number m) | commands ws
... | just C | just P | just I | just S | just m | just cs = served w C P I S m cs
... | _      | _      | _      | _      | _      | _       = none
perform _ = none

program : String → String
program input = perform (words (primStringToList input))
