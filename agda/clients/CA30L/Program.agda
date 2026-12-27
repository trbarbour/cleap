{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA30L, the desk as a compiled client, with the coin queries. A line of its input is
--
--   <way> <credit> <allowance> <room> <input> <slots> <commands> <command> <command> ...
--
-- as in CA29K.Program, with the same words. The ways are
--
--   b, s   CA30L.Kept. The first prints the symbols that are sent and nothing else, the second for people
--   a      the same desk. It prints both sums after each command, and at the end after the first word
--          and after each last frame
--   o      CA29K's desk, printed as b
--   g, u   the desks that are wrong on purpose, printed as b: `unnoticed` and `unreturned`
--
-- No proof is imported.
module CA30L.Program where

open import Kics.Base
open import Asking using (number; _&_)
open import CA22M.Program using (only; words)
open import CA25I.Program using (commands)
open import CA25I.Desk using (Command)
open import CA29K.Room as Room using (says)
import CA29K.Frames as W
open import CA29K.Program using (frame; for-people; as-letters)
open import Saved.Coins
open import Saved.Program using (none)
open import CA30L.Kept
open import CA30L.Compared
open import Agda.Builtin.Char using (Char)
open import Agda.Builtin.String using (String; primStringToList; primShowNat)

open Keeping coins frame W.notice W.full
open Wrong coins frame W.notice W.full

by-desk : (Command coins → Desk coins → Served) → (m : Nat) → Start → List (Command coins) → List (Room.Line coins)
by-desk f m d@(too-small _) cs = all-lines m (says coins cs) d
by-desk f m (started d)     cs = serve-by f m (says coins cs) d

show : List Sums → String
show []              = ""
show (owing f a ∷ ws) = primShowNat f & " " & primShowNat a & "\n" & show ws

all-sums : (m : Nat) → Start → List (Command coins) → List Sums
all-sums m (too-small _) cs = []
all-sums m (started d)   cs = books m (says coins cs) d

served : Char → (C P R I S m : Nat) → List (Command coins) → String
served 'b' C P R I S m cs = as-letters (all-lines m (says coins cs) (start C P R I S))
served 's' C P R I S m cs = for-people (all-lines m (says coins cs) (start C P R I S))
served 'a' C P R I S m cs = show (all-sums m (start C P R I S) cs)
served 'o' C P R I S m cs = as-letters (Scan.all-lines m (says coins cs) (Scan.start C P R I S))
served 'g' C P R I S m cs = as-letters (by-desk unnoticed m (start C P R I S) cs)
served 'u' C P R I S m cs = as-letters (by-desk unreturned m (start C P R I S) cs)
served _   C P R I S m cs = none

perform : List (List Char) → String
perform ((w ∷ []) ∷ C ∷ P ∷ R ∷ I ∷ S ∷ m ∷ ws) with only (number C) | only (number P) | only (number R) | only (number I) | only (number S) | only (number m) | commands ws
... | just C | just P | just R | just I | just S | just m | just cs = served w C P R I S m cs
... | _      | _      | _      | _      | _      | _      | _       = none
perform _ = none

program : String → String
program input = perform (words (primStringToList input))
