{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA31M, the desk as a compiled client, with the coin queries. A line of its input is
--
--   <way> <credit> <allowance> <room> <input> <slots> <commands> <command> <command> ...
--
-- as in CA29K.Program, with the same words. The ways are
--
--   b, s, a   CA31M.Adding, and without the credit for a replay the old search is kept. b prints the
--             symbols that are sent and nothing else, s is for people, and a prints both sums after each
--             command, and at the end after the first word and after each last frame
--   d, e, f   the same, but without that credit a page is declined
--   m, n      CA30S's desk, which works out a third part, printed as b, for both ways without credit
--   x         the wrong desk `twice`, printed as a
--   y         the wrong desk `onto-rest`, printed as b
--
-- No proof is imported.
module CA31M.Program where

open import Kics.Base
open import Asking using (number)
open import CA22M.Program using (only; words)
open import CA25I.Program using (commands)
open import CA25I.Desk using (Command)
open import CA29K.Room as Room using (says)
import CA29K.Frames as W
open import CA29K.Program using (frame; for-people; as-letters)
import CA30L.Kept as L
open import CA30L.Program using (show)
open import CA30M.Returning using (When-short; keep-it; refuse-it)
open import CA30S.Joined using (module Joined)
open import Saved.Coins
open import Saved.Program using (none)
open import CA31M.Adding
open import CA31M.Compared
open import Agda.Builtin.Char using (Char)
open import Agda.Builtin.String using (String; primStringToList)

module Now (σ : When-short) = Adding coins σ frame W.notice W.full
module Third (σ : When-short) = Joined coins σ frame W.notice W.full
module Starts = L.Keeping coins frame W.notice W.full
module By = Wrong coins keep-it frame W.notice W.full

lines : When-short → (C P R I S m : Nat) → List (Command coins) → List (Room.Line coins)
lines σ C P R I S m cs = Now.all-lines σ m (says coins cs) (Starts.start C P R I S)

all-sums : ((m : Nat) → Room.Caller coins → L.Desk coins → List L.Sums) → (m : Nat) → Starts.Start → List (Command coins) → String
all-sums f m (Starts.too-small _) cs = ""
all-sums f m (Starts.started d)   cs = show (f m (says coins cs) d)

wrong-lines : (m : Nat) → Starts.Start → List (Command coins) → List (Room.Line coins)
wrong-lines m d@(Starts.too-small _) cs = Starts.all-lines m (says coins cs) d
wrong-lines m (Starts.started d)     cs = By.serve-by By.onto-rest m (says coins cs) d

served : Char → (C P R I S m : Nat) → List (Command coins) → String
served 'b' C P R I S m cs = as-letters (lines keep-it C P R I S m cs)
served 's' C P R I S m cs = for-people (lines keep-it C P R I S m cs)
served 'a' C P R I S m cs = all-sums (Now.books keep-it) m (Starts.start C P R I S) cs
served 'd' C P R I S m cs = as-letters (lines refuse-it C P R I S m cs)
served 'e' C P R I S m cs = for-people (lines refuse-it C P R I S m cs)
served 'f' C P R I S m cs = all-sums (Now.books refuse-it) m (Starts.start C P R I S) cs
served 'm' C P R I S m cs = as-letters (Third.all-lines keep-it m (says coins cs) (Starts.start C P R I S))
served 'n' C P R I S m cs = as-letters (Third.all-lines refuse-it m (says coins cs) (Starts.start C P R I S))
served 'x' C P R I S m cs = all-sums (By.books-by By.twice) m (Starts.start C P R I S) cs
served 'y' C P R I S m cs = as-letters (wrong-lines m (Starts.start C P R I S) cs)
served _   C P R I S m cs = none

perform : List (List Char) → String
perform ((w ∷ []) ∷ C ∷ P ∷ R ∷ I ∷ S ∷ m ∷ ws) with only (number C) | only (number P) | only (number R) | only (number I) | only (number S) | only (number m) | commands ws
... | just C | just P | just R | just I | just S | just m | just cs = served w C P R I S m cs
... | _      | _      | _      | _      | _      | _      | _       = none
perform _ = none

program : String → String
program input = perform (words (primStringToList input))
