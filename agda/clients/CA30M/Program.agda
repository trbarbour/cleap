{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA30M, the desk as a compiled client, with the coin queries. A line of its input is
--
--   <way> <credit> <allowance> <room> <input> <slots> <commands> <command> <command> ...
--
-- as in CA29K.Program, with the same words. The ways are
--
--   b, s   CA30M.Returning. Without the credit for a replay the old search is kept
--   d, e   the same desk. Without that credit a page is declined
--   o, p   CA29K's desk
--   l      the wrong desk of CA30M.Compared, which lends what a replay needs
--
-- The first of each two prints the symbols that are sent and nothing else, the second, as does l,
-- for people.
-- No proof is imported.
module CA30M.Program where

open import Kics.Base
open import Asking using (number)
open import CA22M.Program using (only; words)
open import CA25I.Program using (commands)
open import CA25I.Desk using (Command)
open import CA29K.Room
import CA29K.Frames as W
import CA27Q.Shared as S
open import CA29K.Program using (frame; for-people; as-letters)
open import CA30M.Returning
open import CA30M.Compared
import CA29K.Compared as K
open import Saved.Coins
open import Saved.Program using (none)
open import Agda.Builtin.Char using (Char)
open import Agda.Builtin.String using (String; primStringToList)

module Before = Sending coins frame W.notice W.full
module Keeps = Returning coins keep-it frame W.notice W.full
module Declines = Returning coins refuse-it frame W.notice W.full
module By = K.Wrong coins frame W.notice W.full
module Lends = Wrong coins keep-it frame W.notice W.full

served : Char → (C P R I S m : Nat) → List (Command coins) → String
served 'b' C P R I S m cs = as-letters (Keeps.all-lines m (says coins cs) (Before.start C P R I S))
served 's' C P R I S m cs = for-people (Keeps.all-lines m (says coins cs) (Before.start C P R I S))
served 'd' C P R I S m cs = as-letters (Declines.all-lines m (says coins cs) (Before.start C P R I S))
served 'e' C P R I S m cs = for-people (Declines.all-lines m (says coins cs) (Before.start C P R I S))
served 'o' C P R I S m cs = as-letters (Before.all-lines m (says coins cs) (Before.start C P R I S))
served 'p' C P R I S m cs = for-people (Before.all-lines m (says coins cs) (Before.start C P R I S))
served 'l' C P R I S m cs = for-people (By.serve-by Lends.lending m (says coins cs) (S.opening-desk coins C P I S with-room R))
served _   C P R I S m cs = none

perform : List (List Char) → String
perform ((w ∷ []) ∷ C ∷ P ∷ R ∷ I ∷ S ∷ m ∷ ws) with only (number C) | only (number P) | only (number R) | only (number I) | only (number S) | only (number m) | commands ws
... | just C | just P | just R | just I | just S | just m | just cs = served w C P R I S m cs
... | _      | _      | _      | _      | _      | _      | _       = none
perform _ = none

program : String → String
program input = perform (words (primStringToList input))
