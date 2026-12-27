{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA29L, the ways to make a page as compiled clients, with the coin queries. A line of its input is
--
--   <form> <way> <chunk> <credit> <allowance> <room> <store> <limit> <first> <query> <text> <event> ...
--
-- with all from the credit on as in CA28R.Program. The form `b` prints the symbols that are sent and
-- nothing else, and `s` prints for people as there. The ways are
--
--   o   CA28R's session as it is
--   k   the same, with each page made by pages of chunk + 1 transitions
--   r   `returning`, and `c` the same with chunks
--   m   `measuring`
--
-- No proof is imported.
module CA29L.Program where

open import Kics.Base
open import Agda.Builtin.Nat using (_<_)
open import Asking using (number)
open import CA11F.Machine using (length)
open import CA22M.Program using (store; only; words)
open import CA23D.Program using (events)
open import CA28R.Program using (frame; for-people; closed-line; as-letters)
open import CA28R.Session
open import CA28R.Compared using (output-by)
import CA28R.Frames as W
open import Saved.Coins
open import Saved.Funded as F using (Event)
open import Saved.Program using (symbols; wanted; query-of; none)
open import CA29L.Page
open import Agda.Builtin.Char using (Char)
open import Agda.Builtin.String using (String; primStringToList)

open Sending coins frame W.notice
open Whole coins frame W.notice (W.closing coins)

Client : Set
Client = {q : Coins} → Event → Session coins q → Sent q

whole : Making coins
whole = F.handle coins

way : Char → (chunk : Nat) → Maybe Client
way 'o' c = just handle
way 'k' c = just (keeping coins frame W.notice (in-chunks coins c))
way 'r' c = just (returning coins frame W.notice whole)
way 'c' c = just (returning coins frame W.notice (in-chunks coins c))
way 'm' c = just (measuring coins frame W.notice)
way _   c = nothing

shown-as : Char → Client → (room : Nat) → {q : Coins} → List Event → Opened coins q → Maybe String
shown-as 'b' f R es (closed why) = just (as-letters (if-room (R < length (W.closing coins why)) (W.closing coins why)))
shown-as 'b' f R es (opened s)   = just (as-letters (output-by coins frame W.notice f es s))
shown-as 's' f R es (closed why) = just (closed-line why)
shown-as 's' f R es (opened s)   = just (for-people f es s)
shown-as _   f R es o            = nothing

told : Maybe String → String
told (just s) = s
told nothing  = none

perform : List (List Char) → String
perform ((f ∷ []) ∷ (m ∷ []) ∷ n ∷ C ∷ P ∷ R ∷ (h ∷ []) ∷ l ∷ w ∷ k ∷ t ∷ b ∷ c ∷ s ∷ es) with only (number n) | only (number C) | only (number P) | only (number R) | store h | only (number l) | wanted w | query-of k t b c | symbols s | events es
... | just n | just C | just P | just R | just h | just l | just w | just q | just s | just es = by (way m n)
  where
  by : Maybe Client → String
  by (just g) = told (shown-as f g R es (open-session coins C P R l w q h s))
  by nothing  = none
... | _      | _      | _      | _      | _      | _      | _      | _      | _      | _       = none
perform _ = none

program : String → String
program input = perform (words (primStringToList input))
