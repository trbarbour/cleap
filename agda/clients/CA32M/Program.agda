{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA32M, desks one after another as a compiled client, with the coin queries. A line of its input is
--
--   <way> <budget> <budget> ... / <opening> <page> <page> ...
--
-- A budget is <credit> <allowance> <room> <input> <slots> <commands>. The opening and the pages are commands
-- of CA25I.Program: `o l 999 s <query> <text>`, and `t 0 p1,5`. Each budget is a desk of its own. The caller
-- opens the text there, replays it, and asks for the pages. If no page came the next desk has its turn. The
-- ways are
--
--   k, p   Moving, and without the credit for a replay the old search is kept. k prints the symbols that
--          are sent, and an end of line for each desk; p is for people
--   d, q   the same, but without that credit a page is declined
--   a, b   all the commands as they are, whatever is replied, at one desk, for people; without and with
--          declined pages. So also a caller that asks again and again
--
-- No proof is imported.
module CA32M.Program where

open import Kics.Base
open import Asking using (number; _&_)
open import CA11J.Rounds using (Request)
open import CA22M.Program using (only; words)
open import CA23D.Limited using (page)
open import CA25I.Program using (commands)
open import CA25I.Desk using (Command; open-text; tell)
open import CA29K.Room using (Line; Caller; says)
import CA29K.Frames as W
open import CA29K.Program using (frame; for-people; as-letters)
open import CA30M.Returning using (When-short; keep-it; refuse-it)
open import Saved.Coins
open import Saved.Header using (as-stored)
open import Saved.Program using (none)
open import CA32M.Moving
open import Agda.Builtin.Char using (Char)
open import Agda.Builtin.String using (String; primStringToList)

module At (σ : When-short) = Desks coins σ frame W.notice W.full

each : (List (Line coins) → String) → List (List (Line coins)) → String
each f []         = ""
each f (ls ∷ lss) = f ls & "\n" & each f lss

pages-in : List (Command coins) → Maybe (List Request)
pages-in []                      = just []
pages-in (tell zero (page r) ∷ cs) = also (pages-in cs)
  where
  also : Maybe (List Request) → Maybe (List Request)
  also (just rs) = just (r ∷ rs)
  also nothing   = nothing
pages-in _                       = nothing

caller : List (Command coins) → Maybe (Caller coins)
caller (open-text l as-stored q h s ∷ cs) = by (pages-in cs)
  where
  by : Maybe (List Request) → Maybe (Caller coins)
  by (just rs) = just (going-on coins l q h s rs)
  by nothing   = nothing
caller _ = nothing

served : Char → List Budget → List (Command coins) → String
served w bs cs = by w (caller cs) bs
  where
  by : Char → Maybe (Caller coins) → List Budget → String
  by 'k' (just k) bs       = each as-letters (At.attempts keep-it (λ _ → k) bs)
  by 'p' (just k) bs       = each for-people (At.attempts keep-it (λ _ → k) bs)
  by 'd' (just k) bs       = each as-letters (At.attempts refuse-it (λ _ → k) bs)
  by 'q' (just k) bs       = each for-people (At.attempts refuse-it (λ _ → k) bs)
  by 'a' _        (b ∷ []) = for-people (At.at-desk keep-it b (says coins cs))
  by 'b' _        (b ∷ []) = for-people (At.at-desk refuse-it b (says coins cs))
  by _   _        _        = none

more : Maybe Budget → Maybe (List Budget × List (List Char)) → Maybe (List Budget × List (List Char))
more (just b) (just (bs , ws)) = just (b ∷ bs , ws)
more _        _                = nothing

budget-of : (C P R I S m : List Char) → Maybe Budget
budget-of C P R I S m with only (number C) | only (number P) | only (number R) | only (number I) | only (number S) | only (number m)
... | just C | just P | just R | just I | just S | just m = just (budget C P R I S m)
... | _      | _      | _      | _      | _      | _      = nothing

budgets : List (List Char) → Maybe (List Budget × List (List Char))
budgets (('/' ∷ []) ∷ ws)            = just ([] , ws)
budgets (C ∷ P ∷ R ∷ I ∷ S ∷ m ∷ ws) = more (budget-of C P R I S m) (budgets ws)
budgets _                            = nothing

perform : List (List Char) → String
perform ((w ∷ []) ∷ ws) with budgets ws
... | nothing         = none
... | just (bs , ws′) with commands ws′
...   | just cs = served w bs cs
...   | nothing = none
perform _ = none

program : String → String
program input = perform (words (primStringToList input))
