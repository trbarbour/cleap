{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA27C, EXECUTABLE SUPPORT: what the compiled comparison prints for each line of its
-- input. The verified core doesn't import it. A request is a query, a way to ask, and seven
-- numbers: four of the query, two solver budgets and the fuel.
--
--   w t u b c   CA19F's `wider`        c t 0 b c   CA11H's `change`
--   d t 0 b 0   CA19F's `weighed`      l t n a 0   CA25A's `late`
--
--   k  the first budget alone          l  the second one alone
--   e  the first, and the second if the first doesn't tell
--   f  the same, with the second one first
--   s  one search with both budgets    b  both, always, and each status before the reply
--   t  the second budget, and the skipped subtrees that it doesn't know searched: settled
--
-- The reply is the list and the status, where u is unknown.
module CA27C.Program where

open import Kics.Base
open import Kics.Runtime using (Outcome; outcome; Status; exhausted; cut; Supply)
open import Kics.Types using (Pairᴸ)
open import Link.Places using (Curried)
open import Link.Read using (Envᴸ)
open import Meaning.Demand using (Ctx; ∅; _▸_; nat; _⊗_; Exp)
open import Search.Programs using (numᴸ)
open import Asking using (_&_)
open import CA12D.Program using (numbers; lines)
open import CA15E.Prune using (Told; it-is; not-known)
open import CA19F.Client using (Offer; tree; ask)
open import CA19F.Queries using (change-offer; wider-offer; weighed-offer)
open import CA25A.Queries using (late-offer)
open import CA27C.Use
open import Agda.Builtin.Char using (Char)
open import Agda.Builtin.String using (String; primStringToList; primShowNat)

letter : Status → String
letter exhausted = "e"
letter cut       = "c"

told-text : Told → String
told-text (it-is s) = letter s
told-text not-known = "u"

listed : List (Nat × Nat) → String
listed []             = ""
listed ((x , y) ∷ xs) = " (" & primShowNat x & "," & primShowNat y & ")" & listed xs

settled-text : Outcome (Nat × Nat) → String
settled-text (outcome xs s) = letter s & listed xs & "\n"

bad : String
bad = "not a request\n"

module _ {Δ : Ctx} {e : Exp Δ (nat ⊗ nat)} {f : Supply → Curried Δ Pairᴸ} (o : Offer e f) (γ : Envᴸ Δ) (k l m : Nat) where

  -- The reply is an argument, and so it is computed once.
  shown : Reply (tree o [] γ) m → String
  shown (reply xs t _ _) = told-text t & listed xs & "\n"

  shown-both : Reply (tree o [] γ) m × (Told × Told) → String
  shown-both (r , (t , u)) = told-text t & told-text u & " " & shown r

  asked-by : Char → String
  asked-by 'k' = shown (asked o [] γ k m)
  asked-by 'l' = shown (asked o [] γ l m)
  asked-by 'e' = shown (early o [] γ k l m)
  asked-by 'f' = shown (early o [] γ l k m)
  asked-by 's' = shown (single o [] γ k l m)
  asked-by 'b' = shown-both (both-asked o [] γ k l m)
  asked-by 't' = settled-text (ask l m o [] γ)
  asked-by _   = bad

-- The numbers arrive with the last one first.
respond : Char → Char → Maybe (List Nat) → String
respond q w (just (m ∷ l ∷ k ∷ c ∷ b ∷ u ∷ t ∷ [])) = by q
  where
  by : Char → String
  by 'w' = asked-by wider-offer ((((tt , numᴸ t) , numᴸ u) , numᴸ b) , numᴸ c) k l m w
  by 'c' = asked-by change-offer (((tt , numᴸ t) , numᴸ b) , numᴸ c) k l m w
  by 'd' = asked-by weighed-offer ((tt , numᴸ b) , numᴸ t) k l m w
  by 'l' = asked-by late-offer (((tt , numᴸ t) , numᴸ u) , numᴸ b) k l m w
  by _   = bad
respond _ _ _ = bad

program : String → String
program input = each (lines (primStringToList input))
  where
  each : List (List Char) → String
  each []                  = ""
  each ([] ∷ ls)           = each ls
  each ((q ∷ w ∷ cs) ∷ ls) = respond q w (numbers 7 cs []) & each ls
  each (_ ∷ ls)            = bad & each ls
