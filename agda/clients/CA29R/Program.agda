{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA29R, EXECUTABLE SUPPORT: what the compiled comparison prints for each line of its
-- input. The verified core doesn't import it. A request is one of CA28B.Program's, such as
-- `lsad 1 2 2 0 1`, with three more letters for what is asked:
--
--   d  the first loss, from the small budgets on    e  the same, up to the longest announcement
--   t  the budgets that are tried for d
module CA29R.Program where

open import Kics.Base
open import Kics.Runtime using (Supply)
open import Kics.Types using (Pairᴸ)
open import Link.Places using (Curried)
open import Link.Read using (Envᴸ)
open import Meaning.Demand using (Ctx; ∅; _▸_; nat; _⊗_; Exp)
open import Search.Programs using (numᴸ)
open import Asking using (_&_)
open import CA12D.Program using (numbers; lines)
open import CA19F.Package using (Offer; Route; route)
open import CA19F.Queries using (wider-offer; weighed-offer; bundle-offer)
open import CA20F.Use using (Evidence)
open import CA20F.Queries using (carried-offer)
open import CA25A.Queries using (late-offer; late-twice-offer; early-offer; spare-offer; shown-offer)
open import CA27O.Queries using (around-offer; nothing-due-offer; forked-offer)
open import CA28B.Program using (bad; showLoss; which-keys; which-evidence) renaming (asked to asked-before)
open import CA29R.Use
open import Agda.Builtin.Char using (Char)
open import Agda.Builtin.String using (String; primStringToList; primShowNat)

listed : List Nat → String
listed []       = "\n"
listed (k ∷ ks) = " " & primShowNat k & listed ks

asked : Keys → Evidence → Nat → Route → Char → String
asked c v m r 'd' = showLoss (doubled heights c v m r)
asked c v m r 'e' = showLoss (doubled announced c v m r)
asked c v m r 't' = "tried" & listed (budgets heights c v m r)
asked c v m r d   = asked-before c v m r d

-- The numbers arrive with the last one first.
respond : Char → Maybe Keys → Maybe Evidence → Char → Maybe (List Nat) → String
respond q (just ks) (just v) d (just (m ∷ c ∷ b ∷ u ∷ t ∷ [])) = by q
  where
  ask : {Δ : Ctx} {e : Exp Δ (nat ⊗ nat)} {f : Supply → Curried Δ Pairᴸ} → Offer e f → Envᴸ Δ → String
  ask o γ = asked ks v m (route o [] γ) d
  two : Nat → Nat → Envᴸ (∅ ▸ nat ▸ nat)
  two x y = (tt , numᴸ x) , numᴸ y
  three : Nat → Nat → Nat → Envᴸ (∅ ▸ nat ▸ nat ▸ nat)
  three x y z = two x y , numᴸ z
  four : Envᴸ (∅ ▸ nat ▸ nat ▸ nat ▸ nat)
  four = three t u b , numᴸ c
  by : Char → String
  by 'w' = ask wider-offer four
  by 'c' = ask carried-offer four
  by 'd' = ask weighed-offer (two b t)
  by 'b' = ask bundle-offer (three b t c)
  by 'a' = ask around-offer (three t b c)
  by 'z' = ask nothing-due-offer (two t u)
  by 'f' = ask forked-offer (three t b c)
  by 'l' = ask late-offer (three t u b)
  by 't' = ask late-twice-offer (three t u b)
  by 'e' = ask early-offer (three t u b)
  by 'u' = ask spare-offer (three t u b)
  by 'h' = ask shown-offer (three t u b)
  by _   = bad
respond _ _ _ _ _ = bad

program : String → String
program input = each (lines (primStringToList input))
  where
  each : List (List Char) → String
  each []                              = ""
  each ([] ∷ ls)                       = each ls
  each ((q ∷ k ∷ v ∷ d ∷ cs) ∷ ls)     = respond q (which-keys k) (which-evidence v) d (numbers 5 cs []) & each ls
  each (_ ∷ ls)                        = bad & each ls
