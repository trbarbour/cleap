{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA29B, EXECUTABLE SUPPORT: what the compiled comparison prints for each line of its
-- input. The verified core doesn't import it. A line is a query, a way, the demands in their
-- order, and the numbers t, u, b, c, the solver's budget and the fuel, such as
-- `whqo 4 3 4 2 99 6`. The queries are those of CA27O.Program, with its letters, and n for
-- CA19F's `area`, which has no package.
--
--   h  one handle of the improved client      i  the improved client, asked again for each demand
--   d  a new handle for each demand, which is then given up
--   s  one handle of the default client       p  the control: the improved keys, and two values
--
--   q  the answers and what is told     o  the settled outcome
module CA29B.Program where

open import Kics.Base
open import Kics.Runtime using (Supply)
open import Kics.Types using (Pairᴸ)
open import Link.Places using (Curried)
open import Link.Read using (Envᴸ)
open import Meaning.Demand using (Ctx; ∅; _▸_; nat; _⊗_; Exp)
open import Search.Programs using (numᴸ)
open import Asking using (_&_)
open import CA12D.Program using (numbers; lines)
open import CA19F.Package using (Offer; route; tree)
open import CA19F.Queries using (wider-offer; weighed-offer; bundle-offer; area-offer)
open import CA20F.Queries using (carried-offer)
open import CA25A.Queries using (late-offer; late-twice-offer; early-offer; spare-offer; shown-offer)
open import CA26P.Program using (bad; show-reply; serve-apart; demands)
open import CA27O.Queries using (around-offer; nothing-due-offer; forked-offer)
open import CA29B.Controls using (keep-apart)
open import CA29B.Session
open import Agda.Builtin.Char using (Char)
open import Agda.Builtin.String using (String; primStringToList)

-- Each reply ends with a bar, and the line with a full stop.
show-replies : List Reply → String
show-replies []       = ".\n"
show-replies (r ∷ rs) = show-reply r & " |" & show-replies rs

module _ {Δ : Ctx} {e : Exp Δ (nat ⊗ nat)} {f : Supply → Curried Δ Pairᴸ} where

  each-new : (k m : Nat) → (o : Offer e f) (γ : Envᴸ Δ) → List Demand → String
  each-new k m o γ []       = ".\n"
  each-new k m o γ (d ∷ ds) = by (serve (open-session improved k m o [] γ) (d ∷ []))
    where
    by : List Reply → String
    by (r ∷ _) = show-reply r & " |" & each-new k m o γ ds
    by []      = bad

  by-way : Char → (k m : Nat) → Offer e f → Envᴸ Δ → List Demand → String
  by-way 'h' k m o γ ds = show-replies (serve (open-session improved k m o [] γ) ds)
  by-way 's' k m o γ ds = show-replies (serve (open-session standard k m o [] γ) ds)
  by-way 'i' k m o γ ds = show-replies (each-alone k m o [] γ improved ds)
  by-way 'd' k m o γ ds = each-new k m o γ ds
  by-way 'p' k m o γ ds = show-replies (serve-apart (keep-apart k m (route o [] γ) (tree o [] γ)) ds)
  by-way _   k m o γ ds = bad

-- The numbers arrive with the last one first.
respond : (query way : Char) → List Demand → Maybe (List Nat) → String
respond q w ds (just (m ∷ k ∷ c ∷ b ∷ u ∷ t ∷ [])) = by q
  where
  ask : {Δ : Ctx} {e : Exp Δ (nat ⊗ nat)} {f : Supply → Curried Δ Pairᴸ} → Offer e f → Envᴸ Δ → String
  ask o γ = by-way w k m o γ ds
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
  by 'n' = ask area-offer (three t b c)
  by _   = bad
respond _ _ _ _ = bad

program : String → String
program input = each (lines (primStringToList input))
  where
  answered : (query way : Char) → Maybe (List Demand × List Char) → String
  answered q w (just (ds , cs)) = respond q w ds (numbers 6 (' ' ∷ cs) [])
  answered q w nothing          = bad
  each : List (List Char) → String
  each []                  = ""
  each ([] ∷ ls)           = each ls
  each ((q ∷ w ∷ cs) ∷ ls) = answered q w (demands cs) & each ls
  each (_ ∷ ls)            = bad & each ls
