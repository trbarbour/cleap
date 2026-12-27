{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA26P, EXECUTABLE SUPPORT: what the compiled comparison prints for each line of its
-- input. The verified core doesn't import it. A line is a query, a way, the demands in their
-- order, and the numbers t, u, b, c, the solver's budget and the fuel, such as
-- `whqo 4 3 4 2 99 6`.
--
--   w  CA19F's `wider`   c  `carried`   d  `weighed-in` (without u and c)   f  `area`, without a package (without u)
--
--   h  one handle for all demands     i  the installed client, asked again for each demand
--   p  the control: one handle with two values
--
--   q  the answers and what is told     o  the settled outcome
module CA26P.Program where

open import Kics.Base
open import Kics.Runtime using (Outcome; outcome; Status; Supply; exhausted; cut)
open import Kics.Types using (Pairᴸ)
open import Link.Places using (Curried)
open import Link.Read using (Envᴸ)
open import Meaning.Demand using (Ctx; nat; _⊗_; Exp)
open import Search.Programs using (numᴸ)
open import Asking using (_&_)
open import CA12D.Program using (numbers; lines)
open import CA15E.Prune using (Told; it-is; not-known)
open import CA19F.Client using (Offer; route; tree)
open import CA19F.Queries using (wider-offer; weighed-offer; area-offer)
open import CA20F.Queries using (carried-offer)
open import CA24P.Package using (without-reason)
open import CA25C.Controls using (Apart; quick-apart; final-apart)
open import CA26P.Controls using (keep-apart)
open import CA26P.Session
open import Agda.Builtin.Char using (Char)
open import Agda.Builtin.String using (String; primStringToList; primShowNat)

bad : String
bad = "not a request\n"

listed : List (Nat × Nat) → String
listed []             = ""
listed ((x , y) ∷ xs) = " (" & primShowNat x & "," & primShowNat y & ")" & listed xs

show-status : Status → String
show-status exhausted = "exhausted"
show-status cut       = "cut"

show-told : Told → String
show-told (it-is s) = show-status s
show-told not-known = "unknown"

show-reply : Reply → String
show-reply (told (xs , t))             = " " & show-told t & listed xs
show-reply (settled-as (outcome xs s)) = " " & show-status s & listed xs

-- Each reply ends with a bar, and the line with the last one.
show-replies : List Reply → String
show-replies []       = "\n"
show-replies (r ∷ rs) = show-reply r & " |" & show-replies rs

answer-apart : Apart → Demand → Reply
answer-apart K quickly = told (without-reason (quick-apart K))
answer-apart K finally = settled-as (final-apart K)

serve-apart : Apart → List Demand → List Reply
serve-apart K []       = []
serve-apart K (d ∷ ds) = answer-apart K d ∷ serve-apart K ds

module _ {Δ : Ctx} {e : Exp Δ (nat ⊗ nat)} {f : Supply → Curried Δ Pairᴸ} where

  by-way : Char → (k m : Nat) → Offer e f → Envᴸ Δ → List Demand → String
  by-way 'h' k m o γ ds = show-replies (serve (open-session k m o [] γ) ds)
  by-way 'i' k m o γ ds = show-replies (each-alone k m o [] γ ds)
  by-way 'p' k m o γ ds = show-replies (serve-apart (keep-apart k m (route o [] γ) (tree o [] γ)) ds)
  by-way _   k m o γ ds = bad

demand : Char → Maybe Demand
demand 'q' = just quickly
demand 'o' = just finally
demand _   = nothing

-- The demands, up to the first space, and the rest of the line
demands : List Char → Maybe (List Demand × List Char)
demands []         = nothing
demands (' ' ∷ cs) = just ([] , cs)
demands (c ∷ cs)   = join (demand c) (demands cs)
  where
  join : Maybe Demand → Maybe (List Demand × List Char) → Maybe (List Demand × List Char)
  join (just d) (just (ds , rest)) = just (d ∷ ds , rest)
  join _        _                  = nothing

-- The numbers arrive with the last one first.
respond : (query way : Char) → List Demand → Maybe (List Nat) → String
respond q w ds (just (m ∷ k ∷ c ∷ b ∷ u ∷ t ∷ [])) = by q
  where
  by : Char → String
  by 'w' = by-way w k m wider-offer ((((tt , numᴸ t) , numᴸ u) , numᴸ b) , numᴸ c) ds
  by 'c' = by-way w k m carried-offer ((((tt , numᴸ t) , numᴸ u) , numᴸ b) , numᴸ c) ds
  by 'd' = by-way w k m weighed-offer ((tt , numᴸ b) , numᴸ t) ds
  by 'f' = by-way w k m area-offer (((tt , numᴸ t) , numᴸ b) , numᴸ c) ds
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
