{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA25C, EXECUTABLE SUPPORT: what the compiled comparison prints for each line of its
-- input. The verified core doesn't import it. A line is a query, a way, the evidence, the
-- requests in their order, and the numbers t, u, b, c, the solver's budget and the fuel,
-- such as `whsqo 4 3 4 2 99 6`.
--
--   w  CA19F's `wider`   c  `carried`   d  `weighed-in` (without u and c)   f  `area`, without a package (without u)
--
--   h  one handle for all requests     i  CA23Q asked again for each request
--   p  the control: one handle with two values, for the verdict and for the settled status
--
--   n  no evidence     a  all draws     s  the sum's keys
--
--   a  the answers     j  the verdict     q  both     o  the settled outcome
module CA25C.Program where

open import Kics.Base
open import Kics.Runtime using (Outcome; outcome; Status; exhausted; cut)
open import Kics.Types using (Pairᴸ)
open import Kics.Runtime using (Supply)
open import Link.Places using (Curried)
open import Link.Read using (Envᴸ)
open import Meaning.Demand using (Ctx; nat; _⊗_; Exp)
open import Search.Programs using (numᴸ)
open import Asking using (_&_)
open import CA12D.Program using (numbers; lines)
open import CA19F.Package using (Offer; route; tree)
open import CA19F.Queries using (wider-offer; weighed-offer; area-offer)
open import CA20F.Judge using (Verdict; it-is; unknown; no-evidence; too-little-fuel)
open import CA20F.Use using (Evidence; none; all-draws; the-sum's)
open import CA20F.Queries using (carried-offer)
open import CA25C.Controls using (both-indexes; keep-apart; serve-apart)
open import CA25C.Session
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

show-verdict : Verdict → String
show-verdict (it-is s)                 = show-status s
show-verdict (unknown no-evidence)     = "unknown: no evidence"
show-verdict (unknown too-little-fuel) = "unknown: too little fuel"

show-reply : Reply → String
show-reply (the-answers xs)          = listed xs
show-reply (the-verdict v)           = " " & show-verdict v
show-reply (both-told (xs , v))      = " " & show-verdict v & listed xs
show-reply (settled-as (outcome xs s)) = " " & show-status s & listed xs

-- Each reply ends with a bar, and the line with the last one.
show-replies : List Reply → String
show-replies []       = "\n"
show-replies (r ∷ rs) = show-reply r & " |" & show-replies rs

module _ {Δ : Ctx} {e : Exp Δ (nat ⊗ nat)} {f : Supply → Curried Δ Pairᴸ} where

  by-way : Char → (k m : Nat) → Evidence → Offer e f → Envᴸ Δ → List Demand → String
  by-way 'h' k m v o γ ds = show-replies (serve (open-session k m both-indexes v o [] γ) ds)
  by-way 'i' k m v o γ ds = show-replies (each-alone k m both-indexes v o [] γ ds)
  by-way 'p' k m v o γ ds = show-replies (serve-apart (keep-apart k m both-indexes v (route o [] γ) (tree o [] γ)) ds)
  by-way _   k m v o γ ds = bad

demand : Char → Maybe Demand
demand 'a' = just answers-only
demand 'j' = just verdict-only
demand 'q' = just quickly
demand 'o' = just finally
demand _   = nothing

-- The requests, up to the first space, and the rest of the line
requests : List Char → Maybe (List Demand × List Char)
requests []         = nothing
requests (' ' ∷ cs) = just ([] , cs)
requests (c ∷ cs)   = join (demand c) (requests cs)
  where
  join : Maybe Demand → Maybe (List Demand × List Char) → Maybe (List Demand × List Char)
  join (just d) (just (ds , rest)) = just (d ∷ ds , rest)
  join _        _                  = nothing

-- The numbers arrive with the last one first.
respond : (query way evidence : Char) → List Demand → Maybe (List Nat) → String
respond q w v ds (just (m ∷ k ∷ c ∷ b ∷ u ∷ t ∷ [])) = by-evidence v
  where
  by : Char → Evidence → String
  by 'w' v = by-way w k m v wider-offer ((((tt , numᴸ t) , numᴸ u) , numᴸ b) , numᴸ c) ds
  by 'c' v = by-way w k m v carried-offer ((((tt , numᴸ t) , numᴸ u) , numᴸ b) , numᴸ c) ds
  by 'd' v = by-way w k m v weighed-offer ((tt , numᴸ b) , numᴸ t) ds
  by 'f' v = by-way w k m v area-offer (((tt , numᴸ t) , numᴸ b) , numᴸ c) ds
  by _   v = bad
  by-evidence : Char → String
  by-evidence 'n' = by q none
  by-evidence 'a' = by q all-draws
  by-evidence 's' = by q the-sum's
  by-evidence _   = bad
respond _ _ _ _ _ = bad

program : String → String
program input = each (lines (primStringToList input))
  where
  answered : (query way evidence : Char) → Maybe (List Demand × List Char) → String
  answered q w v (just (ds , cs)) = respond q w v ds (numbers 6 (' ' ∷ cs) [])
  answered q w v nothing          = bad
  each : List (List Char) → String
  each []                      = ""
  each ([] ∷ ls)               = each ls
  each ((q ∷ w ∷ v ∷ cs) ∷ ls) = answered q w v (requests cs) & each ls
  each (_ ∷ ls)                = bad & each ls
