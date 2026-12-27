{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA28O, EXECUTABLE SUPPORT: what the compiled comparison prints for each line of its
-- input. The verified core doesn't import it. A request is a query, a way to ask, perhaps
-- some decisions, and six numbers: four of the query, the solver's budget and the fuel.
--
--   c t 0 b c   CA11H's `change`       w t u b c   CA19F's `wider`
--   b t 0 b c   CA19F's `bundle`       d t 0 b 0   CA19F's `weighed`     s t n a 0   CA25A's `shown`
--
--   c  this step's client with the certificate of a chain, for `change` and `wider`
--   a  this step's client, trying the path that always goes on
--   s  the same with the path that stops at the first key
--   e  the same search, with CA20F's evidence alone
--   z  the same search, and what the evidence doesn't know is settled by a second one
--   l  CA19F's client, settled
--   o  the ordinary search
--
-- The decisions are a digit for each key of the draws, in their order: 0 is open, 1 for the
-- first side and 2 for the other one. The reply is the status, where u is unknown, and the list.
module CA28O.Program where

open import Kics.Base
open import Kics.Runtime using (Outcome; outcome; Status; exhausted; cut; Supply; ID; Decisions; Tree; search)
open import Kics.Types using (Pairᴸ)
open import Link.Places using (Curried)
open import Link.Read using (Envᴸ)
open import Meaning.Demand using (Ctx; ∅; _▸_; nat; _⊗_; Exp)
open import Search.Programs using (numᴸ)
open import Asking using (_&_)
open import CA12D.Program using (numbers; lines)
import CA19F.Client as Landed
open import CA19F.Package using (Offer; Route; hints-for; plain; route; tree)
open import CA19F.Program using (keys-of)
open import CA19F.Queries using (change-offer; wider-offer; bundle-offer; weighed-offer)
open import CA20F.Judge using (Verdict; it-is; unknown)
open import CA20F.Use using (the-sum's)
import CA24P.Package as Copy
open import CA25A.Queries using (shown-offer)
open import CA28O.Chains
open import CA28O.Preset
open import CA28O.Use
open import CA28O.Way using (all-on; but-at)
open import Agda.Builtin.Char using (Char)
open import Agda.Builtin.String using (String; primStringToList; primShowNat)

letter : Status → String
letter exhausted = "e"
letter cut       = "c"

listed : List (Nat × Nat) → String
listed []             = "\n"
listed ((x , y) ∷ xs) = " (" & primShowNat x & "," & primShowNat y & ")" & listed xs

whole-text : Outcome (Nat × Nat) → String
whole-text (outcome xs s) = letter s & listed xs

quick-text : List (Nat × Nat) × Verdict → String
quick-text (xs , it-is s)   = letter s & listed xs
quick-text (xs , unknown _) = "u" & listed xs

bad : String
bad = "not a request\n"

decide-by : List Char → List ID → Maybe Decisions
decide-by []         _        = just []
decide-by (c ∷ cs)   []       = nothing
decide-by ('0' ∷ cs) (i ∷ is) = decide-by cs is
decide-by ('1' ∷ cs) (i ∷ is) = more (decide-by cs is)
  where
  more : Maybe Decisions → Maybe Decisions
  more nothing  = nothing
  more (just δ) = just ((i , false) ∷ δ)
decide-by ('2' ∷ cs) (i ∷ is) = more (decide-by cs is)
  where
  more : Maybe Decisions → Maybe Decisions
  more nothing  = nothing
  more (just δ) = just ((i , true) ∷ δ)
decide-by (_ ∷ cs)   (i ∷ is) = nothing

keys-in : Route → List ID
keys-in (hints-for _ P) = keys-of P
keys-in plain           = []

module _ (k m : Nat) where

  -- Route and tree are arguments, and so they are made once at most.
  by-way : Char → Route → Tree (Nat × Nat) → String
  by-way 'a' r T = quick-text (tried k m all-on r T)
  by-way 's' r T = quick-text (tried k m (but-at (false ∷ false ∷ [])) r T)
  by-way 'e' r T = quick-text (one-search k m r T)
  by-way 'z' r T = whole-text (Copy.whole k m (Copy.shorter the-sum's) r T)
  by-way 'l' r T = whole-text (Landed.whole k m r T)
  by-way 'o' r T = whole-text (search m [] T)
  by-way _   r T = bad

  module _ {Δ : Ctx} {e : Exp Δ (nat ⊗ nat)} {f : Supply → Curried Δ Pairᴸ} (o : Offer e f) (γ : Envᴸ Δ) where

    -- The ordinary search takes the decisions as they are.
    after : Char → Decisions → String
    after 'o' δ = whole-text (search m δ (tree o [] γ))
    after w   δ = by-way w (route-after δ (route o [] γ)) (tree-after δ (tree o [] γ))

    -- `now` and `chain` are what the certificate of a chain gives, if there is one.
    asked : Char → List Char → Maybe (Outcome (Nat × Nat) × (Decisions → Outcome (Nat × Nat))) → String
    asked 'c' [] (just (now , _)) = whole-text now
    asked 'c' [] nothing          = bad
    asked w   [] _                = by-way w (route o [] γ) (tree o [] γ)
    asked w   ds c                = by w c (decide-by ds (keys-in (route o [] γ)))
      where
      by : Char → Maybe (Outcome (Nat × Nat) × (Decisions → Outcome (Nat × Nat))) → Maybe Decisions → String
      by _   _                  nothing  = bad
      by 'c' (just (_ , chain)) (just δ) = whole-text (chain δ)
      by 'c' nothing            (just δ) = bad
      by w   _                  (just δ) = after w δ

-- The numbers arrive with the last one first.
respond : Char → Char → List Char → Maybe (List Nat) → String
respond q w ds (just (m ∷ k ∷ c ∷ b ∷ u ∷ t ∷ [])) = by q
  where
  by : Char → String
  by 'c' = asked k m change-offer (change-args t b c) w ds
    (just (ask-chain change-offer [] (change-args t b c) (change-drawn t b c) (change-chain t b c) k m , λ δ → ask-change k m δ t b c))
  by 'w' = asked k m wider-offer (wider-args t u b c) w ds
    (just (ask-chain wider-offer [] (wider-args t u b c) (wider-drawn t u b c) (wider-chain t u b c) k m , λ δ → ask-wider k m δ t u b c))
  by 'b' = asked k m bundle-offer (((tt , numᴸ b) , numᴸ t) , numᴸ c) w ds nothing
  by 'd' = asked k m weighed-offer ((tt , numᴸ b) , numᴸ t) w ds nothing
  by 's' = asked k m shown-offer (((tt , numᴸ t) , numᴸ u) , numᴸ b) w ds nothing
  by _   = bad
respond _ _ _ _ = bad

line : List Char → String
line []           = ""
line (q ∷ [])     = bad
line (q ∷ w ∷ cs) = split cs []
  where
  -- The digits come back in their order.
  back : List Char → List Char → List Char
  back []       ds = ds
  back (c ∷ cs) ds = back cs (c ∷ ds)
  split : List Char → List Char → String
  split []         ds = bad
  split (' ' ∷ cs) ds = respond q w (back ds []) (numbers 6 (' ' ∷ cs) [])
  split (c ∷ cs)   ds = split cs (c ∷ ds)

program : String → String
program input = each (lines (primStringToList input))
  where
  each : List (List Char) → String
  each []       = ""
  each (l ∷ ls) = line l & each ls
