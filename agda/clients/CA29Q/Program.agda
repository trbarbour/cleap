{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA29Q, EXECUTABLE SUPPORT: what the compiled comparison prints for each line of its
-- input. The verified core doesn't import it. A request is a query, a way to ask, a manner,
-- perhaps some decisions, and six numbers: four of the query, the solver's budget and the fuel.
--
--   c t 0 b c   CA11H's `change`       w t u b c   CA19F's `wider`       b t 0 b c   CA19F's `bundle`
--   a t 0 b c   CA19F's `area`, which has no package
--   x t 0 b c   `change`, where the target is itself drawn, up to t
--
--   c  CA28O's typed chain, for all but `bundle`
--   P  the proposal, quick             p  the proposal, settled
--   I  CA19F.Improved, quick           i  the same, settled
--   L  CA19F.Client, quick             l  the same, settled
--   o  the ordinary search             w  the way of the proposal: h without hints, g good, r refused
--
-- The decisions are a digit for each key, in their order: 0 is open, 1 for the first side and 2 for
-- the other one. The manner says what is done with them:
--
--   -  all are taken at once, and one reply is given
--   r  a session: after each one of them a reply, and each time all are taken from the start
--   s  the same, but only the last one is taken, from what is there
--
-- The ordinary search never takes them into the query. A reply is the status, where u is unknown, and the list. In a
-- session it is the status, the number of answers and their sum.
module CA29Q.Program where

open import Kics.Base
open import Kics.Examples using (upToᴸ)
open import Kics.Runtime using (Outcome; outcome; Status; exhausted; cut; Supply; ID; Decisions; Tree; search)
open import Kics.Types using (Pairᴸ)
open import Link.Places using (Curried)
open import Link.Read using (Envᴸ)
open import Meaning.Demand using (Ctx; ∅; _▸_; nat; _⊗_; Exp)
open import Search.Programs using (numᴸ)
open import Asking using (_&_)
open import CA12D.Program using (numbers; lines)
open import CA13I.Keys using (keys)
open import CA15E.Prune using (Told; it-is; not-known)
import CA19F.Client as Client
import CA19F.Improved as Improved
open import CA19F.Program using (keys-of; distinct)
open import CA19F.Queries using (change-offer; wider-offer; bundle-offer; area-offer)
open import CA27B.Chains using (an-upTo; a-numeral)
open import CA28O.Chains
open import CA29Q.Proposal
open import Agda.Builtin.Char using (Char)
open import Agda.Builtin.String using (String; primStringToList; primShowNat)

letter : Status → String
letter exhausted = "e"
letter cut       = "c"

listed : List (Nat × Nat) → String
listed []             = "\n"
listed ((x , y) ∷ xs) = " (" & primShowNat x & "," & primShowNat y & ")" & listed xs

counted : List (Nat × Nat) → String
counted xs = go xs 0 0
  where
  go : List (Nat × Nat) → Nat → Nat → String
  go []             n z = primShowNat n & ":" & primShowNat z & " "
  go ((x , y) ∷ xs) n z = go xs (suc n) (x + (y + z))

-- How a list is shown
Shown : Set
Shown = List (Nat × Nat) → String

whole-text : Shown → Outcome (Nat × Nat) → String
whole-text f (outcome xs s) = letter s & f xs

quick-text : Shown → List (Nat × Nat) × Told → String
quick-text f (xs , it-is s)   = letter s & f xs
quick-text f (xs , not-known) = "u" & f xs

way-text : Way → String
way-text without-hints = "h\n"
way-text path-good     = "g\n"
way-text path-refused  = "r\n"

bad : String
bad = "not a request\n"

-- One digit for each key at most
decide-by : List Char → List ID → Maybe Decisions
decide-by []         _        = just []
decide-by (c ∷ cs)   []       = nothing
decide-by (c ∷ cs)   (i ∷ is) = by c (decide-by cs is)
  where
  by : Char → Maybe Decisions → Maybe Decisions
  by '0' δ        = δ
  by '1' (just δ) = just ((i , false) ∷ δ)
  by '2' (just δ) = just ((i , true) ∷ δ)
  by _   _        = nothing

keys-in : Route → Tree (Nat × Nat) → List ID
keys-in (hints-for _ P) T = keys-of P
keys-in plain           T = distinct (keys T)

module _ (k m : Nat) where

  -- Route and tree are arguments, and so they are made once at most.
  by-way : Shown → Char → Route → Tree (Nat × Nat) → String
  by-way f 'P' r T = quick-text f (quick k m r T)
  by-way f 'p' r T = whole-text f (whole k m r T)
  by-way f 'I' r T = quick-text f (Improved.quick k m r T)
  by-way f 'i' r T = whole-text f (Improved.whole k m r T)
  by-way f 'L' r T = quick-text f (Client.quick k m r T)
  by-way f 'l' r T = whole-text f (Client.whole k m r T)
  by-way f 'w' r T = way-text (way-of r)
  by-way f _   r T = bad

  Chain-reply : Set
  Chain-reply = Maybe (Decisions → Outcome (Nat × Nat))

  module _ (r : Route) (T : Tree (Nat × Nat)) (chain : Chain-reply) where

    reply : Shown → Char → Decisions → String
    reply f 'o' δ = whole-text f (search m δ T)
    reply f 'c' δ = by chain
      where
      by : Chain-reply → String
      by (just g) = whole-text f (g δ)
      by nothing  = bad
    reply f w   δ = by-way f w (taken δ r) (taken-tree δ T)

    -- `left` has the decisions in the order in which they are made.
    restarting : Char → (left δ : Decisions) → String
    restarting w []         δ = "\n"
    restarting w (d ∷ left) δ = reply counted w (d ∷ δ) & restarting w left (d ∷ δ)

  one-by-one : Char → Decisions → Route → Tree (Nat × Nat) → String
  one-by-one w []         r T = "\n"
  one-by-one w (d ∷ left) r T = go (taken (d ∷ []) r) (taken-tree (d ∷ []) T)
    where
    go : Route → Tree (Nat × Nat) → String
    go r T = by-way counted w r T & one-by-one w left r T

  module _ {Δ : Ctx} {e : Exp Δ (nat ⊗ nat)} {f : Supply → Curried Δ Pairᴸ} (o : Offer e f) (γ : Envᴸ Δ) (chain : Chain-reply) where

    asked : Char → Char → List Char → String
    asked w how ds = go (route o [] γ) (tree o [] γ)
      where
      go : Route → Tree (Nat × Nat) → String
      go r T = by how (decide-by ds (keys-in r T))
        where
        by : Char → Maybe Decisions → String
        by _   nothing  = bad
        by '-' (just δ) = reply r T chain listed w δ
        by 'r' (just δ) = restarting r T chain w δ []
        by 's' (just δ) = one-by-one w δ r T
        by _   _        = bad

-- A target that is drawn, with a key that the query's own draws don't have
drawn : Nat → Nat → Nat → Envᴸ (∅ ▸ nat ▸ nat ▸ nat)
drawn t b c = ((tt , upToᴸ apart (numᴸ t)) , numᴸ b) , numᴸ c
  where
  apart : Supply
  apart = true ∷ true ∷ true ∷ []

-- The numbers arrive with the last one first.
respond : Char → Char → Char → List Char → Maybe (List Nat) → String
respond q w how ds (just (m ∷ k ∷ c ∷ b ∷ u ∷ t ∷ [])) = by q
  where
  by : Char → String
  by 'c' = asked k m change-offer (change-args t b c) (just λ δ → ask-change k m δ t b c) w how ds
  by 'w' = asked k m wider-offer (wider-args t u b c) (just λ δ → ask-wider k m δ t u b c) w how ds
  by 'b' = asked k m bundle-offer (((tt , numᴸ b) , numᴸ t) , numᴸ c) nothing w how ds
  by 'a' = asked k m area-offer (change-args t b c) (just λ δ → ask-chain-after area-offer [] (change-args t b c) (change-drawn t b c) tt k m δ) w how ds
  by 'x' = asked k m change-offer (drawn t b c)
    (just λ δ → ask-chain-after change-offer [] (drawn t b c) (((tt , an-upTo _ t refl) , a-numeral b refl) , a-numeral c refl) (change-chain t b c) k m δ) w how ds
  by _   = bad
respond _ _ _ _ _ = bad

line : List Char → String
line (q ∷ w ∷ how ∷ cs) = split cs []
  where
  -- The digits come back in their order.
  back : List Char → List Char → List Char
  back []       ds = ds
  back (c ∷ cs) ds = back cs (c ∷ ds)
  split : List Char → List Char → String
  split []         ds = bad
  split (' ' ∷ cs) ds = respond q w how (back ds []) (numbers 6 (' ' ∷ cs) [])
  split (c ∷ cs)   ds = split cs (c ∷ ds)
line [] = ""
line _  = bad

program : String → String
program input = each (lines (primStringToList input))
  where
  each : List (List Char) → String
  each []       = ""
  each (l ∷ ls) = line l & each ls
