{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA26B, EXECUTABLE SUPPORT: what the compiled comparison prints for each line of its
-- input. The verified core doesn't import it. A request is a query and its numbers, the last
-- two of them the solver's budget and the fuel:
--
--   n t k m             `nested`
--   s t u n a b k m     `spare`     f  `fork`     g  `fork-first`
--
-- The reply has three fields: what CA19F tells, and what CA20F says with all draws and with
-- the sum's keys as evidence; the settled outcome of the three, or a complaint if they
-- differ; the nodes and the skipped subtrees of CA19F's report and of CA20F's. c is cut, e
-- exhausted, u unknown for too little fuel, n no evidence.
module CA26B.Program where

open import Kics.Base
open import Kics.Runtime using (Outcome; outcome; Status; exhausted; cut; Supply)
open import Kics.Types using (Pairᴸ)
open import Link.Places using (Curried)
open import Link.Read using (Envᴸ)
open import Meaning.Demand using (Ctx; ∅; _▸_; nat; _⊗_; Exp)
open import Search.Programs using (numᴸ)
open import Asking using (_&_)
open import CA12D.Program using (numbers; lines)
open import CA15E.Prune using (Told; not-known) renaming (it-is to told-is)
open import CA19F.Package using (Offer)
import CA19F.Package as Landed
open import CA20F.Judge using (Verdict; it-is; unknown; no-evidence; too-little-fuel)
open import CA20F.Use using (all-draws; the-sum's; ask)
open import CA26B.Controls using (known; walks)
open import CA26B.Queries
open import Agda.Builtin.Char using (Char)
open import Agda.Builtin.String using (String; primStringToList; primShowNat; primStringEquality)

bad : String
bad = "not a request\n"

letter : Status → String
letter exhausted = "e"
letter cut       = "c"

told : Told → String
told (told-is s) = letter s
told not-known   = "u"

verdict : Verdict → String
verdict (it-is s)                 = letter s
verdict (unknown no-evidence)     = "n"
verdict (unknown too-little-fuel) = "u"

listed : List (Nat × Nat) → String
listed []             = ""
listed ((x , y) ∷ xs) = "(" & primShowNat x & "," & primShowNat y & ")" & listed xs

shown : Outcome (Nat × Nat) → String
shown (outcome xs s) = letter s & listed xs

-- One text for both, or the two that differ
agreed : String → String → String
agreed s t = by (primStringEquality s t)
  where
  by : Bool → String
  by true  = s
  by false = s & "/=" & t

module _ (k m : Nat) {Δ : Ctx} {e : Exp Δ (nat ⊗ nat)} {f : Supply → Curried Δ Pairᴸ} (o : Offer e f) (γ : Envᴸ Δ) where

  reply : String
  reply = knowledge (known k m o γ) & " "
    & agreed (agreed (shown (Landed.ask k m o [] γ)) (shown (ask k m all-draws o [] γ))) (shown (ask k m the-sum's o [] γ)) & " "
    & rows (walks k m o γ) & "\n"
    where
    knowledge : Told × Verdict × Verdict → String
    knowledge (t , v , w) = told t & verdict v & verdict w
    row : Nat × Nat → String
    row (n , u) = primShowNat n & "," & primShowNat u
    rows : (Nat × Nat) × (Nat × Nat) × (Nat × Nat) → String
    rows (_ , l , s) = row l & " " & row s

five : (Envᴸ (∅ ▸ nat ▸ nat ▸ nat ▸ nat ▸ nat) → Nat → Nat → String) → Maybe (List Nat) → String
five r (just (m ∷ k ∷ b ∷ a ∷ n ∷ u ∷ t ∷ [])) = r (((((tt , numᴸ t) , numᴸ u) , numᴸ n) , numᴸ a) , numᴸ b) k m
five r _ = bad

one : Maybe (List Nat) → String
one (just (m ∷ k ∷ t ∷ [])) = reply k m nested-offer (tt , numᴸ t)
one _ = bad

respond : Char → List Char → String
respond 'n' cs = one (numbers 3 cs [])
respond 's' cs = five (λ γ k m → reply k m spare-offer γ) (numbers 7 cs [])
respond 'f' cs = five (λ γ k m → reply k m fork-offer γ) (numbers 7 cs [])
respond 'g' cs = five (λ γ k m → reply k m fork-first-offer γ) (numbers 7 cs [])
respond _   cs = bad

program : String → String
program input = each (lines (primStringToList input))
  where
  each : List (List Char) → String
  each []              = ""
  each ([] ∷ ls)       = each ls
  each ((q ∷ cs) ∷ ls) = respond q cs & each ls
