{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA27B, EXECUTABLE SUPPORT: what the compiled comparison prints for each line of its
-- input. The verified core doesn't import it. A request is a query and its numbers, the last
-- two of them the solver's budget and the fuel:
--
--   c t b c k m      CA11H's `change`: two draws, and the sum has both
--   w t u b c k m    CA19F's `wider`: a third draw that nothing uses
--   b b t c k m      CA19F's `bundle`: the second draw depends on the first
--   s t n a k m      CA25A's `shown`: a draw that only the pair behind the test uses
--
-- The reply has four fields: what CA19F tells; what CA20F says with the evidence of all
-- draws, with the sum's, and with none; the numbers of keys that these two kinds of evidence
-- count; and the settled outcome. c is cut, e exhausted, u unknown for too little fuel, n for
-- no evidence.
module CA27B.Program where

open import Kics.Base
open import Kics.Runtime using (Outcome; outcome; Status; exhausted; cut; Supply)
open import Kics.Types using (Pairᴸ)
open import Link.Places using (Curried)
open import Link.Read using (Envᴸ)
open import Meaning.Demand using (Ctx; nat; _⊗_; Exp)
open import Search.Programs using (numᴸ)
open import Asking using (_&_)
open import CA12D.Program using (numbers; lines)
open import CA15E.Prune using (Told; not-known) renaming (it-is to told-is)
open import CA18B.Hints using (size)
open import CA19F.Package using (Offer; Route; hints-for; plain; route)
import CA19F.Package as Draws
open import CA19F.Program using (keys-of)
open import CA19F.Queries using (change-offer; wider-offer; bundle-offer)
open import CA20F.Judge using (Verdict; it-is; unknown; no-evidence; too-little-fuel)
open import CA20F.Support using (support)
open import CA20F.Use using (Evidence; none; all-draws; the-sum's)
import CA20F.Use as Short
open import CA25A.Queries using (shown-offer)
open import Agda.Builtin.Char using (Char)
open import Agda.Builtin.String using (String; primStringToList; primShowNat)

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

settled-text : Outcome (Nat × Nat) → String
settled-text (outcome xs s) = letter s & listed xs
  where
  listed : List (Nat × Nat) → String
  listed []             = ""
  listed ((x , y) ∷ xs) = "(" & primShowNat x & "," & primShowNat y & ")" & listed xs

prices : Route → String
prices (hints-for _ P) = primShowNat (size (keys-of P)) & "," & primShowNat (size (support P))
prices plain           = "-"

module _ (k m : Nat) {Δ : Ctx} {e : Exp Δ (nat ⊗ nat)} {f : Supply → Curried Δ Pairᴸ} (o : Offer e f) (γ : Envᴸ Δ) where

  short : Evidence → String
  short v = verdict (snd (Short.ask-quick k m v o [] γ))

  reply : String
  reply = told (snd (Draws.ask-quick k m o [] γ)) & " " & short all-draws & short the-sum's & short none & " "
    & prices (route o [] γ) & " " & settled-text (Short.ask k m the-sum's o [] γ) & "\n"

bad : String
bad = "not a request\n"

-- The numbers arrive with the last one first.
three : List Char → (Nat → Nat → Nat → Nat → Nat → String) → String
three cs f = by (numbers 5 cs [])
  where
  by : Maybe (List Nat) → String
  by (just (m ∷ k ∷ c ∷ b ∷ a ∷ [])) = f a b c k m
  by _ = bad

four : List Char → (Nat → Nat → Nat → Nat → Nat → Nat → String) → String
four cs f = by (numbers 6 cs [])
  where
  by : Maybe (List Nat) → String
  by (just (m ∷ k ∷ d ∷ c ∷ b ∷ a ∷ [])) = f a b c d k m
  by _ = bad

respond : Char → List Char → String
respond 'c' cs = three cs λ t b c k m → reply k m change-offer (((tt , numᴸ t) , numᴸ b) , numᴸ c)
respond 'b' cs = three cs λ b t c k m → reply k m bundle-offer (((tt , numᴸ b) , numᴸ t) , numᴸ c)
respond 's' cs = three cs λ t n a k m → reply k m shown-offer (((tt , numᴸ t) , numᴸ n) , numᴸ a)
respond 'w' cs = four cs λ t u b c k m → reply k m wider-offer ((((tt , numᴸ t) , numᴸ u) , numᴸ b) , numᴸ c)
respond _   cs = bad

program : String → String
program input = each (lines (primStringToList input))
  where
  each : List (List Char) → String
  each []              = ""
  each ([] ∷ ls)       = each ls
  each ((q ∷ cs) ∷ ls) = respond q cs & each ls
