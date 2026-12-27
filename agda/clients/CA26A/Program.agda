{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA26A, EXECUTABLE SUPPORT: what the compiled comparison prints for each line of its
-- input. The verified core doesn't import it. A request is a query and its numbers, the last
-- two of them the solver's budget and the fuel:
--
--   b t n a k m      this step's `behind`
--   w t u b c k m    CA19F's `wider`
--
-- The reply has six fields: what CA19F tells; what CA20F says with all draws and with the
-- sum's keys as evidence; the same from CA23Q, with none, one or both of its indexes, all
-- draws and then the sum's keys; the settled outcome of the five clients that settle, or a
-- complaint if they differ; the nodes that CA19F's report visits and its skipped subtrees;
-- and those of CA20F's. c is cut, e exhausted, u unknown for too little fuel, n no evidence.
module CA26A.Program where

open import Kics.Base
open import Kics.Runtime using (Outcome; outcome; Status; exhausted; cut; Supply)
open import Kics.Types using (Pairᴸ)
open import Link.Places using (Curried)
open import Link.Read using (Envᴸ)
open import Meaning.Demand using (Ctx; nat; _⊗_; Exp)
open import Search.Programs using (numᴸ)
open import Asking using (_&_)
open import CA12D.Program using (numbers; lines)
open import CA15E.Prune using (Report; Told; not-known; visits; skipped) renaming (it-is to told-is)
open import CA19F.Package using (Offer; Route; hints-for; plain; route)
import CA19F.Package as Landed
open import CA19F.Queries using (wider-offer)
open import CA20F.Judge using (Verdict; it-is; unknown; no-evidence; too-little-fuel)
open import CA20F.Use using (Evidence; all-draws; the-sum's; report-on; ask-quick; ask)
open import CA22O.Use using (Indexes; indexes)
open import CA23Q.Use using (ask-quick-one; ask-one)
open import CA26A.Queries using (behind-offer)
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

length : {A : Set} → List A → Nat
length []       = 0
length (_ ∷ xs) = suc (length xs)

-- One text for all, or both that differ
agreed : String → List String → String
agreed s []       = s
agreed s (t ∷ ts) = by (primStringEquality s t)
  where
  by : Bool → String
  by true  = agreed s ts
  by false = s & "/=" & t

walks : Nat → Nat → Route → String
walks k m (hints-for t P) = row (Landed.report-at k m t P) & " " & row (report-on k m t P)
  where
  row : {n : Nat} → Report n (Nat × Nat) → String
  row R = primShowNat (visits R) & "," & primShowNat (length (skipped R))
walks k m plain           = "- -"

module _ (k m : Nat) {Δ : Ctx} {e : Exp Δ (nat ⊗ nat)} {f : Supply → Curried Δ Pairᴸ} (o : Offer e f) (γ : Envᴸ Δ) where

  of-one : Evidence → Bool → Bool → String
  of-one v g s = verdict (snd (ask-quick-one k m (indexes g s) v o [] γ))

  four-of : Evidence → String
  four-of v = of-one v false false & of-one v true false & of-one v false true & of-one v true true

  whole : Bool → Bool → String
  whole g s = shown (ask-one k m (indexes g s) the-sum's o [] γ)

  reply : String
  reply = told (snd (Landed.ask-quick k m o [] γ)) & " "
    & verdict (snd (ask-quick k m all-draws o [] γ)) & verdict (snd (ask-quick k m the-sum's o [] γ)) & " "
    & four-of all-draws & four-of the-sum's & " "
    & agreed (shown (Landed.ask k m o [] γ)) (shown (ask k m all-draws o [] γ) ∷ shown (ask k m the-sum's o [] γ) ∷ whole false false ∷ whole true true ∷ []) & " "
    & walks k m (route o [] γ) & "\n"

-- The numbers arrive with the last one first.
respond : Char → List Char → String
respond 'b' cs = by (numbers 5 cs [])
  where
  by : Maybe (List Nat) → String
  by (just (m ∷ k ∷ a ∷ n ∷ t ∷ [])) = reply k m behind-offer (((tt , numᴸ t) , numᴸ n) , numᴸ a)
  by _ = bad
respond 'w' cs = by (numbers 6 cs [])
  where
  by : Maybe (List Nat) → String
  by (just (m ∷ k ∷ c ∷ b ∷ u ∷ t ∷ [])) = reply k m wider-offer ((((tt , numᴸ t) , numᴸ u) , numᴸ b) , numᴸ c)
  by _ = bad
respond _ cs = bad

program : String → String
program input = each (lines (primStringToList input))
  where
  each : List (List Char) → String
  each []              = ""
  each ([] ∷ ls)       = each ls
  each ((q ∷ cs) ∷ ls) = respond q cs & each ls
