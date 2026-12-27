{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA28C, EXECUTABLE SUPPORT: what the compiled comparison prints for each line of its
-- input. The verified core doesn't import it. A request is what is asked, the order of the
-- decisions, a character for each place of the draw, and numbers, such as `rf.0. 2`. The
-- draw is `upTo n` for n characters.
--
--   order   f  the decision for the first place was made first    b  last
--   place   .  open       0  its value was selected       1  the draw goes on
--
--   r  what is left to pay     s  the first selected place     k  the places skipped before it
--   p  CA22L's price of the draw's keys, so of every open key       h  how many are hidden
--   c  for each place, from the proof of `each-open-key`: - decided, h hidden, a asked for
--   o  the ordinary search with the fuel m: its status and its answers
--   l  the least fuel with which the ordinary search ends, from 0 on
--   q  the same for the whole query `change t b c` with the numbers t and c, where these are
--      the places of its first draw, and before it CA20F's price
module CA28C.Program where

open import Kics.Base
open import Kics.Runtime hiding (run)
open import Kics.Types
open import Kics.Examples using (upToᴸ)
open import Search.Programs using (numᴸ)
open import Asking using (_&_)
open import CA12D.Program using (numbers; lines)
open import CA13H.Language using () renaming (Var to Unknown)
open import CA18B.Hints using (size; key; keysᴺ)
open import CA19F.Package using (route; tree)
open import CA19F.Queries using (change-offer)
open import CA22L.Cost using (price)
open import CA27B.Controls using (three; prices)
open import CA28C.Draw using (draw-keys; each-open-key)
open import CA28C.Price
open import Kics.Bag using (sym; subst)
open import Agda.Builtin.Char using (Char)
open import Agda.Builtin.String using (String; primStringToList; primShowNat)

bad : String
bad = "not a request\n"

line : Nat → String
line a = primShowNat a & "\n"

-- The decisions for a row of places
place : Char → Maybe (Maybe Bool)
place '.' = just nothing
place '0' = just (just false)
place '1' = just (just true)
place _   = nothing

-- The places up to the space, and what follows from there
word : List Char → List (Maybe Bool) → Maybe (List (Maybe Bool) × List Char)
word []         ps = nothing
word (' ' ∷ cs) ps = just (ps , ' ' ∷ cs)
word (c ∷ cs)   ps = by (place c)
  where
  by : Maybe (Maybe Bool) → Maybe (List (Maybe Bool) × List Char)
  by nothing  = nothing
  by (just p) = word cs (p ∷ ps)

-- The places arrive with the last one first.
turned : List (Maybe Bool) → List (Maybe Bool) → List (Maybe Bool)
turned []       qs = qs
turned (p ∷ ps) qs = turned ps (p ∷ qs)

count : List (Maybe Bool) → Nat
count []       = 0
count (_ ∷ ps) = suc (count ps)

add : ID → Maybe Bool → Decisions → Decisions
add i nothing  δ = δ
add i (just b) δ = (i , b) ∷ δ

-- The newest decision is in front.
first-made last-made : List ID → List (Maybe Bool) → Decisions → Decisions
first-made (i ∷ is) (p ∷ ps) δ = first-made is ps (add i p δ)
first-made _        _        δ = δ
last-made  (i ∷ is) (p ∷ ps) δ = add i p (last-made is ps δ)
last-made  _        _        δ = δ

decisions : Char → List ID → List (Maybe Bool) → Maybe Decisions
decisions 'f' is ps = just (first-made is ps [])
decisions 'b' is ps = just (last-made is ps [])
decisions _   is ps = nothing

-- The least fuel up to `limit` with which the search ends
least : {A : Set} → Decisions → Tree A → (limit m : Nat) → Nat
least δ T zero        m = m
least δ T (suc limit) m = by (status (search m δ T))
  where
  by : Status → Nat
  by exhausted = m
  by cut       = least δ T limit (suc m)

shown : Outcome Nat → String
shown (outcome xs s) = by s & values xs
  where
  by : Status → String
  by exhausted = "exhausted"
  by cut       = "cut"
  values : List Nat → String
  values []       = "\n"
  values (v ∷ vs) = " " & primShowNat v & values vs

module _ (n : Nat) (s : Supply) (δ : Decisions) where

  -- One letter for each key, by the proof
  each : (is : List ID) → ((x : Unknown (size is)) → Σ (Unknown (size (keysᴺ (upToᴸ s (numᴸ n))))) λ y → key (keysᴺ (upToᴸ s (numᴸ n))) y ≡ key is x) → String
  each []       f = "\n"
  each (i ∷ is) f = by (decided i δ) refl & each is (λ x → f (inr x))
    where
    letter : {A B : Set} → A ⊎ B → String
    letter (inl _) = "h"
    letter (inr _) = "a"
    by : (d : Maybe Bool) → decided i δ ≡ d → String
    by (just _) o = "-"
    by nothing  o = letter (each-open-key n s δ i (f (inl tt)) o)

  certificates : String
  certificates = each (ladder n s) (subst (λ js → (x : Unknown (size (ladder n s))) → Σ (Unknown (size js)) λ y → key js y ≡ key (ladder n s) x) (sym (draw-keys n s)) λ x → x , refl)

respond : Char → Char → List (Maybe Bool) → List Char → String
respond d w ps cs = of-draw d (decisions w (ladder n []) ps) (numbers 1 cs [])
  where
  n = count ps
  a = upToᴸ [] (numᴸ n)
  of-query : Maybe Decisions → Maybe (List Nat) → String
  of-query (just δ) (just (c ∷ t ∷ [])) = let γ = three t n c in
    primShowNat (snd (prices δ (route change-offer [] γ))) & " " & line (least δ (tree change-offer [] γ) (n + c) 0)
  of-query _        _                   = bad
  of-draw : Char → Maybe Decisions → Maybe (List Nat) → String
  of-draw 'r' (just δ) (just _)        = line (remaining δ (ladder n []))
  of-draw 's' (just δ) (just _)        = line (stop δ (ladder n []))
  of-draw 'k' (just δ) (just _)        = line (skipped-before δ (ladder n []))
  of-draw 'h' (just δ) (just _)        = line (hidden δ (ladder n []))
  of-draw 'p' (just δ) (just _)        = line (price (keysᴺ a) δ)
  of-draw 'c' (just δ) (just _)        = certificates n [] δ
  of-draw 'l' (just δ) (just _)        = line (least δ (observeNat a) n 0)
  of-draw 'o' (just δ) (just (m ∷ [])) = shown (search m δ (observeNat a))
  of-draw 'q' _        _               = of-query (decisions w (ladder n (false ∷ false ∷ [])) ps) (numbers 2 cs [])
  of-draw _   _        _               = bad

program : String → String
program input = go (lines (primStringToList input))
  where
  by : Char → Char → Maybe (List (Maybe Bool) × List Char) → String
  by d w nothing          = bad
  by d w (just (ps , cs)) = respond d w (turned ps []) cs
  go : List (List Char) → String
  go []                  = ""
  go ([] ∷ ls)           = go ls
  go ((d ∷ w ∷ cs) ∷ ls) = by d w (word cs []) & go ls
  go (_ ∷ ls)            = bad & go ls
