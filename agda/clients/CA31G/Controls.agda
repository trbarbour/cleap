{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA31G, closed cases with masses written by hand, and what goes wrong with weights that don't fit.
module CA31G.Controls where

open import Kics.Base
open import CA13H.Language using (Var ; Val ; _is_ ; _≐_ ; _≢_)
open import CA13H.Store using (Store ; start)
open import CA18H.Lists using (total)
open import CA27E.Controls using (one)
open import CA27F.Union using (Block ; block)
open import CA29D.Controls using (three ; chain ; none ; x-true ; h-true)
open import CA29D.Forest using (Family ; Forest ; at ; module Sums)
open import CA29D.OfBlocks using (union-of)
open import CA30D.Controls using (four ; chain₄ ; single)
open import CA30D.Triples using (prefixes ; module Corrected)
open import CA27F.Union using (joint)
open import CA30G.Represent using (Names ; Pairs ; signs-of)
open import CA31G.Combine using (Weighted ; weighted ; gives)
open import CA31G.Exact using (Every)
open import CA31G.OfBlocks

private variable
  j n : Nat

-- The corrected lower limit, the mass of the union, and the upper limit
record Seen : Set where
  constructor seen-as
  field
    low union high : Nat

seen : (Val j → Nat) → Forest n → Family (Block j) n → Seen
seen w F as = seen-as (Corrected.corrected joint (mass w) (prefixes F) as) (total w (fst (union-of as))) (Sums.at-most joint (mass w) F as)

------------------------------------------------------------------------
-- 1. By hand. The tuples 00, 01, 10 and 11 weigh 1, 2, 4 and 8. The newer name is the second bit.

tens : Val 2 → Nat
tens ((_ , false) , false) = 1
tens ((_ , false) , true)  = 2
tens ((_ , true)  , false) = 4
tens ((_ , true)  , true)  = 8

-- x = 1: 4 + 8. h = 1: 2 + 8. Together 14. Four blocks, which take turns: the edges have 11 only.
by-hand : (mass tens x-true ≡ 12) × (mass tens h-true ≡ 10) × (seen tens ((tt , nothing) , just (inl tt)) ((tt , x-true) , h-true) ≡ seen-as 14 14 14)
        × (seen tens chain₄ (four x-true h-true x-true h-true) ≡ seen-as 14 14 20)
by-hand = refl , refl , refl , refl

-- With the weight 1 these are CA30D's numbers (its `improved` and `order-matters`).
all-one : (seen (λ _ → 1) chain₄ (four x-true h-true x-true h-true) ≡ seen-as 3 3 5) × (seen (λ _ → 1) chain₄ (four single none single single) ≡ seen-as 0 1 2)
all-one = refl , refl

------------------------------------------------------------------------
-- 2. EQUALITY needs only the tuples that weigh something. The blocks that show 11 aren't connected here: an
-- empty block is between them. If 11 weighs nothing, both limits are the mass all the same.

at-11 : Nat → Val 2 → Nat
at-11 k ((_ , true) , true) = k
at-11 k _                   = 1

unconnected : (seen (at-11 5) chain₄ (four single none single single) ≡ seen-as 0 5 10) × (seen (at-11 0) chain₄ (four single none single single) ≡ seen-as 0 0 0)
            × (seen (at-11 0) chain (three x-true none single) ≡ seen-as 1 1 1) × (seen (at-11 1) chain (three x-true none single) ≡ seen-as 2 2 3)
unconnected = refl , refl , refl , refl

------------------------------------------------------------------------
-- 3. OWN WEIGHTS, by signed names. `plain` has one name, seen, with the weights 1 and 2.

a-limit : {n : Nat} → Family (WeightedBlock j) n → Maybe Limits
a-limit {n = n} = limits-of (line n)
  where
  link : (n : Nat) → Maybe (Var n)
  link zero    = nothing
  link (suc n) = just (inl tt)
  line : (n : Nat) → Forest n
  line zero    = tt
  line (suc n) = line n , link n

-- A tuple with two weights, if there is one: the two weights
two-weights : {n : Nat} → Family (WeightedBlock j) n → Maybe (Val j × (Nat × Nat))
two-weights xs = by (combine xs)
  where
  by : Every (Fits (weight-of xs)) xs ⊎ Clash xs → Maybe (Val _ × (Nat × Nat))
  by (inl _)                   = nothing
  by (inr (i , k , v , _ , _)) = just (v , (gives (at xs i) v , gives (at xs k) v))

seen-name : Block 1
seen-name = block 1 (tt , inl tt) []

plain : Nat → Nat → WeightedBlock 1
plain p q = by-signs seen-name (start 1) (tt , (false , inl tt)) (tt , (p , q))

-- Two names, the older one a, and the newer one b, which is its opposite and is seen
turned : Block 1
turned = block 2 (tt , inl tt) (inl tt ≢ inr (inl tt) ∷ [])

its-store : Store 2
its-store = (tt , nothing) , just (true , just (inl tt))

-- The same weights for b's bit, given by b, by a, and by the opposite of a
by-b by-a by-not-a wrong-side : WeightedBlock 1
by-b     = by-signs turned its-store (tt , (false , inl tt)) (tt , (1 , 2))
by-a     = by-signs turned its-store (tt , (false , inr (inl tt))) (tt , (2 , 1))
by-not-a = by-signs turned its-store (tt , (true , inr (inl tt))) (tt , (1 , 2))
-- By a, but the pair isn't turned
wrong-side = by-signs turned its-store (tt , (false , inr (inl tt))) (tt , (1 , 2))

-- A CONSISTENT SIGNED RELABELLING: all four together, one weight for each tuple, 1 + 2 in all
relabelling : (a-limit (four (plain 1 2) by-b by-a by-not-a) ≡ just (from-to 3 3)) × (two-weights (four (plain 1 2) by-b by-a by-not-a) ≡ nothing)
relabelling = refl , refl

not-turned : (a-limit ((tt , plain 1 2) , wrong-side) ≡ nothing) × (two-weights ((tt , plain 1 2) , wrong-side) ≡ just (one false , (1 , 2)))
not-turned = refl , refl

------------------------------------------------------------------------
-- 4. HIDDEN COMPLETIONS. The second block has one more name, which isn't seen. Each tuple has two rows there,
-- and weighs what they weigh together. The conditions and the seen name are the same, and all weights are 1.

with-hidden : Nat → Nat → WeightedBlock 1
with-hidden p q = by-signs (block 2 (tt , inr (inl tt)) []) (start 2) ((tt , (false , inr (inl tt))) , (false , inl tt)) ((tt , (1 , 1)) , (p , q))

hidden-completions : (own-mass (plain 1 1) ≡ 2) × (own-mass (with-hidden 1 1) ≡ 4) × (a-limit ((tt , plain 1 1) , with-hidden 1 1) ≡ nothing)
                   × (two-weights ((tt , plain 1 1) , with-hidden 1 1) ≡ just (one false , (1 , 2)))
hidden-completions = refl , refl , refl , refl

-- What the sums would say without the refusal: 4 or 2, by the order of the two blocks.
by-order : (unchecked ((tt , nothing) , just (inl tt)) ((tt , plain 1 1) , with-hidden 1 1) ≡ from-to 4 4)
         × (unchecked ((tt , nothing) , just (inl tt)) ((tt , with-hidden 1 1) , plain 1 1) ≡ from-to 2 2)
by-order = refl , refl

-- The neighbours that pass: the hidden name's two weights are 1 together, or both blocks have such a name.
hidden-neighbours : (a-limit ((tt , plain 1 1) , with-hidden 1 0) ≡ just (from-to 2 2)) × (a-limit ((tt , with-hidden 1 1) , with-hidden 2 0) ≡ just (from-to 4 4))
hidden-neighbours = refl , refl

-- Different weights are no harm where the blocks show nothing in common.
apart : Bool → Nat → WeightedBlock 1
apart b k = weighted (block 1 (tt , inl tt) (inl tt is b ∷ [])) λ _ → k

nothing-shared : (a-limit ((tt , apart true 3) , apart false 5) ≡ just (from-to 8 8)) × (a-limit ((tt , apart true 3) , apart true 5) ≡ nothing) × (a-limit {j = 1} tt ≡ just (from-to 0 0))
nothing-shared = refl , refl , refl
