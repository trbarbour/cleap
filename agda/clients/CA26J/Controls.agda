{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA26J, small pairs by computing, each over all four pairs of stores: the exchange at
-- the first, the second and the last place, with something after it and with nothing.
module CA26J.Controls where

open import Kics.Base
open import Kics.Runtime
open import CA11F.Machine using (item)
open import CA11J.Rounds
open import CA11J.RoundsStores
open import CA20I.Counting using (more-counted)
open import CA21A.Counting using (more-countedᶜ; from-list)
open import CA23C.Trace using (ended; going; silent; yields; Shown)
open import CA24C.Observed using (notes)
open import CA26J.Pairs using (shown; cost)
open import CA26J.Reached
open import CA26J.Words

-- The same for all pairs of stores.
AllPairs : (Keeping → Keeping → Set) → Set
AllPairs P = (P list list × P list compressed) × (P compressed list × P compressed compressed)

s : Maybe Nat
s = nothing
y : Nat → Maybe Nat
y = just

-- One answer after another, each after a silent transition; and three exchanges in it.
regular at-first at-second at-last : Word Nat
regular   = s ∷ y 7 ∷ s ∷ y 7 ∷ s ∷ y 7 ∷ []
at-first  = y 7 ∷ s ∷ s ∷ y 7 ∷ s ∷ y 7 ∷ []
at-second = s ∷ y 7 ∷ y 7 ∷ s ∷ s ∷ y 7 ∷ []
at-last   = s ∷ y 7 ∷ s ∷ y 7 ∷ y 7 ∷ s ∷ []

other-end : Word Nat
other-end = s ∷ y 7 ∷ s ∷ y 7 ∷ y 7 ∷ s ∷ s ∷ y 8 ∷ []
its-pair : Word Nat
its-pair  = s ∷ y 7 ∷ s ∷ y 7 ∷ s ∷ y 7 ∷ s ∷ y 8 ∷ []

-- One request to both places, and what each shows.
Show : (k w : Nat) (u u′ : Word Nat) (a b : Shown Nat) → Set
Show k w u u′ a b = AllPairs λ h h′ → (shown h k w (at-place h u) ≡ a) × (shown h′ k w (at-place h′ u′) ≡ b)

opaque
  unfolding more moreᶜ more-countedᶜ more-counted from-list

  -- The search of three letters, its place, and what it shows from there.
  a-search : (search-for (y 7 ∷ s ∷ []) ≡ choice [] (choice (false ∷ []) fail (ret 7)) fail)
           × ((at-place list (y 7 ∷ s ∷ []) ≡ session (item 0 ((false ∷ [] , true) ∷ ([] , false) ∷ []) (ret 7) ∷ item 1 (([] , true) ∷ []) fail ∷ []) [])
           × (notes compressed 9 (at-place compressed (y 7 ∷ s ∷ [])) ≡ yields 7 (silent ended)))
  a-search = refl , (refl , refl)

  its-beginning : notes list 9 (by-rounds-in list 2 (search-for (y 7 ∷ s ∷ []))) ≡ silent (silent (silent (yields 7 (silent ended))))
  its-beginning = refl

  -- The first place. One transition shows it, two and more don't.
  first-place : Show 1 1 at-first regular (7 ∷ [] , cut) ([] , cut)
              × (Show 2 2 at-first regular (7 ∷ [] , cut) (7 ∷ [] , cut) × Show 6 6 at-first regular (7 ∷ 7 ∷ 7 ∷ [] , exhausted) (7 ∷ 7 ∷ 7 ∷ [] , exhausted))
  first-place = (((refl , refl) , (refl , refl)) , ((refl , refl) , (refl , refl))) ,
    ((((refl , refl) , (refl , refl)) , ((refl , refl) , (refl , refl))) ,
     (((refl , refl) , (refl , refl)) , ((refl , refl) , (refl , refl))))

  -- The second. Three transitions, and two answers at least. One answer isn't enough.
  second-place : Show 2 3 at-second regular (7 ∷ 7 ∷ [] , cut) (7 ∷ [] , cut)
               × (Show 1 3 at-second regular (7 ∷ [] , cut) (7 ∷ [] , cut) × Show 4 4 at-second regular (7 ∷ 7 ∷ [] , cut) (7 ∷ 7 ∷ [] , cut))
  second-place = (((refl , refl) , (refl , refl)) , ((refl , refl) , (refl , refl))) ,
    ((((refl , refl) , (refl , refl)) , ((refl , refl) , (refl , refl))) ,
     (((refl , refl) , (refl , refl)) , ((refl , refl) , (refl , refl))))

  -- The last. Nothing follows, so a request for exactly the third answer shows it for every
  -- larger quota: by the status, and not by an answer. One for four answers doesn't.
  last-place : Show 3 5 at-last regular (7 ∷ 7 ∷ 7 ∷ [] , cut) (7 ∷ 7 ∷ [] , cut)
             × (Show 3 9 at-last regular (7 ∷ 7 ∷ 7 ∷ [] , cut) (7 ∷ 7 ∷ 7 ∷ [] , exhausted) × Show 4 9 at-last regular (7 ∷ 7 ∷ 7 ∷ [] , exhausted) (7 ∷ 7 ∷ 7 ∷ [] , exhausted))
  last-place = (((refl , refl) , (refl , refl)) , ((refl , refl) , (refl , refl))) ,
    ((((refl , refl) , (refl , refl)) , ((refl , refl) , (refl , refl))) ,
     (((refl , refl) , (refl , refl)) , ((refl , refl) , (refl , refl))))

  -- The neighbour, where something follows: then that request shows nothing.
  not-the-last : Show 3 9 other-end its-pair (7 ∷ 7 ∷ 7 ∷ [] , cut) (7 ∷ 7 ∷ 7 ∷ [] , cut)
  not-the-last = (((refl , refl) , (refl , refl)) , ((refl , refl) , (refl , refl)))

  -- The costs differ for every larger quota.
  costs : AllPairs λ h h′ → (cost h 2 9 (at-place h at-second) ≡ 3) × (cost h′ 2 9 (at-place h′ regular) ≡ 4)
  costs = (((refl , refl) , (refl , refl)) , ((refl , refl) , (refl , refl)))
