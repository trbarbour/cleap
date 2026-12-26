{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA23G, the cursor in a solved store: the first valuation, and the one after a given
-- one. A valuation is all that is kept between two of them. No list is made. CA13H's
-- `listed` gives the same valuations in the same order.
--
-- A store has no dead ends: each unknown is open, or is defined by older ones. So the first
-- valuation is found without a wrong try, wherever it is among all the rows.
module CA23G.Cursor where

open import Kics.Base
open import Kics.Bag using (sym ; trans ; cong ; each)
open import CA13H.Language using (Val)
open import CA13H.Store using (Store ; Form ; val)
open import CA13H.Enumerate using (extend ; listed)

------------------------------------------------------------------------
-- What runs

-- The newest unknown gets its first value: `false` if it is open.
grown : (n : Nat) → Maybe (Form n) → Val n → Val (suc n)
grown n nothing  ρ = ρ , false
grown n (just f) ρ = ρ , val n ρ f

carried : (n : Nat) → Maybe (Form n) → Maybe (Val n) → Maybe (Val (suc n))
carried n d nothing  = nothing
carried n d (just ρ) = just (grown n d ρ)

first-in : (n : Nat) → Store n → Val n
first-in zero    σ       = tt
first-in (suc n) (σ , d) = grown n d (first-in n σ)

-- Like adding one in binary. The defined unknowns are computed again behind the change.
next-in  : (n : Nat) → Store n → Val n → Maybe (Val n)
next-at  : (n : Nat) → Store n → Maybe (Form n) → Val n → Bool → Maybe (Val (suc n))
next-in zero    σ       ρ       = nothing
next-in (suc n) (σ , d) (ρ , b) = next-at n σ d ρ b
next-at n σ nothing  ρ false = just (ρ , true)
next-at n σ nothing  ρ true  = carried n nothing (next-in n σ ρ)
next-at n σ (just f) ρ b     = carried n (just f) (next-in n σ ρ)

------------------------------------------------------------------------
-- A reader is a state, what it shows, and the state after it. `Gives` says which list it
-- gives, end included. The definition is by recursion on the list, so each list has an end.

module _ {S A : Set} (shown : S → A) (after : S → Maybe S) where

  Gives : Maybe S → List A → Set
  Gives m []       = m ≡ nothing
  Gives m (x ∷ xs) = Σ S λ s → (m ≡ just s) × ((shown s ≡ x) × Gives (after s) xs)

  -- At most `q` of them
  ask : Nat → Maybe S → List A
  ask zero    m        = []
  ask (suc q) nothing  = []
  ask (suc q) (just s) = shown s ∷ ask q (after s)

  -- Where the reader is then
  later-on : Nat → Maybe S → Maybe S
  later-on zero    m        = m
  later-on (suc q) nothing  = nothing
  later-on (suc q) (just s) = later-on q (after s)

firsts : {A : Set} → Nat → List A → List A
firsts zero    xs       = []
firsts (suc q) []       = []
firsts (suc q) (x ∷ xs) = x ∷ firsts q xs

without : {A : Set} → Nat → List A → List A
without zero    xs       = xs
without (suc q) []       = []
without (suc q) (x ∷ xs) = without q xs

module _ {S A : Set} {shown : S → A} {after : S → Maybe S} where

  ask-firsts : (q : Nat) (m : Maybe S) (xs : List A) → Gives shown after m xs → ask shown after q m ≡ firsts q xs
  ask-firsts zero    m xs       g                      = refl
  ask-firsts (suc q) m []       refl                   = refl
  ask-firsts (suc q) m (x ∷ xs) (s , refl , refl , g) = cong (shown s ∷_) (ask-firsts q (after s) xs g)

  -- A later request goes on where this one ended.
  goes-on : (q : Nat) (m : Maybe S) (xs : List A) → Gives shown after m xs → Gives shown after (later-on shown after q m) (without q xs)
  goes-on zero    m xs       g                      = g
  goes-on (suc q) m []       refl                   = refl
  goes-on (suc q) m (x ∷ xs) (s , refl , refl , g) = goes-on q (after s) xs g

------------------------------------------------------------------------
-- The cursor gives CA13H's list.

itself : {A : Set} → A → A
itself x = x

private
  wider : (n : Nat) (σ : Store n) (d : Maybe (Form n)) (m : Maybe (Val n)) (ρs : List (Val n))
        → Gives itself (next-in n σ) m ρs → Gives itself (next-in (suc n) (σ , d)) (carried n d m) (each ρs (extend n d))
  wider n σ d        m []       refl                   = refl
  wider n σ nothing  m (ρ ∷ ρs) (_ , refl , refl , g) = (ρ , false) , refl , refl , (ρ , true) , refl , refl , wider n σ nothing (next-in n σ ρ) ρs g
  wider n σ (just f) m (ρ ∷ ρs) (_ , refl , refl , g) = (ρ , val n ρ f) , refl , refl , wider n σ (just f) (next-in n σ ρ) ρs g

gives-listed : (n : Nat) (σ : Store n) → Gives itself (next-in n σ) (just (first-in n σ)) (listed n σ)
gives-listed zero    σ       = tt , refl , refl , refl
gives-listed (suc n) (σ , d) = wider n σ d (just (first-in n σ)) (listed n σ) (gives-listed n σ)
