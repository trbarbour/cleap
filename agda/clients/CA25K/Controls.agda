{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA25K, small searches from their beginning, each on a store of its own.
module CA25K.Controls where

open import Kics.Base
open import Kics.Bag using (Dec; yes; no)
open import Kics.Runtime
open import CA11J.Rounds using (Request; _answers-within_; more)
open import CA11J.RoundsCertified using (more-is)
open import CA11J.RoundsStores
open import CA20I.Counting using (more-counted)
open import CA21A.Counting using (more-countedᶜ; from-list)
open import CA23C.Trace using (ended; silent; yields; Shown)
open import CA24C.Observed using (notes)
open import CA24C.Controls using (place; two-answers; least-budget)
open import CA25K.Probing
open import CA25K.Needed

------------------------------------------------------------------------
-- WRONG on purpose: a caller who takes page equality for monotone. It looks at the last page
-- first, and then halves.

by-halves : (q : Nat) → Caller (Shown Nat) (Maybe Nat)
by-halves q = probe-both (q answers-within q) λ v w → top (shown-same counts v w)
  where
  half : Nat → Nat
  half zero          = zero
  half (suc zero)    = zero
  half (suc (suc n)) = suc (half n)
  less : Nat → Nat → Nat
  less a       zero    = a
  less zero    (suc c) = zero
  less (suc a) (suc c) = less a c
  -- The pages for b + n differ, and it hopes that all below b are the same.
  between-them : (fuel b n : Nat) → Caller (Shown Nat) (Maybe Nat)
  on : (fuel b n m : Nat) {P : Set} → Dec P → Caller (Shown Nat) (Maybe Nat)
  between-them zero       b n       = done (just b)
  between-them (suc f)    b zero    = done (just b)
  between-them (suc f)    b (suc n) = probe-both ((b + half (suc n)) answers-within (b + half (suc n))) λ v w → on f b n (half (suc n)) (shown-same counts v w)
  on f b n m (yes _) = between-them f (suc (b + m)) (less n m)
  on f b n m (no _)  = between-them f b m
  top : {P : Set} → Dec P → Caller (Shown Nat) (Maybe Nat)
  top (yes _) = done nothing
  top (no _)  = between-them q 0 q

------------------------------------------------------------------------

start : (h : Keeping) → Tree Nat → SessionIn h Nat
start h t = by-rounds-in h 9 t

-- Whether the pages for 0, 1, ..., q transitions are the same.
agreeing : (h h′ : Keeping) (q : Nat) → SessionIn h Nat → SessionIn h′ Nat → List Bool
agreeing h h′ q x y = go (suc q) 0
  where
  is : {P : Set} → Dec P → Bool
  is (yes _) = true
  is (no _)  = false
  go : Nat → Nat → List Bool
  go zero    b = []
  go (suc n) b = is (shown-same counts (look h (b answers-within b) x) (look h′ (b answers-within b) y)) ∷ go n (suc b)

-- What each caller finds within q, and with how many probes.
found-by : (q : Nat) → Tree Nat → Tree Nat → (h h′ : Keeping) → List (Maybe Nat × Nat)
found-by q t u h h′ = (result p (by-pages counts q) , length (asked p (by-pages counts q))) ∷ (result c (by-answers counts q) , length (asked c (by-answers counts q)))
                    ∷ (result p (by-halves q) , length (asked p (by-halves q))) ∷ []
  where
  p = views h h′ (start h t) (start h′ u)
  c = views-counted h h′ (start h t) (start h′ u)

All-pairs : (Keeping → Keeping → Set) → Set
All-pairs P = (P list list × P list compressed) × (P compressed list × P compressed compressed)

-- An answer now and then none, or the other way round. Then the search is over.
sooner later : Nat → Tree Nat
sooner v = choice [] (ret v) fail
later  v = choice [] fail (ret v)

-- The same with a third part.
sooner-and later-and : Nat → Tree Nat
sooner-and w = choice [] (sooner-in 7) (ret w)
  where
  sooner-in : Nat → Tree Nat
  sooner-in v = choice (false ∷ []) (ret v) fail
later-and w = choice [] (later-in 7) (ret w)
  where
  later-in : Nat → Tree Nat
  later-in v = choice (false ∷ []) fail (ret v)

opaque
  unfolding more more-is moreᶜ more-countedᶜ more-counted from-list

  -- Equal answers, one later than the other. The pages differ at 2, and are equal again.
  delayed : All-pairs λ h h′ → agreeing h h′ 5 (start h (sooner 7)) (start h′ (later 7)) ≡ true ∷ true ∷ false ∷ true ∷ true ∷ true ∷ []
  delayed = (refl , refl) , (refl , refl)

  -- One search is over at the beginning, and the other after a transition.
  over-at-once : All-pairs λ h h′ → agreeing h h′ 3 (snd (more-in h (9 answers-within 9) (start h fail))) (start h′ fail) ≡ false ∷ true ∷ true ∷ true ∷ []
  over-at-once = (refl , refl) , (refl , refl)

  -- Equal again, and later different for good: another answer.
  twice-apart : All-pairs λ h h′ → agreeing h h′ 7 (start h (sooner-and 5)) (start h′ (later-and 6)) ≡ true ∷ true ∷ true ∷ false ∷ true ∷ false ∷ false ∷ false ∷ []
  twice-apart = (refl , refl) , (refl , refl)

  -- The callers of this step find the first. The one that halves finds nothing, or a later one.
  callers : All-pairs λ h h′ → (found-by 5 (sooner 7) (later 7) h h′ ≡ (just 2 , 6) ∷ (just 2 , 2) ∷ (nothing , 2) ∷ [])
                             × ((found-by 5 (sooner-and 5) (later-and 6) h h′ ≡ (just 3 , 8) ∷ (just 3 , 2) ∷ (just 5 , 6) ∷ [])
                             × (found-by 5 (sooner 7) (sooner 7) h h′ ≡ (nothing , 12) ∷ (nothing , 4) ∷ (nothing , 2) ∷ []))
  callers = ((refl , (refl , refl)) , (refl , (refl , refl))) , ((refl , (refl , refl)) , (refl , (refl , refl)))

------------------------------------------------------------------------
-- The snapshots that need many probes (CA25K.Needed) are places of a search. This tree has
-- one choice fewer than parts. After as many transitions as it has choices, all parts wait.

spine : ID → Tree Nat → List Bool → Tree Nat
spine i t []      = t
spine i t (b ∷ l) = choice i (spine (true ∷ i) t l) (tree-for 7 b)

waiting-for : (h : Keeping) → Tree Nat → (choices : Nat) → SessionIn h Nat
waiting-for h t n = snd (more-in h (n answers-within n) (start h t))

opaque
  unfolding more more-is moreᶜ more-countedᶜ more-counted from-list

  -- The steady snapshot for q = 3 on both stores, and one of its variants. Each has the notes
  -- of Needed.noting.
  reached : (h : Keeping) → (notes h 9 (waiting-for h (spine [] fail (false ∷ true ∷ false ∷ true ∷ [])) 4) ≡ noting 7 9 (turns 7 false 5))
                          × (notes h 9 (waiting-for h (spine [] fail (false ∷ true ∷ true ∷ false ∷ [])) 4) ≡ noting 7 9 (exchanged 7 1 (turns 7 false 5)))
  reached list       = refl , refl
  reached compressed = refl , refl
