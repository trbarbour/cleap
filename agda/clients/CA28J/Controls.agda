{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA28J, small searches by computing, on all four pairs of stores.
module CA28J.Controls where

open import Kics.Base
open import Kics.Bag using (Dec; yes; no)
open import Kics.Runtime
open import CA11J.Rounds using (more; _answers-within_)
open import CA11J.RoundsCertified using (more-is)
open import CA11J.RoundsStores
open import CA20I.Counting using (more-counted)
open import CA21A.Counting using (more-countedᶜ; from-list)
open import CA23C.Trace using (ended; silent; yields; reply)
open import CA24C.Observed using (notes)
open import CA25K.Probing
open import CA28J.Roots using (start)

All-pairs : (Keeping → Keeping → Set) → Set
All-pairs P = (P list list × P list compressed) × (P compressed list × P compressed compressed)

-- Whether the pages for 0, 1, ..., 6 transitions are the same.
agreeing : (h h′ : Keeping) → SessionIn h Nat → SessionIn h′ Nat → List Bool
agreeing h h′ x y = go 7 0
  where
  is : {P : Set} → Dec P → Bool
  is (yes _) = true
  is (no _)  = false
  go : Nat → Nat → List Bool
  go zero    b = []
  go (suc n) b = is (shown-same counts (look h (b answers-within b) x) (look h′ (b answers-within b) y)) ∷ go n (suc b)

-- The answer 7 on the left, or on the right; and with a second part on the right, so that
-- something follows both.
on-left on-right : Tree Nat
on-left  = choice [] (ret 7) fail
on-right = choice [] fail (ret 7)

left-more right-more : Tree Nat
left-more  = choice [] (ret 7) (choice (false ∷ []) fail fail)
right-more = choice [] fail (choice (false ∷ []) (ret 7) fail)

opaque
  unfolding more more-is moreᶜ more-countedᶜ more-counted from-list

  -- The sharp pair: 3 is the only budget.
  sharp : All-pairs λ h h′ → agreeing h h′ (start h on-left) (start h′ on-right) ≡ true ∷ true ∷ true ∷ false ∷ true ∷ true ∷ true ∷ []
  sharp = (refl , refl) , (refl , refl)

  its-notes : (h : Keeping) → (notes h 9 (start h on-left) ≡ silent (silent (yields 7 (silent ended)))) × (notes h 9 (start h on-right) ≡ silent (silent (silent (yields 7 ended))))
  its-notes list       = refl , refl
  its-notes compressed = refl , refl

  -- With first limit 0 on one side only, 2 can be the only budget. So both must have it.
  one-side : All-pairs λ h h′ → agreeing h h′ (by-rounds-in h 1 (choice [] (ret 7) (choice [] fail fail))) (start h′ on-left) ≡ true ∷ true ∷ false ∷ true ∷ true ∷ true ∷ true ∷ []
  one-side = (refl , refl) , (refl , refl)

  -- A leaf against a choice that waits: 1, 2 and here 3 too.
  leaf-or-choice : All-pairs λ h h′ → agreeing h h′ (start h (ret 7)) (start h′ on-left) ≡ true ∷ false ∷ false ∷ false ∷ true ∷ true ∷ true ∷ []
  leaf-or-choice = (refl , refl) , (refl , refl)

  -- The same left sides, so 3 shows nothing. The right sides differ, later.
  same-left : All-pairs λ h h′ → agreeing h h′ (start h (choice [] fail (ret 7))) (start h′ (choice [] fail (ret 8))) ≡ true ∷ true ∷ true ∷ true ∷ false ∷ false ∷ false ∷ []
  same-left = (refl , refl) , (refl , refl)

  -- At quota 3 the sharp pair differs by its answers. The cost and the status are the same.
  only-answers : All-pairs λ h h′ → (look-counted h (1 answers-within 3) (start h on-left) ≡ reply (7 ∷ []) cut 3) × (look-counted h′ (1 answers-within 3) (start h′ on-right) ≡ reply [] cut 3)
  only-answers = ((refl , refl) , (refl , refl)) , ((refl , refl) , (refl , refl))

  -- One answer with a larger quota: the cost shows the pair, and the status does too, since
  -- one of the searches is over.
  cost-and-status : All-pairs λ h h′ → (look-counted h (1 answers-within 9) (start h on-left) ≡ reply (7 ∷ []) cut 3) × (look-counted h′ (1 answers-within 9) (start h′ on-right) ≡ reply (7 ∷ []) exhausted 4)
  cost-and-status = ((refl , refl) , (refl , refl)) , ((refl , refl) , (refl , refl))

  -- Where something follows, only the cost does.
  only-cost : All-pairs λ h h′ → (look-counted h (1 answers-within 9) (start h left-more) ≡ reply (7 ∷ []) cut 3) × (look-counted h′ (1 answers-within 9) (start h′ right-more) ≡ reply (7 ∷ []) cut 6)
  only-cost = ((refl , refl) , (refl , refl)) , ((refl , refl) , (refl , refl))
