{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA27J, small searches by computing, on all four pairs of stores.
module CA27J.Controls where

open import Kics.Base
open import Kics.Bag using (Dec; yes; no)
open import Kics.Runtime
open import CA11J.Rounds using (more; _answers-within_)
open import CA11J.RoundsCertified using (more-is)
open import CA11J.RoundsStores
open import CA20I.Counting using (more-counted)
open import CA21A.Counting using (more-countedᶜ; from-list)
open import CA23C.Trace using (Shown; Reply; reply; silent; yields; ended)
open import CA24C.Observed using (notes)
open import CA25K.Probing
open import CA27J.Fresh
open import CA27J.Pages
open import CA27J.Words hiding (sooner; later)

All-pairs : (Keeping → Keeping → Set) → Set
All-pairs P = (P list list × P list compressed) × (P compressed list × P compressed compressed)

s : Maybe Nat
s = nothing
y : Maybe Nat
y = just 7

-- Whether the pages for 0, 1, ..., 5 transitions are the same.
agreeing : (h h′ : Keeping) → SessionIn h Nat → SessionIn h′ Nat → List Bool
agreeing h h′ x x′ = go 6 0
  where
  is : {P : Set} → Dec P → Bool
  is (yes _) = true
  is (no _)  = false
  go : Nat → Nat → List Bool
  go zero    b = []
  go (suc n) b = is (shown-same counts (look h (b answers-within b) x) (look h′ (b answers-within b) x′)) ∷ go n (suc b)

-- An answer and then none, or the other way round. These are the trees that Fresh makes for
-- the words with one answer after the first transition.
sooner later : Tree Nat
sooner = choice [] (ret 7) fail
later  = choice [] fail (ret 7)

as-made : (tree-for (y ∷ s ∷ []) tt tt ≡ sooner) × (tree-for (s ∷ y ∷ []) tt tt ≡ later)
as-made = refl , refl

-- The same, and a transition without an answer after both.
sooner-more later-more : (h : Keeping) → SessionIn h Nat
sooner-more h = fresh h (y ∷ s ∷ s ∷ []) tt tt
later-more  h = fresh h (s ∷ y ∷ s ∷ []) tt tt

-- What the caller of this step finds, and with how many probes; then CA25K's.
found-by : (q : Nat) (h h′ : Keeping) → SessionIn h Nat → SessionIn h′ Nat → List (Maybe Nat × Nat)
found-by q h h′ x x′ = (result p (by-fresh counts q) , length (asked p (by-fresh counts q))) ∷ (result p (by-pages counts q) , length (asked p (by-pages counts q))) ∷ []
  where p = views h h′ x x′

-- No search from its beginning has one of these words.
not-whole : (Whole (y ∷ s ∷ []) → ⊥) × ((Whole (s ∷ y ∷ []) → ⊥) × (Whole (s ∷ y ∷ y ∷ s ∷ []) → ⊥))
not-whole = (λ ()) , ((λ { (() , _) }) , λ { (_ , ()) })
-- And their neighbours are allowed.
whole-ones : Whole (y ∷ []) × (Whole (s ∷ y ∷ y ∷ []) × Whole (s ∷ y ∷ s ∷ y ∷ []))
whole-ones = tt , ((tt , tt) , (tt , tt))

opaque
  unfolding more more-is moreᶜ more-countedᶜ more-counted from-list

  -- The earliest pair: 2 is the only budget.
  earliest : All-pairs λ h h′ → agreeing h h′ (by-rounds-in h 3 sooner) (by-rounds-in h′ 3 later) ≡ true ∷ true ∷ false ∷ true ∷ true ∷ true ∷ []
  earliest = (refl , refl) , (refl , refl)

  -- With 0 as the first limit the choice waits for a second round, so all is one later.
  with-limit-0 : All-pairs λ h h′ → agreeing h h′ (by-rounds-in h 0 sooner) (by-rounds-in h′ 0 later) ≡ true ∷ true ∷ true ∷ false ∷ true ∷ true ∷ []
  with-limit-0 = (refl , refl) , (refl , refl)

  -- A leaf and a search that goes on differ at 1 already, but at 2 as well.
  leaf-or-not : All-pairs λ h h′ → agreeing h h′ (by-rounds-in h 3 (ret 7)) (by-rounds-in h′ 3 sooner) ≡ true ∷ false ∷ false ∷ true ∷ true ∷ true ∷ []
  leaf-or-not = (refl , refl) , (refl , refl)

  -- One answer with a larger quota: only the end of the search shows the earliest pair.
  at-the-end : All-pairs λ h h′ → (look h (1 answers-within 9) (by-rounds-in h 3 sooner) ≡ ((7 ∷ []) , cut)) × (look h′ (1 answers-within 9) (by-rounds-in h′ 3 later) ≡ ((7 ∷ []) , exhausted))
  at-the-end = ((refl , refl) , (refl , refl)) , ((refl , refl) , (refl , refl))

  -- Where something follows the two pages are the same, and only the cost shows it.
  not-the-end : All-pairs λ h h′ → (look h (1 answers-within 9) (sooner-more h) ≡ look h′ (1 answers-within 9) (later-more h′))
                                 × ((look-counted h (1 answers-within 9) (sooner-more h) ≡ reply (7 ∷ []) cut 2) × (look-counted h′ (1 answers-within 9) (later-more h′) ≡ reply (7 ∷ []) cut 3))
  not-the-end = ((refl , (refl , refl)) , (refl , (refl , refl))) , ((refl , (refl , refl)) , (refl , (refl , refl)))

  -- The callers for q = 5: with a difference at 2, at 1, and with none.
  callers : All-pairs λ h h′ → (found-by 5 h h′ (by-rounds-in h 3 sooner) (by-rounds-in h′ 3 later) ≡ (just 2 , 2) ∷ (just 2 , 6) ∷ [])
                             × ((found-by 5 h h′ (by-rounds-in h 3 (ret 7)) (by-rounds-in h′ 3 sooner) ≡ (just 1 , 2) ∷ (just 1 , 4) ∷ [])
                             × (found-by 5 h h′ (by-rounds-in h 3 sooner) (by-rounds-in h′ 3 sooner) ≡ (nothing , 8) ∷ (nothing , 12) ∷ []))
  callers = ((refl , (refl , refl)) , (refl , (refl , refl))) , ((refl , (refl , refl)) , (refl , (refl , refl)))

  -- A word that needs a choice whose key is decided, to end in time.
  decided-again : (h : Keeping) → (tree-for (s ∷ s ∷ y ∷ []) tt tt ≡ choice [] (choice [] fail fail) (ret 7))
                                × (notes h 9 (fresh h (s ∷ s ∷ y ∷ []) tt tt) ≡ silent (silent (silent (yields 7 ended))))
  decided-again list       = refl , refl
  decided-again compressed = refl , refl
