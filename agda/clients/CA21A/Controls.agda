{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA21A, small histories with the compressed store. Every number is written by hand.
module CA21A.Controls where

open import Kics.Base
open import Kics.Runtime
open import CA11E.Controls using (again)
open import CA11F.Machine using (length)
open import CA12A.Controls using (deep)
open import CA17A.Controls using (pairs)
open import CA11J.Rounds
open import CA11J.RoundsStores hiding (serve-on)
open import CA19J.Controls using (hasty; patient)
open import CA19J.Marks using (from-limit_after_; _having-spent_)
open import CA19J.Runs using (quotas)
open import CA20I.Counting using (more-counted)
open import CA20K.Readers using (request)
open import CA21A.Counting
open import CA21A.Exact using (noted-in)

private variable
  A : Set

-- What is seen of a reply: the answers, whether anything is left, and the transitions.
data Seen (A : Set) : Set where
  saw : List A → Status → Nat → Seen A

seen : {h : Keeping} → ReplyIn h A → Seen A
seen {h = h} (reply-in vs x n) = saw vs (state-in h x) n

-- After some requests to a new search, the next one.
next : (h : Keeping) (first : Nat) → Tree A → List Request → Request → Seen A
next h first t rs r = seen (more-counted-in h r (left-in (serve-counted-in h rs (by-rounds-in h first t))))

opaque
  unfolding more-countedᶜ more-counted from-list more moreᶜ

  ----------------------------------------------------------------------
  -- Nothing asked, or nothing allowed: no transition, at any session

  zero-quotaᶜ : (k : Nat) (x : Sessionᶜ A) → more-countedᶜ (k answers-within 0) x ≡ reply-in [] x 0
  zero-quotaᶜ zero    x = refl
  zero-quotaᶜ (suc k) x = refl

  zero-demandᶜ : (q : Nat) (x : Sessionᶜ A) → more-countedᶜ (0 answers-within q) x ≡ reply-in [] x 0
  zero-demandᶜ zero    x = refl
  zero-demandᶜ (suc q) x = zero-demandᶜ q x

  ----------------------------------------------------------------------
  -- `deep` has the answers 2 and 1, after 3 and 8 of its 9 transitions

  early : next compressed 1 deep [] (1 answers-within 100) ≡ saw (2 ∷ []) cut 3
  early = refl

  -- Three transitions without an answer: a round opens, a choice is put off, a side fails.
  only-failures : next compressed 1 deep hasty (1 answers-within 3) ≡ saw [] cut 3
  only-failures = refl

  -- After the last answer one side is left, and it fails.
  failing-suffix : next compressed 1 deep (2 answers-within 100 ∷ []) (1 answers-within 100) ≡ saw [] exhausted 1
  failing-suffix = refl
  no-more : next compressed 1 deep (5 answers-within 100 ∷ []) (1 answers-within 100) ≡ saw [] exhausted 0
  no-more = refl

  -- A request that ends as a round opens. One choice waited, and both its sides are pending.
  just-opened : next compressed 1 deep hasty (1 answers-within 1) ≡ saw [] cut 1
  just-opened = refl
  both-sides : length (Sessionᶜ.pending (left-in (serve-counted-in compressed (hasty ++ 1 answers-within 1 ∷ []) (by-rounds-in compressed 1 deep)))) ≡ 2
  both-sides = refl

  ----------------------------------------------------------------------
  -- A key that is met again. The second look costs a transition and no price, so all four
  -- choices and answers of the two paths taken are in the first round: 1 + 2 + 2.
  met-again : (next compressed 1 again [] (9 answers-within 100) ≡ saw (0 ∷ 3 ∷ []) exhausted 5) × (next list 1 again [] (9 answers-within 100) ≡ saw (0 ∷ 3 ∷ []) exhausted 5)
  met-again = refl , refl

  -- With 0 as the first limit the root waits, and a round opens: 2 more.
  met-again-0 : next compressed 0 again [] (1 answers-within 100) ≡ saw (0 ∷ []) cut 4
  met-again-0 = refl

  -- Two equal answers, after 5 and 7 of 8 transitions.
  equal-values : (next compressed 1 pairs [] (1 answers-within 100) ≡ saw (7 ∷ []) cut 5) × (next compressed 1 pairs (1 answers-within 100 ∷ []) (1 answers-within 100) ≡ saw (7 ∷ []) cut 2)
  equal-values = refl , refl

  ----------------------------------------------------------------------
  -- The number goes from one store to the other, and the sum of the quotas doesn't

  by-count : (noted-in 1 deep compressed patient ≡ from-limit 1 after 1 having-spent 6) × (quotas patient ≡ 103)
  by-count = refl , refl

  restored-on-list : fst (more-in list (request (noted-in 1 deep compressed patient)) (by-rounds-in list 1 deep)) ≡ 2 ∷ []
  restored-on-list = refl
  by-quotas : fst (more-in list (request {t = deep} (from-limit 1 after 1 having-spent quotas patient)) (by-rounds-in list 1 deep)) ≡ 2 ∷ 1 ∷ []
  by-quotas = refl
