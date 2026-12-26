{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA21C, small histories, each counted by one store and replayed on the other. Every
-- number is written by hand. `deep` has the answers 2 and 1 after 3 and 8 of 9 transitions,
-- and `pairs` has 7 and 7 after 5 and 7 of 8, with the first limit 1.
--
-- Then two changes of what a transition costs. A rule that doesn't charge the beginning of
-- a round gives a number that is too small. And CA17B's search, which charges more, goes
-- on wrongly from the present search's number, and rightly from its own.
module CA21C.Controls where

open import Kics.Base
open import Kics.Bag using (sym; trans; cong; subst)
open import Kics.Runtime
open import CA10J.Linked
open import CA11F.Machine using (length)
open import CA11J.Controls using (draws)
open import CA11J.Rounds
open import CA11J.RoundsStores hiding (serve-on)
open import CA11J.RoundsStoresCertified
open import CA12A.Controls using (deep)
open import CA14G.Machine using (module Keep)
open import CA17A.Controls using (pairs)
open import CA17A.Words using (Word)
import CA17D.Machine as C
open import CA18A.Occurrences using (place)
open import CA19I.Controls using (branches; words-of; at-place; from-0)
open import CA19I.Stores hiding (moved)
open import CA19J.Runs using (spent; quotas)
open import CA20J.Checkpoint using (having-spent; all-of-it)
open import CA20K.Controls using (paced)
open import CA20K.Readers
open import CA20K.Stores using (stored)
open import CA21C.Compatible
open import CA21C.Either

of : Nat → List Request
of k = k answers-within 100 ∷ []

-- One reply after a history on s, and after its number was replayed on s′.
straight : (s : Keeping) (t : Tree Nat) → List Request → List Request → List (Outcome Nat)
straight s t rs qs = goes-on-from (stored s 1 t) rs qs
moved-to : (s s′ : Keeping) (t : Tree Nat) → List Request → List Request → List (Outcome Nat)
moved-to s s′ t rs qs = goes-on-from (stored s′ 1 t) (replay-of (counted-in s 1 t rs)) qs

-- What the replay itself hands over.
handed-over : (s s′ : Keeping) (t : Tree Nat) → List Request → List (Outcome Nat)
handed-over s s′ t rs = replies-of (stored s′ 1 t) (replay-of (counted-in s 1 t rs)) (by-rounds-in s′ 1 t)

opaque
  unfolding more-alike

  ----------------------------------------------------------------------
  -- T = 0: nothing asked, no answer wanted, no transition allowed

  from-nothing : (counted-in compressed 1 deep [] ≡ having-spent 0)
    × ((counted-in compressed 1 deep (0 answers-within 100 ∷ 1 answers-within 0 ∷ []) ≡ having-spent 0) × (moved-to compressed list deep [] (of 1) ≡ outcome (2 ∷ []) cut ∷ []))
  from-nothing = refl , (refl , refl)

  -- Work, and no answer yet. The first answer then comes one transition later.
  no-answers-yet : (counted-in compressed 1 deep (1 answers-within 2 ∷ []) ≡ having-spent 2)
    × ((handed-over compressed list deep (1 answers-within 2 ∷ []) ≡ outcome [] cut ∷ []) × (moved-to compressed list deep (1 answers-within 2 ∷ []) (1 answers-within 1 ∷ []) ≡ outcome (2 ∷ []) cut ∷ []))
  no-answers-yet = refl , (refl , refl)

  -- Equal values on two pages. The replay ends with the first 7, and the second comes once.
  seven-and-seven : (counted-in list 1 pairs (of 1) ≡ having-spent 5)
    × ((handed-over list compressed pairs (of 1) ≡ outcome (7 ∷ []) cut ∷ []) × (moved-to list compressed pairs (of 1) (2 answers-within 2 ∷ 2 answers-within 1 ∷ []) ≡ outcome (7 ∷ []) cut ∷ outcome [] exhausted ∷ []))
  seven-and-seven = refl , (refl , refl)

  -- The end. The quota was 100, and what was spent is 8. Here 100 would do as well, and
  -- after one answer it wouldn't: the second 7 would never be delivered.
  at-the-end : (counted-in compressed 1 pairs (of 3) ≡ having-spent 8) × (moved-to compressed list pairs (of 3) (of 1) ≡ outcome [] exhausted ∷ [])
  at-the-end = refl , refl
  quotas-there : goes-on-from (stored list 1 pairs) (page (quotas (of 3))) (of 1) ≡ straight compressed pairs (of 3) (of 1)
  quotas-there = refl
  quotas-before : (goes-on-from (stored list 1 pairs) (page (quotas (of 1))) (of 1) ≡ outcome [] exhausted ∷ []) × (straight compressed pairs (of 1) (of 1) ≡ outcome (7 ∷ []) cut ∷ [])
  quotas-before = refl , refl

------------------------------------------------------------------------
-- A rule that charges nothing for the beginning of a round

-- CA20K's `countᶜ`, but for the second line.
unpaid : {A : Set} (k q : Nat) → C.Search A → Nat
unpaid zero    q       s                                             = zero
unpaid (suc k) zero    s                                             = zero
unpaid (suc k) (suc q) (C.search′ g (C.state vs [] []))              = zero
unpaid (suc k) (suc q) (C.search′ g (C.state vs [] ws@(_ ∷ _)))      = unpaid (suc k) q (C.search′ (by-one g) (C.state vs (C.opened g ws []) []))
unpaid (suc k) (suc q) (C.search′ g (C.state vs (C.item n t x ∷ p) ws)) = suc (unpaid (Keep.still x k) q (C.search′ g (C.advance vs ws n t x p)))

rounds-free : {A : Set} (first : Nat) (t : Tree A) → Rule
rounds-free first t rs = go rs (by-rounds-in compressed first t)
  where
  go : List Request → SessionIn compressed _ → Nat
  go []                         x = zero
  go ((k answers-within q) ∷ rs) x = unpaid k q (resumedᶜ x) + go rs (snd (more-in compressed (k answers-within q) x))

opaque
  unfolding more-alike

  -- While one round is enough there is no difference, and then the replay stops too early.
  one-round : rounds-free 1 deep (of 1) ≡ spent (of 1) (by-rounds 1 deep)
  one-round = refl
  too-few : (rounds-free 1 pairs (of 1) ≡ 4) × ((spent (of 1) (by-rounds 1 pairs) ≡ 5) × (all-of-it 1 pairs ≡ 8))
  too-few = refl , (refl , refl)
  again-seven : goes-on-from (stored list 1 pairs) (page (rounds-free 1 pairs (of 1))) (of 2) ≡ outcome (7 ∷ 7 ∷ []) cut ∷ []
  again-seven = refl

-- So it is no rule for this search, on either store and between the two.
not-right : Right 1 pairs (rounds-free 1 pairs) → ⊥
not-right h = by (h (of 1))
  where
  is-4 is-5 : Nat → Set
  is-4 4 = ⊤
  is-4 _ = ⊥
  is-5 5 = ⊤
  is-5 _ = ⊥
  by : (rounds-free 1 pairs (of 1) ≡ spent (of 1) (by-rounds 1 pairs)) ⊎ ((spent (of 1) (by-rounds 1 pairs) ≡ all-of-it 1 pairs) × (all-of-it 1 pairs ≤ rounds-free 1 pairs (of 1))) → ⊥
  by (inl e)       = subst is-4 (trans (sym (fst too-few)) (trans e (fst (snd too-few)))) tt
  by (inr (e , _)) = subst is-5 (trans (sym (fst (snd too-few))) (trans e (snd (snd too-few)))) tt

not-portable : (s s′ : Keeping) → Portable (stored s 1 pairs) (stored s′ 1 pairs) (rounds-free 1 pairs) → ⊥
not-portable s s′ p = not-right (just-these s s′ 1 pairs (rounds-free 1 pairs) p)

------------------------------------------------------------------------
-- Another search, with another charge

-- CA17B's opens the waiting choices one by one. It gives the first 7 after 7 transitions.
opaque
  unfolding more-alike

  its-own-number : (replies-of (paced 1 pairs) (page 6) (begin (paced 1 pairs)) ≡ outcome [] cut ∷ []) × (replies-of (paced 1 pairs) (page 7) (begin (paced 1 pairs)) ≡ outcome (7 ∷ []) cut ∷ [])
  its-own-number = refl , refl

  -- From the present search's 5 it gives the first 7 again, and from its own 7 it doesn't.
  old-and-new : (goes-on-from (paced 1 pairs) (page 5) (of 2) ≡ outcome (7 ∷ 7 ∷ []) cut ∷ []) × (goes-on-from (paced 1 pairs) (page 7) (of 2) ≡ goes-on-from (paced 1 pairs) (of 1) (of 2))
  old-and-new = refl , refl

------------------------------------------------------------------------
-- Origins of equal answers on two pages

-- `draws` has the value (2 , 0) at the places 1, 3 and 5. The compressed store serves two
-- answers, and the list goes on from its number.
replayed₂ : List Request
replayed₂ = replay-of (counted-in compressed 0 (shape draws) (of 2))

opaque
  unfolding more-alike

  pages : (page₁ list draws 0 replayed₂ (of 3) ≡ (2 , 2) ∷ (2 , 0) ∷ []) × (page₂ list draws 0 replayed₂ (of 3) ≡ (2 , 1) ∷ (2 , 0) ∷ (2 , 1) ∷ [])
  pages = refl , refl

  before-it : (2 , 0) ∈ answers (by-rounds-given-in list draws 0 replayed₂)
  before-it = inr (inl refl)
  after-it : (2 , 0) ∈ page₂ list draws 0 replayed₂ (of 3)
  after-it = inr (inl refl)
  undisturbed : (2 , 0) ∈ page₂ compressed draws 0 (of 2) (of 2)
  undisturbed = inr (inl refl)

  at-1 : place (answers (by-rounds-given-in list draws 0 replayed₂)) before-it ≡ 1
  at-1 = refl
  at-3 : length (page₁ list draws 0 replayed₂ (of 3)) + place (page₂ list draws 0 replayed₂ (of 3)) after-it ≡ 3
  at-3 = refl
  as-far : Absolute draws 0 compressed list (of 2) (of 3) (of 2) after-it undisturbed
  as-far = refl

-- The same value and the same place in the whole search: one origin, on either store.
one-origin : origin₂ list draws 0 replayed₂ (of 3) after-it ≡ origin₂ compressed draws 0 (of 2) (of 2) undisturbed
one-origin = origins-after draws 0 compressed list (of 2) (of 3) (of 2) after-it undisturbed as-far

-- The same value on the page before: another origin.
words-differ : (just (branches (origin list draws 0 replayed₂ before-it)) ≡ just (false ∷ true ∷ true ∷ []))
  × (just (branches (origin₂ list draws 0 replayed₂ (of 3) after-it)) ≡ just (false ∷ false ∷ true ∷ true ∷ []))
words-differ = trans (sym (cong words-of (certified-in list draws 0 replayed₂ before-it))) (trans (cong (at-place 0) at-1) (fst from-0)) ,
               trans (sym (cong words-of (certified₂ list draws 0 replayed₂ (of 3) after-it))) (trans (cong (at-place 0) at-3) (fst (snd from-0)))

two-origins : origin list draws 0 replayed₂ before-it ≡ origin₂ list draws 0 replayed₂ (of 3) after-it → ⊥
two-origins e = differ (trans (sym (fst words-differ)) (trans (cong (λ o → just (branches o)) e) (snd words-differ)))
  where
  differ : _≡_ {A = Maybe Word} (just (false ∷ true ∷ true ∷ [])) (just (false ∷ false ∷ true ∷ true ∷ [])) → ⊥
  differ e = subst (λ { (just (_ ∷ true ∷ _)) → ⊤ ; _ → ⊥ }) e tt
