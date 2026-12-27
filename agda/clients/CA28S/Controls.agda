{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA28S, small searches by computing, on all four pairs of stores.
module CA28S.Controls where

open import Kics.Base
open import Kics.Runtime
open import CA11J.Rounds using (more; _answers-within_)
open import CA11J.RoundsCertified using (more-is)
open import CA11J.RoundsStores
open import CA20I.Counting using (more-counted)
open import CA21A.Counting using (more-countedᶜ; from-list)
open import CA23C.Trace using (Reply; reply; Trace; ended; silent; yields)
open import CA24C.Observed using (notes)
open import CA25K.Controls using (All-pairs)
open import CA25K.Costs using (number-on)
open import CA25K.Probing
open import CA28S.Needed
open import CA28S.Pairs

-- The search with m + 1 answers, always 7, and its changes.
the-search : (h : Keeping) (m : Nat) → SessionIn h Nat
the-search h m = start counts 7 m h
with-change : (h : Keeping) (m : Nat) → End → Nat → SessionIn h Nat
with-change h m = start-changed counts 7 m h

-- What a caller finds, and its probes of each side.
finds : {h h′ : Keeping} → SessionIn h Nat → SessionIn h′ Nat → Caller (Reply Nat) (Maybe Nat) → Maybe Nat × (Nat × Nat)
finds {h} {h′} x y P = result seen P , (number-on one (asked seen P) , number-on other (asked seen P))
  where seen = views-counted h h′ x y

-- One search against itself, and against its changes 0 and 1 for one answer, or 0, 1 and 2 for two.
all-1 all-2 : (h h′ : Keeping) → End → Caller (Reply Nat) (Maybe Nat) → List (Maybe Nat × (Nat × Nat))
all-1 h h′ e P = finds {h} {h′} (the-search h 0) (the-search h′ 0) P ∷ finds {h} {h′} (with-change h 0 e 0) (the-search h′ 0) P ∷ finds {h} {h′} (with-change h 0 e 1) (the-search h′ 0) P ∷ []
all-2 h h′ e P = finds {h} {h′} (the-search h 1) (the-search h′ 1) P ∷ finds {h} {h′} (with-change h 1 e 0) (the-search h′ 1) P
               ∷ finds {h} {h′} (with-change h 1 e 1) (the-search h′ 1) P ∷ finds {h} {h′} (with-change h 1 e 2) (the-search h′ 1) P ∷ []

on-both : (Keeping → Set) → Set
on-both P = P list × P compressed

opaque
  unfolding more more-is moreᶜ more-countedᶜ more-counted from-list

  -- n = 1, q = 3. Two probes of each side for equal searches. Both forms of the last change
  -- are found at 3, and only by the second probe.
  one-answer : All-pairs λ h h′ → (all-1 h h′ one-answer-more (by-answers counts 3) ≡ (nothing , (2 , 2)) ∷ (just 2 , (1 , 1)) ∷ (just 3 , (2 , 2)) ∷ [])
                                × (all-1 h h′ goes-on (by-answers counts 3) ≡ (nothing , (2 , 2)) ∷ (just 2 , (1 , 1)) ∷ (just 3 , (2 , 2)) ∷ [])
  one-answer = ((refl , refl) , (refl , refl)) , ((refl , refl) , (refl , refl))

  -- n = 2, q = 5. The last answer one transition later is found at 4.
  two-answers : All-pairs λ h h′ → (all-2 h h′ one-answer-more (by-answers counts 5) ≡ (nothing , (3 , 3)) ∷ (just 2 , (1 , 1)) ∷ (just 4 , (2 , 2)) ∷ (just 5 , (3 , 3)) ∷ [])
                                 × (all-2 h h′ goes-on (by-answers counts 5) ≡ (nothing , (3 , 3)) ∷ (just 2 , (1 , 1)) ∷ (just 4 , (2 , 2)) ∷ (just 5 , (3 , 3)) ∷ [])
  two-answers = ((refl , refl) , (refl , refl)) , ((refl , refl) , (refl , refl))

  -- One probe fewer of each side misses the last change, although all these have one answer.
  too-few : All-pairs λ h h′ → all-1 h h′ goes-on (firsts counts 1 1 3) ≡ (nothing , (1 , 1)) ∷ (just 2 , (1 , 1)) ∷ (nothing , (1 , 1)) ∷ []
  too-few = (refl , refl) , (refl , refl)

  -- The words themselves, for n = 1.
  words : on-both λ h → (notes h 9 (the-search h 0) ≡ silent (yields 7 (silent ended)))
                      × ((notes h 9 (with-change h 0 goes-on 0) ≡ silent (silent (yields 7 ended)))
                      × ((notes h 9 (with-change h 0 one-answer-more 1) ≡ silent (yields 7 (yields 7 ended)))
                      × (notes h 9 (with-change h 0 goes-on 1) ≡ silent (yields 7 (silent (silent ended))))))
  words = (refl , (refl , (refl , refl))) , (refl , (refl , (refl , refl)))

  -- With a quota beyond the word. The last answer one transition later: two answers wanted
  -- show nothing, and one answer wanted shows the cost, and the status as well.
  beyond : on-both λ h → (look-counted h (2 answers-within 9) (the-search h 0) ≡ reply (7 ∷ []) exhausted 3)
                       × ((look-counted h (2 answers-within 9) (with-change h 0 goes-on 0) ≡ reply (7 ∷ []) exhausted 3)
                       × ((look-counted h (1 answers-within 9) (the-search h 0) ≡ reply (7 ∷ []) cut 2)
                       × (look-counted h (1 answers-within 9) (with-change h 0 goes-on 0) ≡ reply (7 ∷ []) exhausted 3)))
  beyond = (refl , (refl , (refl , refl))) , (refl , (refl , (refl , refl)))

  -- The last change in both forms, with the quota 3 and beyond it.
  last-one : on-both λ h → (look-counted h (2 answers-within 3) (with-change h 0 one-answer-more 1) ≡ reply (7 ∷ 7 ∷ []) exhausted 3)
                         × ((look-counted h (2 answers-within 3) (with-change h 0 goes-on 1) ≡ reply (7 ∷ []) cut 3)
                         × (look-counted h (2 answers-within 9) (with-change h 0 goes-on 1) ≡ reply (7 ∷ []) exhausted 4))
  last-one = (refl , (refl , refl)) , (refl , (refl , refl))
