{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA24C, small sessions on different stores. `deep` (CA12A) has the answers 2 and 1
-- after 3 and 8 of its 9 transitions, with the first limit 1.
module CA24C.Controls where

open import Kics.Base
open import Kics.Bag using (cong)
open import Kics.Runtime
open import CA11C.Compressed using (leaf; node)
open import CA11J.Rounds
open import CA11J.RoundsCertified using (more-is)
open import CA11J.RoundsStores
open import CA12A.Controls using (deep)
open import CA21A.Counting using (more-countedᶜ; from-list)
open import CA20I.Counting using (more-counted)
open import CA23C.Controls using (numbers; sevens)
open import CA23C.Origins using (labelled)
open import CA23C.Trace using (Trace; ended; going; silent; yields; steps; Plan; stop; asks; reply; by-quota)
open import CA24C.Observed
open import CA24C.Exact
import CA17D.Machine as C

-- The place after T transitions, reached with the store h.
place : {A : Set} (h : Keeping) → Nat → Tree A → Nat → SessionIn h A
place h first t T = snd (more-in h (T answers-within T) (by-rounds-in h first t))

from : (h : Keeping) → Nat → SessionIn h Nat
from h = place h 1 deep

-- The least budget that shows a difference, if q is enough.
least-budget : (h h′ : Keeping) (q : Nat) (x : SessionIn h Nat) (y : SessionIn h′ Nat) → Maybe Nat
least-budget h h′ q x y = by (search-difference h h′ x y numbers q)
  where
  by : (notes h q x ≡ notes h′ q y) ⊎ First-difference h h′ x y q → Maybe Nat
  by (inl _) = nothing
  by (inr d) = just (First-difference.budget d)

one-answer : Nat → Tree Nat
one-answer v = choice [] (ret v) fail

opaque
  unfolding more moreᶜ more-is more-countedᶜ more-counted from-list

  ----------------------------------------------------------------------
  -- The same place on both stores, reached in different ways

  same-notes : notes list 9 (from list 0) ≡ notes compressed 9 (from compressed 0)
  same-notes = refl
  whole : notes compressed 9 (from compressed 0) ≡ silent (silent (yields 2 (silent (silent (silent (silent (yields 1 (silent ended))))))))
  whole = refl
  one-place : least-budget compressed list 9 (snd (serve-in compressed ((1 answers-within 9) ∷ (4 answers-within 2) ∷ []) (by-rounds-in compressed 1 deep))) (from list 5) ≡ nothing
  one-place = refl

  ----------------------------------------------------------------------
  -- Another answer, after one silent transition: a budget of 2 is needed

  other-answer : (least-budget list compressed 9 (place list 1 (one-answer 5) 0) (place compressed 1 (one-answer 6) 0) ≡ just 2)
               × ((replies-in list ((1 answers-within 1) ∷ []) (place list 1 (one-answer 5) 0) ≡ ([] , cut) ∷ [])
               × (replies-in compressed ((2 answers-within 2) ∷ []) (place compressed 1 (one-answer 6) 0) ≡ (6 ∷ [] , cut) ∷ []))
  other-answer = refl , (refl , refl)

  -- Silent transitions only: the answer comes one later. The page with 2 shows it.
  silent-steps : (least-budget list compressed 9 (from list 0) (from compressed 1) ≡ just 2)
               × (least-budget list compressed 1 (from list 0) (from compressed 1) ≡ nothing)
  silent-steps = refl , refl

  -- The end shows at once. An idle request has quota 0 and shows the status.
  end-at-zero : (least-budget list compressed 9 (from list 8) (from compressed 9) ≡ just 0)
              × ((replies-in list ((0 answers-within 0) ∷ []) (from list 8) ≡ ([] , cut) ∷ []) × (replies-in compressed ((0 answers-within 0) ∷ []) (from compressed 9) ≡ ([] , exhausted) ∷ []))
  end-at-zero = refl , (refl , refl)

  -- Nothing wanted: whatever the quota is, no transition is made.
  idle : watched-in compressed by-quota 5 (asks (0 answers-within 5) λ _ → stop) (from compressed 0) ≡ reply [] cut 0 ∷ []
  idle = refl

  ----------------------------------------------------------------------
  -- Many requests are no larger budget. This caller looks n times and pays nothing.

  looks : Nat → Plan Nat
  looks zero    = stop
  looks (suc n) = asks (0 answers-within 0) λ _ → looks n
  looking-on : watched-in list by-quota 1 (looks 5) (from list 0) ≡ watched-in compressed by-quota 1 (looks 5) (from compressed 1)
  looking-on = refl

  -- WRONG: one page for fewer answers than transitions. It stops at its answer, and shows
  -- no difference although the budget is enough. The least budget here is 4.
  two-answers : Nat → Tree Nat
  two-answers v = choice [] (ret 7) (choice (true ∷ []) (ret v) fail)
  stops-early : (least-budget list compressed 9 (place list 2 (two-answers 5) 0) (place compressed 2 (two-answers 6) 0) ≡ just 4)
              × (replies-in list ((1 answers-within 4) ∷ []) (place list 2 (two-answers 5) 0) ≡ replies-in compressed ((1 answers-within 4) ∷ []) (place compressed 2 (two-answers 6) 0))
  stops-early = refl , refl

  ----------------------------------------------------------------------
  -- Equal answers with unequal origins. The next transition gives a 7 at both places. With
  -- the path beside each answer they differ (CA23C.Origins).

  same-value : notes list 1 (place list 2 sevens 1) ≡ notes compressed 1 (place compressed 2 sevens 3)
  same-value = refl
  other-origin : (notes list 1 (place list 2 (labelled [] sevens) 1) ≡ yields (false ∷ [] , 7) going)
               × (notes compressed 1 (place compressed 2 (labelled [] sevens) 3) ≡ yields (false ∷ true ∷ [] , 7) going)
  other-origin = refl , refl

  ----------------------------------------------------------------------
  -- What the stores have to agree on. The choice [] is asked twice on the way. A session
  -- whose trie has lost the first decision is a session like any other, and the theorem
  -- holds of it. But it isn't at the list's place, and 2 transitions show that.

  twice : Tree Nat
  twice = choice [] (choice [] (ret 1) (ret 2)) fail
  kept lost : Sessionᶜ Nat
  kept = sessionᶜ (C.item 1 (node [] (just false) leaf leaf) (choice [] (ret 1) (ret 2)) ∷ []) []
  lost = sessionᶜ (C.item 1 leaf (choice [] (ret 1) (ret 2)) ∷ []) []
  lost-decision : (notes compressed 3 kept ≡ silent (yields 1 ended)) × ((notes compressed 3 lost ≡ silent (yields 1 (yields 2 ended))) × (least-budget compressed compressed 9 kept lost ≡ just 2))
  lost-decision = refl , (refl , refl)
