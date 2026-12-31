{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA36N, closed cases, each computed by Agda from CA35T's texts written by hand, by the index and by the scan. Nobody imports this module.
module CA36N.Controls where

open import Kics.Base
open import CA22B.Text using (Symbol ; end)
open import CA32I.Controls using (fork)
import CA33I.Together as Several
open import CA34T.Controls using (all-answers ; at-0 ; at-1)
open import CA34T.Once
open import CA35T.Canonical using (Fault ; refused ; other-form ; normalised)
open import CA35T.Controls using (text ; first ; last ; foreign)
open import CA36N.OnePass

Reply : Set
Reply = Fault ⊎ List (Maybe (List (List Bool)))

once : How → Nat → List Symbol → Reply
once how f = strictly-once how fork f [] (all-answers f)

-- Both ways give this.
_gives_ : List Symbol → Reply → Set
t gives a = (once indexed 5 t ≡ a) × (once scanned 5 t ≡ a)

opaque
  unfolding encode decode

  -- Taken: a miss, a repeat, no reference at all
  taken : text (first ∷ last ∷ []) (1 ∷ 0 ∷ 2 ∷ 1 ∷ []) gives inr (just at-0 ∷ nothing ∷ just at-1 ∷ just at-0 ∷ [])
  taken = refl , refl

  empty : text [] [] gives inr []
  empty = refl , refl

  -- Each of the four things that the form asks for, broken alone
  other-order : text (last ∷ first ∷ []) (2 ∷ 1 ∷ []) gives inl other-form
  other-order = refl , refl

  double : text (first ∷ first ∷ []) (1 ∷ 2 ∷ []) gives inl other-form
  double = refl , refl

  unused : text (first ∷ last ∷ []) (1 ∷ 1 ∷ []) gives inl other-form
  unused = refl , refl

  no-place : text (first ∷ last ∷ []) (1 ∷ 2 ∷ 3 ∷ 9 ∷ []) gives inl (refused (dangling 2))
  no-place = refl , refl

  -- More than one fault. The first reference to no place comes before the form, also if the pass meets the other fault first.
  both : text (first ∷ first ∷ last ∷ []) (2 ∷ 1 ∷ 0 ∷ 7 ∷ 4 ∷ []) gives inl (refused (dangling 6))
  both = refl , refl

  -- The run comes before both. This text is for fuel 5.
  other-run : (once indexed 4 (text (first ∷ first ∷ []) (9 ∷ [])) ≡ inl (refused (unfit Several.other-run)))
            × (once scanned 4 (text (first ∷ first ∷ []) (9 ∷ [])) ≡ inl (refused (unfit Several.other-run)))
  other-run = refl , refl

  -- The normaliser leaves these two as they are, and they are no text of the form: to be unchanged is not enough.
  unchanged : (normalised (text (first ∷ []) (2 ∷ [])) ≡ text (first ∷ []) (2 ∷ [])) × (text (first ∷ []) (2 ∷ []) gives inl (refused (dangling 1)))
            × (normalised (end ∷ []) ≡ end ∷ []) × ((end ∷ []) gives inl (refused (unfit Several.malformed)))
  unchanged = refl , (refl , refl) , refl , (refl , refl)

  -- A place that this request doesn't have is a place of the text like the others.
  kept : (once indexed 5 (text (foreign ∷ first ∷ []) (1 ∷ 2 ∷ [])) ≡ once scanned 5 (text (foreign ∷ first ∷ []) (1 ∷ 2 ∷ [])))
       × (text (foreign ∷ foreign ∷ []) (1 ∷ 2 ∷ []) gives inl other-form)
  kept = refl , (refl , refl)
