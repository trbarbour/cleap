{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA38N, closed cases, computed by Agda: the spelling of small texts, two codecs, and both readers on CA35T's texts written by hand. Nobody imports
-- this module.
module CA38N.Controls where

open import Kics.Base
open import CA22B.Text using (Symbol ; write ; read)
open import CA32I.Codec using (Codec ; get ; number ; listed)
open import CA32I.Controls using (fork)
open import CA32I.Saved using (Code ; block ; code)
import CA33I.Together as Several
open import CA33I.Whole
open import CA34T.Controls using (all-answers ; at-0 ; at-1)
open import CA34T.Once using (Refusal ; unfit ; dangling ; encode)
open import CA35T.Canonical using (Fault ; refused ; other-form)
open import CA35T.Controls using (text ; first ; last)
open import CA36N.OnePass using (indexed)
open import CA38N.Decoder
open import CA38N.Quick
open import CA38N.Spelled
open Symbol

------------------------------------------------------------------------
-- 1. The spelling

-- Nothing; 0; 10, 0 and 7
spelled : (well-spelled [] ≡ true) × ((well-spelled (d0 ∷ end ∷ []) ≡ true) × (well-spelled (d1 ∷ d0 ∷ end ∷ d0 ∷ end ∷ d7 ∷ end ∷ []) ≡ true))
spelled = refl , refl , refl

-- 00 and 07; an end without a number; a number without an end, where the lenient reader drops it
misspelled : (well-spelled (d0 ∷ d0 ∷ end ∷ []) ≡ false) × ((well-spelled (d0 ∷ d7 ∷ end ∷ []) ≡ false) × ((well-spelled (d7 ∷ end ∷ end ∷ []) ≡ false)
           × ((well-spelled (d7 ∷ end ∷ d1 ∷ []) ≡ false) × (read (d7 ∷ end ∷ d1 ∷ []) ≡ 7 ∷ []))))
misspelled = refl , refl , refl , refl , refl

------------------------------------------------------------------------
-- 2. Two codecs

module Numbers = Faster (listed number) (whole-front (listed number))
module Plans   = Faster code (whole-front code)

-- Two numbers; one is missing; one is too many; and a needless 0 in the last one
lists : (Numbers.decode-faster (write (2 ∷ 5 ∷ 16 ∷ [])) ≡ just (5 ∷ 16 ∷ [])) × ((Numbers.decode-faster (write (2 ∷ 5 ∷ [])) ≡ nothing)
      × ((Numbers.decode-faster (write (2 ∷ 5 ∷ 16 ∷ 1 ∷ [])) ≡ nothing) × (Numbers.decode-faster (d1 ∷ end ∷ d0 ∷ d5 ∷ end ∷ []) ≡ nothing)))
lists = refl , refl , refl , refl

nobody : Code
nobody = block 0 tt [] []

-- The size of a plan is written in front of it. Here it is 1. The codec reads the plan with a larger size too, and only the numbers tell that this isn't its text.
too-large : (Plans.decode-faster (write (1 ∷ 0 ∷ 0 ∷ 0 ∷ 0 ∷ [])) ≡ just nobody)
          × ((get code (3 ∷ 0 ∷ 0 ∷ 0 ∷ 0 ∷ []) ≡ just (nobody , [])) × ((well-spelled (write (3 ∷ 0 ∷ 0 ∷ 0 ∷ 0 ∷ [])) ≡ true)
          × ((Plans.decode-faster (write (3 ∷ 0 ∷ 0 ∷ 0 ∷ 0 ∷ [])) ≡ nothing) × (Whole.decode code (write (3 ∷ 0 ∷ 0 ∷ 0 ∷ 0 ∷ [])) ≡ nothing))))
too-large = refl , refl , refl , refl , refl

------------------------------------------------------------------------
-- 3. The readers

Reply Answer : Set
Reply  = Refusal ⊎ List (Maybe (List (List Bool)))
Answer = Fault ⊎ List (Maybe (List (List Bool)))

lenient : Nat → List Symbol → Reply
lenient f = seen-faster fork f [] (all-answers f)

strict : Nat → List Symbol → Answer
strict f = strictly-faster fork f [] (all-answers f) indexed

-- A needless 0 in front of the text
zero-before : List Symbol → List Symbol
zero-before cs = d0 ∷ cs

-- The size of the plan one larger: the second number, behind the version
larger : List Nat → List Nat
larger (v ∷ m ∷ ns) = v ∷ suc m ∷ ns
larger ns           = ns

opaque
  unfolding encode decode-shared

  -- The codec reads the plan with the larger size too. The header's numbers tell.
  larger-size : (lenient 5 (write (larger (read (text (first ∷ []) (1 ∷ []))))) ≡ inl (unfit Several.malformed)) × (lenient 5 (write (read (text (first ∷ []) (1 ∷ [])))) ≡ inr (just at-0 ∷ []))
  larger-size = refl , refl

  -- In the one form: a miss and a repeat
  taken : (lenient 5 (text (first ∷ last ∷ []) (1 ∷ 0 ∷ 2 ∷ 1 ∷ [])) ≡ inr (just at-0 ∷ nothing ∷ just at-1 ∷ just at-0 ∷ []))
        × (strict 5 (text (first ∷ last ∷ []) (1 ∷ 0 ∷ 2 ∷ 1 ∷ [])) ≡ inr (just at-0 ∷ nothing ∷ just at-1 ∷ just at-0 ∷ []))
  taken = refl , refl

  -- Another order, and a place that nobody needs: only the lenient reader takes it.
  reversed : (lenient 5 (text (first ∷ last ∷ first ∷ []) (2 ∷ 1 ∷ [])) ≡ inr (just at-1 ∷ just at-0 ∷ [])) × (strict 5 (text (first ∷ last ∷ first ∷ []) (2 ∷ 1 ∷ [])) ≡ inl other-form)
  reversed = refl , refl

  -- Two references to no place, behind a fault of the form. The first one is named.
  late : (lenient 5 (text (first ∷ first ∷ []) (2 ∷ 1 ∷ 9 ∷ 4 ∷ [])) ≡ inl (dangling 8)) × (strict 5 (text (first ∷ first ∷ []) (2 ∷ 1 ∷ 9 ∷ 4 ∷ [])) ≡ inl (refused (dangling 8)))
  late = refl , refl

  -- All of that, and the text is for fuel 5. And all of that, misspelled: then nothing else is said.
  first-of-all : (strict 4 (text (first ∷ first ∷ []) (2 ∷ 9 ∷ [])) ≡ inl (refused (unfit Several.other-run)))
               × ((strict 4 (zero-before (text (first ∷ first ∷ []) (2 ∷ 9 ∷ []))) ≡ inl (refused (unfit Several.malformed)))
               × (lenient 4 (zero-before (text (first ∷ first ∷ []) (2 ∷ 9 ∷ []))) ≡ inl (unfit Several.malformed)))
  first-of-all = refl , refl , refl
