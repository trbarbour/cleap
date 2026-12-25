{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA17F, the meaning of a request, and that no form, way or part changes it. A form
-- returns what CA14G's `requests` returns for one request, so all that CA14G.Demand proves
-- is about these too. Every client reports the same as the one that gets the whole result
-- as its argument, for any k, any q and any search, also one that CA14G never reaches.
-- For one request each proof is `refl`. The types see the value, and none sees how often it was computed.
module CA17F.Same where

open import Kics.Base
open import Kics.Bag using (cong)
open import Kics.Runtime
open import CA14G.Machine using (module Keep)
open import CA14G.Demand using (requests)
open import CA17F.Requests
open import CA17F.Clients
open Keep using (Search)

first-is : {A : Set} (k q : Nat) (s : Search A) → requests by-one ((k , q) ∷ []) s ≡ (got (plain k q s) ∷ [] , rest (plain k q s))
first-is k q s = refl

-- Several requests, in both ways.
listed-is : {A : Set} (qs : List (Nat × Nat)) (s : Search A) → listed qs s ≡ requests by-one qs s
listed-is []             s = refl
listed-is ((k , q) ∷ qs) s = cong (λ r → (got (plain k q s) ∷ fst r) , snd r) (listed-is qs (rest (plain k q s)))

passed-is : {A : Set} (qs : List (Nat × Nat)) (s : Search A) → passed qs s ≡ requests by-one qs s
passed-is []             s = refl
passed-is ((k , q) ∷ qs) s = cong (λ r → (got (plain k q s) ∷ fst r) , snd r) (passed-is qs (rest (plain k q s)))

module _ {A : Set} (k q : Nat) (s : Search A) where

  fixed-is : fixed k q s ≡ firm (got (plain k q s)) (rest (plain k q s))
  fixed-is = refl

  boxed-is : boxed k q s ≡ box (got (plain k q s)) (rest (plain k q s))
  boxed-is = refl

  opaque
    unfolding sealed

    sealed-is : sealed k q s ≡ plain k q s
    sealed-is = refl

    twice-is : twice k q s ≡ plain k q s
    twice-is = refl

    handed-is : {B : Set} (use : List A → Search A → B) → handed k q s use ≡ use (got (plain k q s)) (rest (plain k q s))
    handed-is use = refl

    -- `Plain.named-…` is the reference, so it isn't in the list.
    plain-match-got : Plain.match-got k q s ≡ Plain.named-got k q s
    plain-match-got = refl
    plain-match-rest : Plain.match-rest k q s ≡ Plain.named-rest k q s
    plain-match-rest = refl
    plain-match-both : Plain.match-both k q s ≡ Plain.named-both k q s
    plain-match-both = refl
    plain-match-none : Plain.match-none k q s ≡ Plain.named-none k q s
    plain-match-none = refl
    plain-local-got : Plain.local-got k q s ≡ Plain.named-got k q s
    plain-local-got = refl
    plain-local-rest : Plain.local-rest k q s ≡ Plain.named-rest k q s
    plain-local-rest = refl
    plain-local-both : Plain.local-both k q s ≡ Plain.named-both k q s
    plain-local-both = refl
    plain-local-none : Plain.local-none k q s ≡ Plain.named-none k q s
    plain-local-none = refl
    plain-inner-got : Plain.inner-got k q s ≡ Plain.named-got k q s
    plain-inner-got = refl
    plain-inner-rest : Plain.inner-rest k q s ≡ Plain.named-rest k q s
    plain-inner-rest = refl
    plain-inner-both : Plain.inner-both k q s ≡ Plain.named-both k q s
    plain-inner-both = refl
    plain-inner-none : Plain.inner-none k q s ≡ Plain.named-none k q s
    plain-inner-none = refl
    fixed-match-got : Fixed.match-got k q s ≡ Plain.named-got k q s
    fixed-match-got = refl
    fixed-match-rest : Fixed.match-rest k q s ≡ Plain.named-rest k q s
    fixed-match-rest = refl
    fixed-match-both : Fixed.match-both k q s ≡ Plain.named-both k q s
    fixed-match-both = refl
    fixed-match-none : Fixed.match-none k q s ≡ Plain.named-none k q s
    fixed-match-none = refl
    fixed-named-got : Fixed.named-got k q s ≡ Plain.named-got k q s
    fixed-named-got = refl
    fixed-named-rest : Fixed.named-rest k q s ≡ Plain.named-rest k q s
    fixed-named-rest = refl
    fixed-named-both : Fixed.named-both k q s ≡ Plain.named-both k q s
    fixed-named-both = refl
    fixed-named-none : Fixed.named-none k q s ≡ Plain.named-none k q s
    fixed-named-none = refl
    fixed-local-got : Fixed.local-got k q s ≡ Plain.named-got k q s
    fixed-local-got = refl
    fixed-local-rest : Fixed.local-rest k q s ≡ Plain.named-rest k q s
    fixed-local-rest = refl
    fixed-local-both : Fixed.local-both k q s ≡ Plain.named-both k q s
    fixed-local-both = refl
    fixed-local-none : Fixed.local-none k q s ≡ Plain.named-none k q s
    fixed-local-none = refl
    fixed-inner-got : Fixed.inner-got k q s ≡ Plain.named-got k q s
    fixed-inner-got = refl
    fixed-inner-rest : Fixed.inner-rest k q s ≡ Plain.named-rest k q s
    fixed-inner-rest = refl
    fixed-inner-both : Fixed.inner-both k q s ≡ Plain.named-both k q s
    fixed-inner-both = refl
    fixed-inner-none : Fixed.inner-none k q s ≡ Plain.named-none k q s
    fixed-inner-none = refl
    sealed-match-got : Sealed.match-got k q s ≡ Plain.named-got k q s
    sealed-match-got = refl
    sealed-match-rest : Sealed.match-rest k q s ≡ Plain.named-rest k q s
    sealed-match-rest = refl
    sealed-match-both : Sealed.match-both k q s ≡ Plain.named-both k q s
    sealed-match-both = refl
    sealed-match-none : Sealed.match-none k q s ≡ Plain.named-none k q s
    sealed-match-none = refl
    sealed-named-got : Sealed.named-got k q s ≡ Plain.named-got k q s
    sealed-named-got = refl
    sealed-named-rest : Sealed.named-rest k q s ≡ Plain.named-rest k q s
    sealed-named-rest = refl
    sealed-named-both : Sealed.named-both k q s ≡ Plain.named-both k q s
    sealed-named-both = refl
    sealed-named-none : Sealed.named-none k q s ≡ Plain.named-none k q s
    sealed-named-none = refl
    sealed-local-got : Sealed.local-got k q s ≡ Plain.named-got k q s
    sealed-local-got = refl
    sealed-local-rest : Sealed.local-rest k q s ≡ Plain.named-rest k q s
    sealed-local-rest = refl
    sealed-local-both : Sealed.local-both k q s ≡ Plain.named-both k q s
    sealed-local-both = refl
    sealed-local-none : Sealed.local-none k q s ≡ Plain.named-none k q s
    sealed-local-none = refl
    sealed-inner-got : Sealed.inner-got k q s ≡ Plain.named-got k q s
    sealed-inner-got = refl
    sealed-inner-rest : Sealed.inner-rest k q s ≡ Plain.named-rest k q s
    sealed-inner-rest = refl
    sealed-inner-both : Sealed.inner-both k q s ≡ Plain.named-both k q s
    sealed-inner-both = refl
    sealed-inner-none : Sealed.inner-none k q s ≡ Plain.named-none k q s
    sealed-inner-none = refl
    plain-apart-both : Plain.apart-both k q s ≡ Plain.named-both k q s
    plain-apart-both = refl
    fixed-apart-both : Fixed.apart-both k q s ≡ Plain.named-both k q s
    fixed-apart-both = refl
    sealed-apart-both : Sealed.apart-both k q s ≡ Plain.named-both k q s
    sealed-apart-both = refl
    handed-apart-both : Handed.apart-both k q s ≡ Plain.named-both k q s
    handed-apart-both = refl
    boxed-match-got : Boxed.match-got k q s ≡ Plain.named-got k q s
    boxed-match-got = refl
    boxed-match-rest : Boxed.match-rest k q s ≡ Plain.named-rest k q s
    boxed-match-rest = refl
    boxed-match-both : Boxed.match-both k q s ≡ Plain.named-both k q s
    boxed-match-both = refl
    boxed-match-none : Boxed.match-none k q s ≡ Plain.named-none k q s
    boxed-match-none = refl
    boxed-apart-both : Boxed.apart-both k q s ≡ Plain.named-both k q s
    boxed-apart-both = refl
    handed-match-got : Handed.match-got k q s ≡ Plain.named-got k q s
    handed-match-got = refl
    handed-match-rest : Handed.match-rest k q s ≡ Plain.named-rest k q s
    handed-match-rest = refl
    handed-match-both : Handed.match-both k q s ≡ Plain.named-both k q s
    handed-match-both = refl
    handed-match-none : Handed.match-none k q s ≡ Plain.named-none k q s
    handed-match-none = refl
    handed-local-both : Handed.local-both k q s ≡ Plain.named-both k q s
    handed-local-both = refl
    twice-named-got : Twice.named-got k q s ≡ Plain.named-got k q s
    twice-named-got = refl
    twice-named-rest : Twice.named-rest k q s ≡ Plain.named-rest k q s
    twice-named-rest = refl
    twice-named-both : Twice.named-both k q s ≡ Plain.named-both k q s
    twice-named-both = refl
    twice-named-none : Twice.named-none k q s ≡ Plain.named-none k q s
    twice-named-none = refl
