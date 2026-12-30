{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA36P, closed cases, each computed by Agda. `bundle` is CA35A's: x is at most 2, y at most x, and a row (x + y , z) pays
-- x + 2y + 1 + 3z. `change` pays x + 2y with both draws at most 1. Rows are worked out by hand.
module CA36P.Controls where

open import Kics.Base
open import Kics.Runtime hiding (run ; Verdict)
open import Kics.Types
open import Link.Read using (Envᴸ)
open import Search.Programs using (numᴸ)
open import Meaning.Demand using (∅ ; _▸_ ; nat ; here ; there)
open import CA15E.Prune using (Told ; it-is ; not-known)
open import CA18B.Hints using (size)
open import CA19F.Package using (hints-for ; plain ; route)
open import CA19F.Program using (Point ; keys-of)
open import CA19F.Queries using (bundle-offer ; change-offer)
open import CA20F.Judge using (Verdict ; unknown ; too-little-fuel) renaming (it-is to says)
open import CA28O.Preset using (resolve-point)
open import CA28O.Way using (all-on)
open import CA31A.Stock using (yes ; no)
open import CA31B.Settle using (whole)
open import CA34A.Asked using (x-is ; y-below-x ; z-is) renaming (Said to Answers)
open import CA34Q.Mapped using (numbers ; derived-names)
open import CA35A.Settling using (the-test)
open import CA35A.Controls using (not-equal)
open import CA35P.Controls using (billion ; with-amount ; one-or-three)
open import CA35P.Skip using (quick-on ; whole-on ; gathered-but)
open import CA36P.Caller
open import CA36P.Right using (bundle-settled ; bundle-first ; the-number)

module _ (l : Answers) (t c fuel : Nat) where

  at-first : List (Nat × Nat) × Verdict
  at-first = bundle-first 2 t c fuel [] 9 all-on l

  at-last : Outcome (Nat × Nat)
  at-last = bundle-settled 2 t c fuel [] 9 all-on l

  -- GivenAmount's way, after the same answers
  other-way : Outcome (Nat × Nat)
  other-way = ask-after 9 fuel bundle-offer [] (numbers 2 t c) (the-number 2 t c) (derived-names [] 2 t c l)

  other-first : List (Nat × Nat) × Told
  other-first = quick-after 9 fuel bundle-offer [] (numbers 2 t c) (the-number 2 t c) (derived-names [] 2 t c l)

------------------------------------------------------------------------
-- 1. 10^9 due, which small draws can't pay, after "y isn't x"

too-much : (at-last not-equal billion 1 9 ≡ outcome [] exhausted) × (other-way not-equal billion 1 9 ≡ outcome [] exhausted)
too-much = refl , refl

-- With one unit of fuel the search is cut. At first nobody knows.
too-much-cut : (at-first not-equal billion 0 1 ≡ ([] , unknown too-little-fuel)) × ((at-last not-equal billion 0 1 ≡ outcome [] cut) × (other-way not-equal billion 0 1 ≡ outcome [] cut))
too-much-cut = refl , refl , refl

-- CA35A's cases, with rows, without, and where the status is open at first
as-before : (at-last not-equal 5 0 9 ≡ outcome ((3 , 0) ∷ []) exhausted) × ((at-last not-equal 7 0 9 ≡ outcome [] exhausted) × (at-last [] 7 1 9 ≡ outcome ((4 , 0) ∷ (2 , 1) ∷ []) exhausted))
          × ((at-first not-equal 5 0 2 ≡ (((3 , 0) ∷ []) , unknown too-little-fuel)) × (at-last not-equal 5 0 2 ≡ outcome ((3 , 0) ∷ []) exhausted))
as-before = refl , (refl , refl) , refl , refl

------------------------------------------------------------------------
-- 2. Which list. "x is 2" and "y isn't x" decide two of the keys. The list from before the decisions still has them, so it is longer. With
-- fuel for the keys that are left, the shorter list tells the status at once and the longer one doesn't. The settled outcome is the same.

private
  taken : Answers
  taken = (x-is 2 , yes) ∷ not-equal

  before after : List ID
  before = keys-of (the-test [] 2 5 0)
  after  = keys-of (resolve-point (derived-names [] 2 5 0 taken) (the-test [] 2 5 0))

  P : Point
  P = resolve-point (derived-names [] 2 9 0 taken) (the-test [] 2 9 0)

fewer-keys : size after ≡ 1
fewer-keys = refl

old-list : (quick-on 9 1 9 P after ≡ ([] , it-is exhausted)) × ((quick-on 9 1 9 P before ≡ ([] , not-known))
         × ((whole-on 9 1 9 P after ≡ outcome [] exhausted) × (whole-on 9 1 9 P before ≡ outcome [] exhausted)))
old-list = refl , refl , refl , refl

told-at-once : other-first taken 9 0 1 ≡ ([] , it-is exhausted)
told-at-once = refl

------------------------------------------------------------------------
-- 3. An amount of 1 or 3, by the key []. No number can be given for it, and the landed way answers. After the choice is decided the other
-- amount's rows are gone.

private
  open-one : Decisions → Outcome (Nat × Nat)
  open-one δ = settle 9 9 change-offer [] one-or-three computed δ all-on

either : (route change-offer [] one-or-three ≡ plain) × ((open-one [] ≡ outcome ((1 , 1) ∷ (1 , 0) ∷ []) exhausted)
       × ((open-one (([] , false) ∷ []) ≡ outcome ((1 , 0) ∷ []) exhausted) × (open-one (([] , true) ∷ []) ≡ outcome ((1 , 1) ∷ []) exhausted)))
either = refl , refl , refl , refl

------------------------------------------------------------------------
-- 4. What a wrong number would do, if the proof weren't asked for: 7 is due and the solver is told 8. The one row is lost.

wrong-number : (at-last [] 7 0 9 ≡ outcome ((4 , 0) ∷ []) exhausted) × (whole 9 9 all-on (hints-for 8 (the-test [] 2 7 0)) fail ≡ outcome [] exhausted)
wrong-number = refl , refl
