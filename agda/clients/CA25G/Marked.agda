{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA25G: CA24I's session with a mark on every block that has no price yet, and a note
-- of the marks whose blocks are priced. A mark is given to a place in the plan when the
-- session is opened, so two blocks that are the same have two marks. The type of the marks
-- is a parameter: the session can't look at one.
module CA25G.Marked where

open import Kics.Base
open import Kics.Runtime using (Decisions ; Status ; exhausted ; cut)
open import CA13H.Language using (Val)
open import CA13H.Store using (Store)
open import CA14C.Program using (map)
open import CA19B.Plan
open import CA23G.Cursor using (first-in ; next-in)
open import CA24I.Session

note : {M B : Set} → M → List M × B → List M × B
note i (is , b) = i ∷ is , b

module _ {M A : Set} where

  data Marked : Set where
    marked : Place {A} → Status → List (Ready {A}) → List (M × Branch A) → Marked

  data Onward : Set where
    gone : Marked → Onward
    gave : A → Marked → Onward

  data Prices : Set where
    prices : Status → List (Ready {A}) → List (M × Branch A) → Prices

  -- Without the marks
  forget : Marked → Session
  forget (marked p s rs βs) = session p s rs (map snd βs)

  -- The marks of the blocks that have no price yet
  open-marks : Marked → List M
  open-marks (marked _ _ _ βs) = map fst βs

module _ {M A : Set} (f : Nat) (δ : Decisions) where

  from-row′ : (β : Branch A) → Store (width β) → Status → List Ready → List (M × Branch A) → Val (width β) → List M × Onward {M} {A}
  from-row′ β σ s rs βs ρ = [] , gave (shown β ρ) (marked (on β σ ρ) s rs βs)

  -- `judged` is entered here and in `price-on′`, and nowhere else. Each time the mark is noted.
  seek′   : Status → List (M × Branch A) → List M × Onward {M} {A}
  judge′  : (β : Branch A) → Judged → Status → List (M × Branch A) → List M × Onward {M} {A}
  opened′ : (β : Branch A) → Maybe (Store (width β)) → Status → List (M × Branch A) → List M × Onward {M} {A}
  seek′ s []             = [] , gone (marked before s [] [])
  seek′ s ((i , β) ∷ βs) = note i (judge′ β (judged f δ β) s βs)
  judge′ β passed   s βs = seek′ s βs
  judge′ β unpaid   s βs = seek′ cut βs
  judge′ β (paid ε) s βs = opened′ β (solve β ε) s βs
  opened′ β nothing  s βs = seek′ s βs
  opened′ β (just σ) s βs = from-row′ β σ s [] βs (first-in (width β) σ)

  seek-ready′   : Status → List Ready → List (M × Branch A) → List M × Onward {M} {A}
  opened-ready′ : (β : Branch A) → Maybe (Store (width β)) → Status → List Ready → List (M × Branch A) → List M × Onward {M} {A}
  seek-ready′ s []               βs = seek′ s βs
  seek-ready′ s (ready β ε ∷ rs) βs = opened-ready′ β (solve β ε) s rs βs
  opened-ready′ β nothing  s rs βs = seek-ready′ s rs βs
  opened-ready′ β (just σ) s rs βs = from-row′ β σ s rs βs (first-in (width β) σ)

  moved′ : (β : Branch A) → Store (width β) → Maybe (Val (width β)) → Status → List Ready → List (M × Branch A) → List M × Onward {M} {A}
  moved′ β σ nothing  s rs βs = seek-ready′ s rs βs
  moved′ β σ (just ρ) s rs βs = from-row′ β σ s rs βs ρ

  next′ : Marked {M} {A} → List M × Onward {M} {A}
  next′ (marked before     s rs βs) = seek-ready′ s rs βs
  next′ (marked (on β σ ρ) s rs βs) = moved′ β σ (next-in (width β) σ ρ) s rs βs

  ----------------------------------------------------------------------
  -- The two requests: what is noted, the reply, and the session behind it

  Done : Set → Set
  Done B = List M × (B × Marked {M} {A})

  also : A → Done (List A) → Done (List A)
  also x (is , xs , S) = is , x ∷ xs , S

  noted : List M → Done (List A) → Done (List A)
  noted is (js , r) = is ++ js , r

  page′   : Nat → Marked → Done (List A)
  behind′ : Nat → List M × Onward {M} {A} → Done (List A)
  page′ zero    S = [] , [] , S
  page′ (suc q) S = behind′ q (next′ S)
  behind′ q (is , gone S)   = is , [] , S
  behind′ q (is , gave x S) = noted is (also x (page′ q S))

  price-on′ : List (M × Branch A) → List M × Prices {M} {A}
  add′      : Branch A → Judged → List (M × Branch A) → List M × Prices {M} {A}
  keep′     : Ready {A} → List M × Prices {M} {A} → List M × Prices {M} {A}
  price-on′ []             = [] , prices exhausted [] []
  price-on′ ((i , β) ∷ βs) = note i (add′ β (judged f δ β) βs)
  add′ β passed   βs = price-on′ βs
  add′ β unpaid   βs = [] , prices cut [] βs
  add′ β (paid ε) βs = keep′ (ready β ε) (price-on′ βs)
  keep′ r (is , prices s rs βs) = is , prices s (r ∷ rs) βs

  settled′ : Place {A} → List (Ready {A}) → List M × Prices {M} {A} → Done Status
  settled′ p rs (is , prices s rs′ βs) = is , s , marked p s (rs ++ rs′) βs

  ask-status′ : Marked → Done Status
  ask-status′ S@(marked p cut       rs βs)       = [] , cut , S
  ask-status′ S@(marked p exhausted rs [])       = [] , exhausted , S
  ask-status′   (marked p exhausted rs (β ∷ βs)) = settled′ p rs (price-on′ (β ∷ βs))

  answer′ : Request → Marked → Done (Reply A)
  answer′ (a-page q) S = as-these (page′ q S)
    where
    as-these : Done (List A) → Done (Reply A)
    as-these (is , xs , S′) = is , these xs , S′
  answer′ the-status S = as-status (ask-status′ S)
    where
    as-status : Done Status → Done (Reply A)
    as-status (is , s , S′) = is , it-is s , S′

  ----------------------------------------------------------------------
  -- A schedule. Each request goes to the session that the one before has left.

  data Run : Set where
    end : Marked {M} {A} → Run
    did : List M → Reply A → Run → Run

  run  : List Request → Marked → Run
  then : List Request → Done (Reply A) → Run
  run []       S = end S
  run (r ∷ rs) S = then rs (answer′ r S)
  then rs (is , a , S) = did is a (run rs S)

module _ {M A : Set} {f : Nat} {δ : Decisions} where

  all-notes : Run {M} {A} f δ → List M
  all-notes (end S)      = []
  all-notes (did is a r) = is ++ all-notes r

  all-replies : Run {M} {A} f δ → List (Reply A)
  all-replies (end S)      = []
  all-replies (did is a r) = a ∷ all-replies r

  left : Run {M} {A} f δ → Marked {M} {A}
  left (end S)      = S
  left (did is a r) = left r

------------------------------------------------------------------------
-- The marks of a plan are the numbers of its blocks, from the left.

number-from : {B : Set} → Nat → List B → List (Nat × B)
number-from n []       = []
number-from n (β ∷ βs) = (n , β) ∷ number-from (suc n) βs

open-marked : {A : Set} → Plan A → Marked {Nat} {A}
open-marked p = marked before exhausted [] (number-from 0 (branches p))
