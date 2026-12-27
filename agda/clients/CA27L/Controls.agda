{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA27L, closed cases with results written by hand, and refuted claims.
module CA27L.Controls where

open import Kics.Base
open import Kics.Bag using (trans; cong)
open import Kics.Runtime using (answers; cut; exhausted)
open import CA13D.General using (size)
open import CA23N.Query using (result)
open import CA24H.Even
open import CA27L.Insert

private
  Row = Nat × Nat

-- 3 with up to four of each: nothing at 5, the two ends at 6, all at 7. The new rows go
-- between the old ones. At 8 the status alone changes.
two-ends : asks none 3 4 4 (5 ∷ 6 ∷ 7 ∷ 8 ∷ [])
         ≡ update none (insert 0 []) cut ∷ update ends (insert 0 ((3 , 0) ∷ (0 , 3) ∷ [])) cut
         ∷ update whole (insert 1 ((2 , 1) ∷ (1 , 2) ∷ [])) cut ∷ update whole (insert 0 []) exhausted ∷ []
two-ends = refl

two-ends-kept : kept [] (asks none 3 4 4 (6 ∷ 7 ∷ [])) ≡ (3 , 0) ∷ (2 , 1) ∷ (1 , 2) ∷ (0 , 3) ∷ []
two-ends-kept = refl

-- One end: at the front with enough of x only, and at the back with enough of y only
one-end : (asks none 3 4 1 (3 ∷ 4 ∷ []) ≡ update ends (insert 0 ((3 , 0) ∷ [])) cut ∷ update whole (insert 1 ((2 , 1) ∷ [])) cut ∷ [])
        × (asks none 3 1 4 (3 ∷ 4 ∷ []) ≡ update ends (insert 0 ((0 , 3) ∷ [])) cut ∷ update whole (insert 0 ((1 , 2) ∷ [])) cut ∷ [])
one-end = refl , refl

-- No interior: with the target 1 the two ends are the whole line, and with a bound of 0 the one end is.
no-interior : (asks none 1 2 2 (4 ∷ 5 ∷ []) ≡ update ends (insert 0 ((1 , 0) ∷ (0 , 1) ∷ [])) exhausted ∷ update whole (insert 1 []) exhausted ∷ [])
            × (asks none 3 3 0 (1 ∷ 2 ∷ []) ≡ update ends (insert 0 ((3 , 0) ∷ [])) cut ∷ update whole (insert 1 []) cut ∷ [])
no-interior = refl , refl

-- No end: all rows come at once.
no-end : asks none 5 3 3 (2 ∷ 3 ∷ []) ≡ update ends (insert 0 []) cut ∷ update whole (insert 0 ((3 , 2) ∷ (2 , 3) ∷ [])) cut ∷ []
no-end = refl

-- Target 0
zero-target : asks none 0 2 3 (4 ∷ 5 ∷ 6 ∷ []) ≡ update none (insert 0 []) cut ∷ update whole (insert 0 ((0 , 0) ∷ [])) exhausted ∷ update whole (insert 0 []) exhausted ∷ []
zero-target = refl

------------------------------------------------------------------------
-- 1. No list appended to the old rows gives the new ones, and none put before them.

private
  second : List Row → Nat
  second (_ ∷ (x , _) ∷ _) = x
  second _                 = 9

  apart : 0 ≡ 2 → ⊥
  apart ()

  begin : List Row → Nat
  begin ((x , _) ∷ _) = x
  begin []            = 9

  after : Nat → List Row → List Row
  after zero    vs       = vs
  after (suc n) []       = []
  after (suc n) (_ ∷ vs) = after n vs

append-only : (Σ (List Row) λ new → answers (result 3 4 4 6) ++ new ≡ answers (result 3 4 4 7)) → ⊥
append-only (new , e) = apart (cong second e)

prepend-only : (Σ (List Row) λ new → new ++ answers (result 3 4 4 6) ≡ answers (result 3 4 4 7)) → ⊥
prepend-only (new , e) = by new e
  where
  three : 3 ≡ 1 → ⊥
  three ()
  -- Of four rows the last two would be the old ones, but the third is (1,2) and not (3,0).
  by : (new : List Row) → new ++ answers (result 3 4 4 6) ≡ answers (result 3 4 4 7) → ⊥
  by []                        e = apart (cong second e)
  by (_ ∷ [])                  e = three′ (cong size e)
    where
    three′ : 3 ≡ 4 → ⊥
    three′ ()
  by (_ ∷ _ ∷ [])              e = three (cong (λ vs → begin (after 2 vs)) e)
  by (_ ∷ _ ∷ _ ∷ [])          e = five (cong size e)
    where
    five : 5 ≡ 4 → ⊥
    five ()
  by (_ ∷ _ ∷ _ ∷ _ ∷ vs) e = more (vs ++ answers (result 3 4 4 6)) refl (cong (after 4) e)
    where
    more : (ws : List Row) → vs ++ answers (result 3 4 4 6) ≡ ws → ws ≡ [] → ⊥
    more ws q r = longer vs (trans q r)
      where
      longer : (vs : List Row) → vs ++ answers (result 3 4 4 6) ≡ [] → ⊥
      longer []      ()
      longer (_ ∷ _) ()

-- Where one end only is there, appending is right.
append-right : answers (result 3 4 1 3) ++ (2 , 1) ∷ [] ≡ answers (result 3 4 1 4)
append-right = refl

-- 2. A list of the right length isn't a slice. Two rows from elsewhere pass the count, and the
-- insertion keeps them. `recognise` goes through them and refuses.
from-elsewhere : List Row
from-elsewhere = (2 , 1) ∷ (1 , 2) ∷ []

count-is-no-check : (size from-elsewhere ≡ size (answers (result 3 4 4 6)))
                  × ((apply (edit ends whole 3 4 4) from-elsewhere ≡ (2 , 1) ∷ (2 , 1) ∷ (1 , 2) ∷ (1 , 2) ∷ [])
                  × ((recognise 3 4 4 from-elsewhere ≡ nothing) × (recognise 3 4 4 ((3 , 0) ∷ (0 , 3) ∷ []) ≡ just ends)))
count-is-no-check = refl , refl , refl , refl
