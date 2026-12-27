{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA26K, closed cases with results written by hand, and refuted stronger claims.
module CA26K.Controls where

open import Kics.Base
open import Kics.Bag using (sym; trans; cong)
open import Kics.Runtime using (Outcome; outcome; answers; Status; status; cut; exhausted; ≤-refl)
open import CA13D.General using (size)
open import CA26K.Remember

Row : Set
Row = Nat × Nat

------------------------------------------------------------------------
-- 1. One query, one number, one grant, and two replies. 2 with two ones and one coin of two:
-- (2, 0) costs 2 and (0, 1) costs 3. After fuel 0 and after fuel 1 nothing has come.

none-yet : (answers (found 2 2 1 0) ≡ []) × (answers (found 2 2 1 1) ≡ [])
none-yet = refl , refl

one-more : (granted 2 2 1 0 0 1 ≡ outcome [] cut) × (granted 2 2 1 0 1 1 ≡ outcome ((2 , 0) ∷ []) cut)
one-more = refl , refl

-- So no rule at all can do with the query, the number and the grant.
number-and-grant : (rule : (t b c n g : Nat) → List Row)
                 → ((t b c f g : Nat) (ds : List Row) → Received t b c f ds → ds ++ rule t b c (size ds) g ≡ answers (found t b c (f + g))) → ⊥
number-and-grant rule right = differ (trans (sym (right 2 2 1 0 1 [] ([] , refl))) (right 2 2 1 1 1 [] ([] , refl)))
  where
  differ : [] ≡ (2 , 0) ∷ [] → ⊥
  differ ()

-- The same with an absolute limit
absolute : (reply 2 2 1 0 1 ≡ outcome [] cut) × ((reply 2 2 1 0 2 ≡ outcome ((2 , 0) ∷ []) cut) × (reply 2 2 1 1 3 ≡ outcome ((0 , 1) ∷ []) exhausted))
absolute = refl , (refl , refl)

------------------------------------------------------------------------
-- 2. Only the status changes. 4 with four ones and two coins: all three answers by fuel 5,
-- and the end of the search at 6.

status-only : (reply 4 4 2 3 5 ≡ outcome [] cut) × (reply 4 4 2 3 6 ≡ outcome [] exhausted)
status-only = refl , refl

-- A client that keeps only the number, and asks for grants, can't tell these either.
status-too : (granted 4 4 2 3 5 0 ≡ outcome [] cut) × (granted 4 4 2 3 6 0 ≡ outcome [] exhausted)
status-too = refl , refl

------------------------------------------------------------------------
-- 3. A reply read in part. Of the three answers under fuel 5 two were read. The next reply
-- begins with the third, under the same limit or a later one.

partly : Received 4 4 2 5 ((4 , 0) ∷ (2 , 1) ∷ [])
partly = ((0 , 2) ∷ []) , refl

rest : (reply 4 4 2 2 5 ≡ outcome ((0 , 2) ∷ []) cut) × (reply 4 4 2 2 6 ≡ outcome ((0 , 2) ∷ []) exhausted)
rest = refl , refl

-- A client that keeps the fuel and not the number would skip what it hasn't read.
fuel-alone : (next : Nat → Nat → List Row)
           → ((f limit : Nat) → (ds : List Row) → Received 4 4 2 f ds → ds ++ next f limit ≡ answers (found 4 4 2 limit)) → ⊥
fuel-alone next right = differ (count-needed 4 4 2 5 [] ((4 , 0) ∷ []) (next 5 5) (right 5 5 [] (_ , refl)) (right 5 5 ((4 , 0) ∷ []) (_ , refl)))
  where
  differ : 0 ≡ 1 → ⊥
  differ ()

------------------------------------------------------------------------
-- 4. The number doesn't show whether it is right. Two clients hold one row each, the first
-- the row that came first, the second a row that came later. No test of number, old fuel
-- and limit accepts the one and refuses the other.

lost : List Row
lost = (2 , 1) ∷ []

number-is-no-check : (check : (n f limit : Nat) → Bool)
                   → ((f limit : Nat) (ds : List Row) → Received 4 4 2 f ds → check (size ds) f limit ≡ true)
                   → ((f limit : Nat) (ds : List Row) → check (size ds) f limit ≡ true → Received 4 4 2 f ds) → ⊥
number-is-no-check check accepts sound = differ (cong first (snd (sound 5 6 lost (accepts 5 6 ((4 , 0) ∷ []) (_ , refl)))))
  where
  first : List Row → Nat
  first []            = 0
  first ((x , _) ∷ _) = x
  differ : 2 ≡ 4 → ⊥
  differ ()

-- What happens to the second client: a row twice, and the first row never
twice : lost ++ answers (reply 4 4 2 1 6) ≡ (2 , 1) ∷ (2 , 1) ∷ (0 , 2) ∷ []
twice = refl

-- The exact test, with the rows
tests : (valid 4 4 2 5 ((4 , 0) ∷ []) ≡ true) × ((valid 4 4 2 5 lost ≡ false) × (valid 4 4 2 3 ((4 , 0) ∷ (2 , 1) ∷ []) ≡ false))
tests = refl , (refl , refl)

-- A number too large for the limit does show a mistake.
too-many : Received 4 4 2 3 ((4 , 0) ∷ (2 , 1) ∷ []) → ⊥
too-many r = not-too-many 4 4 2 3 3 (≤-refl 3) _ r
