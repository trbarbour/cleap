{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA33E, closed cases with numbers written by hand: one number that isn't 0, one that is 0, the
-- two families that pairs and triples can't tell apart, a ledger that isn't complete, and a wrong order
-- of the subtractions.
module CA33E.Controls where

open import Kics.Base
open import Agda.Builtin.Nat using (_-_)
open import CA13H.Language using (Var ; Problem ; _is_ ; _≐_)
open import CA27F.Union using (Block ; block ; joint ; tuples)
open import CA29D.Controls using (by-table)
open import CA29D.Forest using (Family)
open import CA30E.Grow using (each)
open import CA30R.Ledger
open import CA30R.Spend using (Question ; triple)
open import CA31D.Controls using (even-sum ; odd-sum)
open import CA31R.Tight using (three-first)
open import CA32P.Escape as Before using (Outcome ; around ; left ; stored ; answer ; six-pairs ; four-triples ; p₂ ; p₃ ; p₄)
open import CA33E.Client
open import CA33E.Interval
open import CA33E.Tight using (Regions ; counted ; regions)

private variable
  j : Nat

ends : Outcome 4 → Limits × (Nat × Nat)
ends o = around o , left o , Outcome.spare o

-- With ten solves for CA31R's client and so many questions for all four: CA32P's way out, and the new one
before after : Nat → Family (Block j) 4 → Limits × (Nat × Nat)
before spare as = ends (Before.Blocks.after-parts three-first nothing (10 ∷ []) 0 spare as)
after  spare as = ends (Blocks.after-parts three-first nothing (10 ∷ []) 0 spare as)

-- What a ledger says in which the answers to these questions are
read-with : List (Question 4) → Family (Block j) 4 → Told
read-with qs as = read (each tuples as) (all qs (fresh (each tuples as)))
  where
  all : List (Question 4) → Ledger 4 → Ledger 4
  all []       t = t
  all (q ∷ qs) t = all qs (stored t q (answer joint tuples as q))

-- The most that all four can share, if it is told
most-of : Told → Maybe Nat
most-of (needs _ _) = nothing
most-of (tells k _) = just (highest k)

-- All ten but the last one
nine : List (Question 4)
nine = but-one (six-pairs ++ four-triples)
  where
  but-one : List (Question 4) → List (Question 4)
  but-one []           = []
  but-one (q ∷ [])     = []
  but-one (q ∷ r ∷ rs) = q ∷ but-one (r ∷ rs)

------------------------------------------------------------------------
-- 1. One number, and it isn't 0. Four planes of 4 points each, and each two share 2. The second and
-- the fourth one share 2 points: the first one has 1 of these, and the third one has both. So 1 is in
-- all four. More can't be, since the first three share only 1.

private
  a b c : Var 3
  a = inr (inr (inl tt))
  b = inr (inl tt)
  c = inl tt

  three : Problem 3 → Block 3
  three = block 3 (((tt , a) , b) , c)

forced-one : Family (Block 3) 4
forced-one = (((tt , three (b ≐ c ∷ [])) , three (a ≐ b ∷ [])) , three (b is true ∷ [])) , three (a is true ∷ [])

-- CA32P asks for all four together here. The new way out gives the question back, and needs none.
saved : (by-table forced-one ≡ 8) × ((read-with (six-pairs ++ four-triples) forced-one ≡ tells (from-to 1 1) (from-to 8 8))
      × ((before 1 forced-one ≡ (from-to 8 8 , 0 , 0)) × ((after 1 forced-one ≡ (from-to 8 8 , 0 , 1)) × (after 0 forced-one ≡ (from-to 8 8 , 0 , 0)))))
saved = refl , refl , refl , refl , refl

------------------------------------------------------------------------
-- 2. One number, it is 0, and no triple is empty: one tuple for each three of four sets. Each set has 3,
-- and they are used up by its three triples. Four blocks can't be like this (REPORT-CA33E.md).

each-three : Regions
each-three = record { w = 0 ; x = 0 ; y = 0 ; z = 0 ; wx = 0 ; wy = 0 ; wz = 0 ; xy = 0 ; xz = 0 ; yz = 0 ; wxy = 1 ; wxz = 1 ; wyz = 1 ; xyz = 1 ; all = 0 }

forced-none : (counted each-three ≡ proper 3 3 3 3 2 2 2 2 2 2 1 1 1 1) × ((four-limits (counted each-three) ≡ from-to 0 0) × (union-limits (counted each-three) ≡ from-to 4 4))
forced-none = refl , refl , refl

-- The subtraction before the addition cuts off at 0, and then the member says 3 and not 0.
cut-off : ((3 - 6) + 3 ≡ 3) × ((3 + 3) - 6 ≡ 0)
cut-off = refl , refl

------------------------------------------------------------------------
-- 3. The families with 7 and 8 tuples have the same ten numbers. Both intervals are 0 to 1, and the question
-- for all four decides.

ambiguous : (read-with (six-pairs ++ four-triples) even-sum ≡ tells (from-to 0 1) (from-to 7 8)) × (read-with (six-pairs ++ four-triples) odd-sum ≡ tells (from-to 0 1) (from-to 7 8))
ambiguous = refl , refl

asked-for : (after 1 even-sum ≡ (from-to 7 7 , 0 , 0)) × ((after 1 odd-sum ≡ (from-to 8 8 , 0 , 0)) × ((after 0 even-sum ≡ (from-to 7 8 , 0 , 0)) × (after 0 odd-sum ≡ (from-to 7 8 , 0 , 0))))
asked-for = refl , refl , refl , refl

------------------------------------------------------------------------
-- 4. A ledger that isn't complete: the last triple is named, and there are no limits yet.

one-missing : read-with nine forced-one ≡ needs (triple p₂ p₃ p₄) []
one-missing = refl

------------------------------------------------------------------------
-- 5. Sets have every number of the interval, and blocks don't. The even sums, with two more names that are
-- shown, have the numbers 16, 8 and 4, and all four can share 0 to 4. A block shows no 3 tuples.

with-two-more : Proper
with-two-more = proper 16 16 16 16 8 8 8 8 8 8 4 4 4 4

wide : (four-limits with-two-more ≡ from-to 0 4) × ((counted (regions with-two-more 3) ≡ with-two-more) × (Regions.all (regions with-two-more 3) ≡ 3))
wide = refl , refl , refl

-- Outside the interval the regions don't have these numbers.
too-many : Proper.w (counted (regions with-two-more 5)) ≡ 20
too-many = refl
