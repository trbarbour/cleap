{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA33F, closed cases with numbers written by hand: a family where solves are saved, the six
-- blocks for which CA32R's wrong order of questions falls behind, a family where dropping ends with
-- a larger limit, and a wrong count of what is still promised.

module CA33F.Controls where

open import Kics.Base
open import Agda.Builtin.Nat using (_-_)
open import CA13H.Language using (Var ; _is_ ; _≐_ ; _≢_)
open import CA27F.Union using (Block ; block ; joint ; tuples)
open import CA29D.Controls using (by-table)
open import CA29D.Forest using (Family)
open import CA30E.Grow using (each)
open import CA30R.Ledger
open import CA31D.Two using (Near)
open import CA31P.Hints using (Hints)
open import CA31R.Tight using (upper-first)
open import CA32D.Many using (Choice ; Shared ; all-earlier ; if-gaining ; kept ; lows ; gain)
open import CA32R.Combined using (module Combined)
open import CA32R.Controls using (between-rounds ; no-zeros ; in-order)
open import CA33F.Rest using (at-rest)
open import CA33F.Right using (after-answers)
open import CA33F.Tail

private variable
  j n : Nat

-- So many solves at once: the best limits, what is left, and whether the ledger is at rest
module Run (as : Family (Block j) n) (which : Choice n) (solves : Nat) where
  private
    N = each tuples as

  before : Limits × Nat
  before = by (C.resume solves (C.start no-zeros))
    where
    module C = Combined which joint tuples as N upper-first between-rounds
    by : C.Client × Nat → Limits × Nat
    by (c , left) = C.best c , left

  now-with : (group : Nat) → (Limits × Nat) × Bool
  now-with group = by (C.resume solves (C.start no-zeros))
    where
    module C = Dropping which group joint tuples as N upper-first between-rounds
    by : C.Client × Nat → (Limits × Nat) × Bool
    by (c , left) = (C.best c , left) , at-rest which N (ledger (C.ledger-of c))

------------------------------------------------------------------------
-- 1. Five blocks of four bits. There are 20 pairs and triples. CA32R's client solves them all. With a
-- look before each triple two of them are dropped, and with a look before every fourth none.

private
  p q r s : Var 4
  p = inl tt
  q = inr (inl tt)
  r = inr (inr (inl tt))
  s = inr (inr (inr (inl tt)))

  four : _ → Block 4
  four cs = block 4 ((((tt , s) , r) , q) , p) cs

saving : Family (Block 4) 5
saving = ((((tt , four (q is true ∷ [])) , four (p is false ∷ [])) , four (s ≐ p ∷ [])) , four (r ≐ q ∷ q ≐ s ∷ [])) , four (s is true ∷ s ≐ r ∷ [])

two-saved : (by-table saving ≡ 15) × ((Run.before saving all-earlier 20 ≡ (from-to 13 15 , 0)) ×
            ((Run.now-with saving all-earlier 20 0 ≡ ((from-to 13 15 , 2) , true)) × (Run.now-with saving all-earlier 20 3 ≡ ((from-to 13 15 , 0) , true))))
two-saved = refl , refl , refl , refl

-- A solve less than it needs: done is not yet at rest.
not-yet : Run.now-with saving all-earlier 17 0 ≡ ((from-to 13 15 , 0) , false)
not-yet = refl

------------------------------------------------------------------------
-- 2. CA32R's six blocks. CA31R's questions come first here too, so it isn't behind after 31 solves. In the
-- end one of 35 triples is dropped.

six-blocks : (Run.now-with in-order if-gaining 31 0 ≡ ((from-to 14 15 , 0) , false)) ×
             ((Run.before in-order if-gaining 35 ≡ (from-to 14 15 , 0)) × (Run.now-with in-order if-gaining 35 0 ≡ ((from-to 14 15 , 1) , true)))
six-blocks = refl , refl , refl

------------------------------------------------------------------------
-- 3. Where dropping costs something. Only with all earlier blocks two ledgers at rest agree. With those
-- that gain, the triples that were dropped would have changed which blocks are chosen later.

private
  a b c d e : Var 5
  a = inl tt
  b = inr (inl tt)
  c = inr (inr (inl tt))
  d = inr (inr (inr (inl tt)))
  e = inr (inr (inr (inr (inl tt))))

  five : _ → Block 5
  five cs = block 5 (((((tt , e) , d) , c) , b) , a) cs

larger-end : Family (Block 5) 6
larger-end = (((((tt , five (d ≐ b ∷ a is false ∷ [])) , five (c is true ∷ e is false ∷ [])) , five (e ≢ d ∷ e is false ∷ [])) , five (d is true ∷ []))
             , five (c is false ∷ e ≐ a ∷ [])) , five (c ≢ a ∷ b ≢ c ∷ [])

one-larger : (by-table larger-end ≡ 27) × ((Run.before larger-end if-gaining 35 ≡ (from-to 26 27 , 9)) × ((Run.now-with larger-end if-gaining 35 0 ≡ ((from-to 26 28 , 12) , true)) ×
             ((Run.before larger-end all-earlier 35 ≡ (from-to 26 28 , 9)) × (Run.now-with larger-end all-earlier 35 0 ≡ ((from-to 26 28 , 12) , true)))))
one-larger = refl , refl , refl , refl , refl

------------------------------------------------------------------------
-- 4. A wrong count. Three earlier members have 2 of X each, and of each two together 1 is certain, and
-- that is also so. So the choice gives 3. Beyond the discount 1 it promises 2, and two answers don't change that. Who
-- takes off whole answers, and not what is more than certain, has nothing left, and drops a choice that gives 3.

one-each two-each : Shared 1
one-each _ _ = 1
two-each _ _ = 2

three : List (Near 1)
three = (inl tt , cell 2 9 []) ∷ (inl tt , cell 2 9 []) ∷ (inl tt , cell 2 9 []) ∷ []

first-two : List Bool
first-two = true ∷ true ∷ false ∷ []

-- What is certain is forgotten.
forgotten : List (Both 1) → List (Both 1)
forgotten = every (λ p → both 0 (later p) (sooner p))

beyond-one : Nat
beyond-one = (lows three - total (all-both one-each three)) - 1

right-count : (after-answers one-each beyond-one (kept first-two (all-both one-each three)) ≡ 2) × (gain one-each three ≡ 3)
right-count = refl , refl

wrong-count : after-answers one-each beyond-one (kept first-two (forgotten (all-both one-each three))) ≡ 0
wrong-count = refl

-- With answers that are more than certain nothing is left, and rightly so: the choice gives 0.
rightly-dropped : (after-answers two-each beyond-one (kept first-two (all-both one-each three)) ≡ 0) × (gain two-each three ≡ 0)
rightly-dropped = refl , refl
