{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA33R, closed cases with numbers written by hand: planes in three directions with a solve more
-- and a solve less, wrong classes, a family without classes, and one where the certificate has to ask
-- for more than CA33F's client does.

module CA33R.Controls where

open import Kics.Base
open import CA13H.Language using (_is_ ; _≐_ ; _≢_)
open import CA27F.Union using (Block ; block ; joint ; tuples)
open import CA29D.Controls using (by-table)
open import CA29D.Forest using (Family)
open import CA30E.Grow using (each)
open import CA30R.Ledger
open import CA30R.Spend using (Question ; pair)
open import CA31D.Controls using (odd-sum)
open import CA31R.Tight using (upper-first)
open import CA32D.Controls using (four-bits)
open import CA32D.Many using (if-gaining)
open import CA32R.Controls using (between-rounds ; no-zeros)
open import CA33D.Classes using (Class ; first ; second ; third)
open import CA33D.Controls using (planes ; directions ; wrong-directions ; two-and-two)
open import CA33F.Tail using (module Dropping)
open import CA33R.Certificate

private variable
  j n : Nat

-- What is said in a control: the number, or the two members that aren't apart, or how much there is to go
data Said (n : Nat) : Set where
  number  : Nat → Said n
  not-apart : Question n → Said n
  to-go   : Nat → Said n

says : Certificate n → Said n
says (counted u)      = number u
says (refused q)      = not-apart q
says (going _ _ _ ws) = to-go (suc (long ws))
  where
  long : {A : Set} → List A → Nat
  long []       = 0
  long (_ ∷ xs) = suc (long xs)

-- What the certificate claims
claimed : Said n → Maybe Nat
claimed (number u) = just u
claimed _          = nothing

-- No pair is known to be empty before the first solve. The limits and the solves that are left
module Run (as : Family (Block j) n) (parts : List Nat) where
  private
    N = each tuples as

  before : Limits × Nat
  before = by (F.add-all parts (F.start no-zeros , 0))
    where
    module F = Dropping if-gaining 0 joint tuples as N upper-first between-rounds
    by : F.Client × Nat → Limits × Nat
    by (c , left) = F.best c , left

  now-with : Family Class n → (Limits × Nat) × Said n
  now-with cs = by (C.add-all parts (C.start no-zeros , 0))
    where
    module C = Stopping if-gaining 0 joint tuples as N upper-first between-rounds cs
    by : C.Client × Nat → (Limits × Nat) × Said n
    by (c , left) = (C.best c , left) , says (C.certificate-now c)

at-once : Nat → List Nat
at-once a = a ∷ []

------------------------------------------------------------------------
-- 1. Four blocks of three bits that show all rows together. CA33F's client ends with 7 to 8 after 8 of
-- 11 solves. The certificate has the number after the same 8.

private
  three-bits : _ → Block 3
  three-bits cs = block 3 (((tt , inr (inr (inl tt))) , inr (inl tt)) , inl tt) cs

everything : Family (Block 3) 4
everything = (((tt , three-bits (inr (inl tt) is true ∷ [])) , three-bits (inr (inl tt) ≢ inl tt ∷ [])) , three-bits (inr (inr (inl tt)) ≐ inl tt ∷ [])) , three-bits (inr (inl tt) ≐ inl tt ∷ [])

its-classes : Family Class 4
its-classes = (((tt , first) , second) , third) , second

all-eight : (by-table everything ≡ 8) × ((Run.before everything (at-once 11) ≡ (from-to 7 8 , 3)) × (Run.now-with everything (at-once 11) its-classes ≡ ((from-to 8 8 , 3) , number 8)))
all-eight = refl , refl , refl

-- A solve less, and the certificate has no number. The limits are read between the rounds only. Then a solve more, in another part
last-solve : (Run.now-with everything (at-once 7) its-classes ≡ ((from-to 6 10 , 0) , to-go 1)) × (Run.now-with everything (3 ∷ 0 ∷ 4 ∷ 1 ∷ 3 ∷ []) its-classes ≡ ((from-to 8 8 , 3) , number 8))
last-solve = refl , refl

------------------------------------------------------------------------
-- 2. CA33D's planes of 4 by 4 by 4 points. Nothing is known to be empty at the start, so the 4 pairs of parallel planes
-- are solved too. With the 11 pairs and 6 triples that cross these are 21 solves. After 20 one
-- question is open, and two that come after it in the list haven't been passed.

six-planes : (Run.before planes (at-once 35) ≡ (from-to 58 58 , 14)) × ((Run.now-with planes (at-once 35) directions ≡ ((from-to 58 58 , 14) , number 58)) × (Run.now-with planes (at-once 20) directions ≡ ((from-to 52 64 , 0) , to-go 3)))
six-planes = refl , refl , refl

-- One plane in a wrong class: the pair that isn't empty is named, and no number is claimed. The limits are those of CA33F's client.
one-wrong : Run.now-with planes (at-once 35) wrong-directions ≡ ((from-to 58 58 , 14) , not-apart (pair (inr (inl tt)) (inl tt)))
one-wrong = refl

------------------------------------------------------------------------
-- 3. CA31D's family with 8 tuples has no three such classes. All solves are paid, and the limits stay apart.

no-classes : (by-table odd-sum ≡ 8) × ((Run.before odd-sum (at-once 11) ≡ (from-to 7 8 , 1)) ×
             (Run.now-with odd-sum (at-once 11) ((((tt , first) , second) , third) , first) ≡ ((from-to 7 8 , 1) , not-apart (pair (inr (inr (inr (inl tt)))) (inl tt)))))
no-classes = refl , refl , refl

-- Four bits with a tuple in all four blocks: two of the four are in one class. The sum would be 16, and the number is 15.
in-all-four : (by-table four-bits ≡ 15) × (Run.now-with four-bits (at-once 11) two-and-two ≡ ((from-to 14 16 , 1) , not-apart (pair (inr (inl tt)) (inl tt))))
in-all-four = refl , refl

------------------------------------------------------------------------
-- 4. Five blocks of four bits. CA33F's client is over after 13 of 20 solves with 8 to 9, since no triple promises anything. The
-- certificate still needs one, asks for it, and has the number.

private
  four-names : _ → Block 4
  four-names cs = block 4 ((((tt , inr (inr (inr (inl tt)))) , inr (inr (inl tt))) , inr (inl tt)) , inl tt) cs

one-lacks : Family (Block 4) 5
one-lacks = ((((tt , four-names (inl tt ≢ inr (inl tt) ∷ inl tt ≢ inr (inr (inl tt)) ∷ []))
                   , four-names (inr (inr (inl tt)) is true ∷ inr (inr (inr (inl tt))) is false ∷ []))
                   , four-names (inr (inr (inr (inl tt))) ≢ inl tt ∷ inr (inr (inl tt)) is true ∷ inr (inl tt) is true ∷ []))
                   , four-names (inl tt ≢ inr (inr (inr (inl tt))) ∷ inl tt is false ∷ inr (inr (inl tt)) ≐ inr (inl tt) ∷ []))
                   , four-names (inr (inr (inl tt)) ≐ inl tt ∷ inr (inr (inr (inl tt))) ≢ inr (inr (inl tt)) ∷ [])

asks-for-more : (by-table one-lacks ≡ 9) × ((Run.before one-lacks (at-once 20) ≡ (from-to 8 9 , 7)) ×
                (Run.now-with one-lacks (at-once 20) (((((tt , first) , second) , third) , second) , first) ≡ ((from-to 9 9 , 6) , number 9)))
asks-for-more = refl , refl , refl
