{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA34F, what computes, first part: the sum of three tuples, bit by bit and without carrying. A
-- set of tuples is called closed if it has the sum of any three of its members.
module CA34F.Third where

open import Kics.Base
open import Kics.Bag using (cong ; sym ; trans)
open import CA13H.Language using (Val)

infixr 6 _⊻_
_⊻_ : Bool → Bool → Bool
true  ⊻ true  = false
true  ⊻ false = true
false ⊻ b     = b

sum : (j : Nat) → Val j → Val j → Val j → Val j
sum zero    _       _       _       = tt
sum (suc j) (u , a) (v , b) (w , c) = sum j u v w , (a ⊻ (b ⊻ c))

Closed : (j : Nat) → (Val j → Set) → Set
Closed j P = (u v w : Val j) → P u → P v → P w → P (sum j u v w)

private
  pair : {j : Nat} {v v′ : Val j} {b b′ : Bool} → v ≡ v′ → b ≡ b′ → _≡_ {A = Val (suc j)} (v , b) (v′ , b′)
  pair refl refl = refl

  twice : (a b c : Bool) → a ⊻ (b ⊻ (a ⊻ (b ⊻ c))) ≡ c
  twice true  true  true  = refl
  twice true  true  false = refl
  twice true  false true  = refl
  twice true  false false = refl
  twice false true  true  = refl
  twice false true  false = refl
  twice false false c     = refl

  undo : (o a b : Bool) → o ⊻ ((o ⊻ (a ⊻ b)) ⊻ b) ≡ a
  undo true  true  true  = refl
  undo true  true  false = refl
  undo true  false true  = refl
  undo true  false false = refl
  undo false true  true  = refl
  undo false true  false = refl
  undo false false true  = refl
  undo false false false = refl

  cancel : (a b s : Bool) → (a ⊻ s) ⊻ (b ⊻ s) ≡ a ⊻ b
  cancel true  true  true  = refl
  cancel true  true  false = refl
  cancel true  false true  = refl
  cancel true  false false = refl
  cancel false true  true  = refl
  cancel false true  false = refl
  cancel false false true  = refl
  cancel false false false = refl

-- The third one comes back from the sum and the other two,
back : (j : Nat) (u r v : Val j) → sum j u r (sum j u r v) ≡ v
back zero    _       _       _       = refl
back (suc j) (u , a) (r , b) (v , c) = pair (back j u r v) (twice a b c)

-- and so does the one in the middle.
middle : (j : Nat) (o u v : Val j) → sum j o (sum j o u v) v ≡ u
middle zero    _       _       _       = refl
middle (suc j) (o , a) (u , b) (v , c) = pair (middle j o u v) (undo a b c)

-- Two that differ as two others do move each tuple to the same place.
alike : (j : Nat) (o u w r p : Val j) → sum j o (sum j u r p) (sum j w r p) ≡ sum j o u w
alike zero    _       _       _       _       _       = refl
alike (suc j) (o , a) (u , b) (w , c) (r , d) (p , e) = pair (alike j o u w r p) (cong (a ⊻_) (cancel b c (d ⊻ e)))
