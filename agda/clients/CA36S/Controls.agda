{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA36S, closed cases with numbers written by hand. Five blocks on five bits. Two lie on one side and three on the other, and only
-- solves tell so. In the first family no block is on both sides, and in the second one the oldest block is a bridge. Then what single answers do to
-- parts of a small ledger. Members are written as their places, the oldest one as 0.
module CA36S.Controls where

open import Kics.Base
open import CA13H.Language using (Var ; Atom ; _is_ ; _≐_ ; _≢_)
open import CA27F.Union using (Block ; block ; joint ; tuples)
open import CA29D.Controls using (by-table)
open import CA29D.Forest using (Family)
open import CA30E.Grow using (each)
open import CA30R.Ledger using (Limits ; from-to ; Ledger ; fresh ; pair-solved)
open import CA30R.Spend using (pair)
open import CA31R.Tight using (upper-first)
open import CA33F.Tail using (every)
open import CA32D.Many using (if-gaining)
open import CA36H.Carried using (glance)
open import CA36S.Client
open import CA36S.Joined
open import CA36S.Kept

private variable
  j n : Nat

private
  place-of : Var n → Nat
  place-of {suc zero}    _       = 0
  place-of {suc (suc n)} (inl _) = suc n
  place-of {suc (suc n)} (inr x) = place-of x

places : List (Var n) → List Nat
places []           = []
places (i ∷ others) = place-of i ∷ places others

told : List (Part n) → List (List Nat × Tally)
told []               = []
told (held ms k ∷ ps) = (places ms , k) ∷ told ps

record Seen : Set where
  constructor seen
  field
    own by-region : Limits
    left         : Nat
    parts        : List (List Nat × Tally)

-- The client looks at its own limits after each solve. No pair is tested by position.
module With (as : Family (Block j) n) where
  family = as
  open Joining if-gaining 0 joint tuples as (each tuples as) upper-first (just 0) public

  gone : (budget : Nat) (credit : List Nat) → Seen
  gone b credit = view (watch-all credit (begin-watched [] b , 0))
    where
    view : Watched × Nat → Seen
    view (w , left) = seen (limits (its-state w)) (part-limits w) left (told (its-parts w))

  -- The same with CA36H's test, and a look after each part of the credit
  with-both : (budget : Nat) (credit : List Nat) → Limits
  with-both b credit = joined-limits (grants (every (λ a → a , glance) credit) (begin-joined [] b))

module Five where
  x y z u v : Var 5
  x = inr (inr (inr (inr (inl tt))))
  y = inr (inr (inr (inl tt)))
  z = inr (inr (inl tt))
  u = inr (inl tt)
  v = inl tt

  one-of : List (Atom 5) → Block 5
  one-of cs = block 5 (((((tt , x) , y) , z) , u) , v) cs

  here there : List (Atom 5) → Block 5
  here  cs = one-of (u ≐ v ∷ cs)
  there cs = one-of (u ≢ v ∷ cs)
open Five

------------------------------------------------------------------------
-- 1. A pair turns out to be empty, and the only part is cut

module Four = With ((((tt , there (y is false ∷ [])) , there (x ≢ y ∷ z is false ∷ [])) , here (x is false ∷ [])) , here (y ≐ x ∷ x is true ∷ []))

-- After one solve the pair of the places 1 and 2 is open, and all are one part. The next solve finds it empty.
four-before : Four.gone 0 (2 ∷ []) ≡ seen (from-to 12 24) (from-to 12 24) 0 ((3 ∷ 2 ∷ 1 ∷ 0 ∷ [] , 1 , from-to 12 24) ∷ [])
four-before = refl

four-cut : Four.gone 0 (3 ∷ []) ≡ seen (from-to 12 24) (from-to 16 24) 0 ((3 ∷ 1 ∷ 0 ∷ [] , 1 , from-to 8 16) ∷ (2 ∷ [] , 1 , from-to 8 8) ∷ [])
four-cut = refl

four-both : (Four.with-both 0 (2 ∷ []) ≡ from-to 12 24) × (Four.with-both 0 (2 ∷ 1 ∷ []) ≡ from-to 16 24)
four-both = refl , refl

-- The next answer is about 1 and 3. The part of 2 stays, and the other one is only looked at again.
four-next : Four.gone 0 (5 ∷ []) ≡ seen (from-to 20 24) (from-to 20 24) 0 ((3 ∷ [] , 1 , from-to 4 4) ∷ (1 ∷ 0 ∷ [] , 1 , from-to 8 12) ∷ (2 ∷ [] , 1 , from-to 8 8) ∷ [])
four-next = refl

------------------------------------------------------------------------
-- 2. The last pair decides

module Two = With (((((tt , here (z is true ∷ [])) , there (y is false ∷ [])) , there (x ≢ y ∷ z is false ∷ [])) , here (x is false ∷ [])) , here (y ≐ x ∷ x is true ∷ []))

-- One open pair holds both sides together for nine solves. The tenth one cuts them.
late-before : Two.gone 0 (9 ∷ []) ≡ seen (from-to 20 24) (from-to 20 24) 0 ((4 ∷ 3 ∷ 2 ∷ 1 ∷ 0 ∷ [] , 1 , from-to 20 24) ∷ [])
late-before = refl

late-cut : Two.gone 0 (10 ∷ []) ≡ seen (from-to 24 24) (from-to 24 24) 0 ((4 ∷ 3 ∷ 0 ∷ [] , 1 , from-to 14 14) ∷ (2 ∷ 1 ∷ [] , 1 , from-to 10 10) ∷ [])
late-cut = refl

there-are : by-table Two.family ≡ 24
there-are = refl

-- The same credit in parts
in-three : Two.gone 0 (4 ∷ 3 ∷ 3 ∷ []) ≡ Two.gone 0 (10 ∷ [])
in-three = refl

late-both : (Two.with-both 0 (4 ∷ 5 ∷ []) ≡ from-to 20 24) × (Two.with-both 0 (4 ∷ 5 ∷ 1 ∷ []) ≡ from-to 24 24)
late-both = refl , refl

module Bridged = With (((((tt , one-of (z is true ∷ x is false ∷ [])) , there (y is false ∷ [])) , there (x ≢ y ∷ z is false ∷ [])) , here (x is false ∷ [])) , here (y ≐ x ∷ x is true ∷ []))

-- Here the oldest block is on both sides. So they stay together to the end, and only place 4 leaves.
bridge : Bridged.gone 9 (99 ∷ []) ≡ seen (from-to 24 24) (from-to 24 24) 89 ((4 ∷ [] , 1 , from-to 4 4) ∷ (3 ∷ 2 ∷ 1 ∷ 0 ∷ [] , 1 , from-to 20 20) ∷ [])
bridge = refl

------------------------------------------------------------------------
-- 3. One answer. The places 2 and 3 are apart from 0 and 1. The part of 0 and 1 has a number that can't be right, so one sees whether it was read again.

a b c d : Var 4
a = inr (inr (inr (inl tt)))
b = inr (inr (inl tt))
c = inr (inl tt)
d = inl tt

two-sides : Ledger 4
two-sides = pair-solved (pair-solved (pair-solved (pair-solved (fresh ((((tt , 9) , 8) , 7) , 6)) a c 0) a d 0) b c 0) b d 0

sizes : Family Nat 4
sizes = (((tt , 9) , 8) , 7) , 6

marked : List (Part 4)
marked = held (d ∷ c ∷ []) (1 , from-to 7 13) ∷ held (b ∷ a ∷ []) (77 , from-to 777 777) ∷ []

fresh-reading : told (all-parts if-gaining sizes two-sides) ≡ (3 ∷ 2 ∷ [] , 1 , from-to 7 13) ∷ (1 ∷ 0 ∷ [] , 1 , from-to 9 17) ∷ []
fresh-reading = refl

after-pair : Var 4 → Var 4 → Nat → List (List Nat × Tally)
after-pair e f v = told (answered if-gaining sizes two-sides (pair-solved two-sides e f v) (pair e f) marked)

-- 2 and 3 share nothing: their part is cut, the other one isn't looked at.
only-this-part : after-pair c d 0 ≡ (3 ∷ [] , 1 , from-to 6 6) ∷ (2 ∷ [] , 1 , from-to 7 7) ∷ (1 ∷ 0 ∷ [] , 77 , from-to 777 777) ∷ []
only-this-part = refl

-- They share five.
not-cut : after-pair c d 5 ≡ (3 ∷ 2 ∷ [] , 1 , from-to 8 8) ∷ (1 ∷ 0 ∷ [] , 77 , from-to 777 777) ∷ []
not-cut = refl

-- An answer about 0 and 1 puts the number right.
the-other-part : after-pair a b 0 ≡ (3 ∷ 2 ∷ [] , 1 , from-to 7 13) ∷ (1 ∷ [] , 1 , from-to 8 8) ∷ (0 ∷ [] , 1 , from-to 9 9) ∷ []
the-other-part = refl

-- 0 and 2 were apart, and now an answer says that they share two. No client asks this. No part has both, so all parts are made again.
joined-again : after-pair a c 2 ≡ (3 ∷ 2 ∷ 1 ∷ 0 ∷ [] , 1 , from-to 14 28) ∷ []
joined-again = refl

-- Renewing the parts with this pair would do nothing.
not-enough : told (renew if-gaining sizes (pair-solved two-sides a c 2) (pair a c) marked) ≡ told marked
not-enough = refl
