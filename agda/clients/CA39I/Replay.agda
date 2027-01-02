{-# OPTIONS --safe --cubical-compatible #-}

module CA39I.Replay where

open import Kics.Base
open import Kics.Bag using (cong)
open import Agda.Builtin.Char using (Char; primCharToNat)
open import CA11F.Machine using (length)
open import CA22B.Text using (itself; same-number; both-true)
open import CA36I.Layouts using (Layout)
open import CA36I.Envelope using (Row-queries; seal)
open import CA37J.Owner using (Held; holding; Command)
open import CA37T.Owner
open import CA38J.Lines using (Said; printed-all; same-chars)
open import CA38J.LinesRight using (codes)
open import CA38T.Recorded using (says)

-- Recorded independently of the possibly damaged display. A stop
-- records the number of complete lines and the restart cursor.
data End : Set where
  complete : End
  interrupted : Nat → Nat → End

data Plan : Set where
  start : Plan
  issue : Plan → Release → Command → End → Plan

prefix : Nat → List Said → List Said
prefix zero ss = []
prefix (suc k) [] = []
prefix (suc k) (s ∷ ss) = s ∷ prefix k ss

takes : (xs ys : List Said) → prefix (length xs) (xs ++ ys) ≡ xs
takes [] ys = refl
takes (x ∷ xs) ys = cong (x ∷_) (takes xs ys)

-- The accumulator is the owner and the complete lines since the checkpoint.
State = Held × List Said

module _ (R : Row-queries) (q : Row-queries.Query R) (first : Nat) (old l : Layout) where
  apply : State → Done R q first old → End → State
  apply (h , ss) d complete = held-after R q first old h d , ss ++ says R q first old d
  apply (h , ss) d (interrupted k n) =
    holding (seal l (place R q first old n)) n , ss ++ prefix k (says R q first old d)

  step : State → Release → Command → End → State
  step s v c = apply s (perform R q first old (fst s) v c)

  run : Held → Plan → State
  run h start = h , []
  run h (issue p v c e) = step (run h p) v c e

  check : Held → Plan → List Char → Bool
  check h p = same-chars (printed-all l (snd (run h p)))

matches : (xs ys : List Char) → same-chars xs ys ≡ true → codes xs ≡ codes ys
matches [] [] e = refl
matches (x ∷ xs) (y ∷ ys) e = let a , b = both-true e in
  join _ _ _ _ (same-number (primCharToNat x) (primCharToNat y) a) (matches xs ys b)
  where
  join : (m n : Nat) (ms ns : List Nat) → m ≡ n → ms ≡ ns → m ∷ ms ≡ n ∷ ns
  join m .m ms .ms refl refl = refl

exact : (xs : List Char) → same-chars xs xs ≡ true
exact [] = refl
exact (x ∷ xs) rewrite itself (primCharToNat x) = exact xs
