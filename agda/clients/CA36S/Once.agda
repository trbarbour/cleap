{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA36S: nothing is counted twice. After any solves, and also after a split, each member is in the parts exactly once. So the parts don't
-- overlap, none of their members is lost, and with `parts-total` (Mixed.agda) each tuple is in the sum of one part only.

module CA36S.Once where

open import Kics.Base
open import Kics.Bag using (sym ; trans ; cong)
open import CA13D.Arithmetic using (+-assoc ; +-comm)
open import CA13H.Language using (Var)
open import CA29D.Forest using (Family)
open import CA30E.Grow using (same)
open import CA30R.Ledger using (Ledger)
open import CA31P.Hints using (Hints)
open import CA31R.Tight using (Step)
open import CA32D.Many using (Choice)
open import CA36D.Split using (times ; one-if ; once-each)
open import CA36S.Client
open import CA36S.Kept
open import CA36S.Mixed
open import CA36S.Right

private variable
  n : Nat

-- How often a member is in the parts
in-parts-of : Var n → List (Part n) → Nat
in-parts-of a []              = 0
in-parts-of a (held ms _ ∷ ps) = times a ms + in-parts-of a ps

private
  swapped : (a b c : Nat) → a + (b + c) ≡ b + (a + c)
  swapped a b c = trans (sym (+-assoc a b c)) (trans (cong (_+ c) (+-comm a b)) (+-assoc b a c))

times-mixed : (a : Var n) {t : Ledger n} {xs ys zs : List (Var n)} → Mixed t xs ys zs → times a xs + times a ys ≡ times a zs
times-mixed a none                         = refl
times-mixed a (left {i} {xs} {ys} _ m)  = trans (+-assoc (one-if (same a i)) (times a xs) (times a ys)) (cong (one-if (same a i) +_) (times-mixed a m))
times-mixed a (right {i} {xs} {ys} _ m) = trans (swapped (times a xs) (one-if (same a i)) (times a ys)) (cong (one-if (same a i) +_) (times-mixed a m))

parts-count : (which : {m : Nat} → Choice m) (ns : Family Nat n) (t : Ledger n) (a : Var n) {ms : List (Var n)} {ps : List (Part n)} →
              Parts which ns t ms ps → in-parts-of a ps ≡ times a ms
parts-count which ns t a none                   = refl
parts-count which ns t a (one {xs} m _ p) = trans (cong (times a xs +_) (parts-count which ns t a p)) (times-mixed a m)

module _ (which : {m : Nat} → Choice m) (group : Nat) {X : Set} (meet : X → X → X) (number : X → Nat) (xs : Family X n) (ns : Family Nat n) (steps : List Step) (period : Maybe Nat) where
  open Watching which group meet number xs ns steps period

  -- Whatever was solved, given back or split
  each-once : (zs : Hints n) (b k : Nat) (a : Var n) → in-parts-of a (its-parts (fst (watch k (begin-watched zs b)))) ≡ 1
  each-once zs b k a = by (fst (watch k (begin-watched zs b))) (watch-well which group meet number xs ns steps period k (begin-watched zs b) (begin-well which group meet number xs ns steps period zs b))
    where
    by : (w : Watched) → Well which group meet number xs ns steps period w → in-parts-of a (its-parts w) ≡ 1
    by (watched s ps) h = trans (parts-count which ns (its-ledger s) a h) (once-each n a)
