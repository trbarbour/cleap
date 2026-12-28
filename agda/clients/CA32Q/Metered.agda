{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA32Q, what runs: CA32C's hunt with a credit. A unit is paid for each choice that is
-- passed, for each bit of a key that is compared in the index, and for each bit that is
-- written into the two new indexes when a key is decided. If something can't be paid, the
-- hunt is interrupted, and the credit counts as used up.
--
-- So there are two limits: the number of probes, and the credit for all of them together.
module CA32Q.Metered where

open import Agda.Builtin.Nat using (_<_; _-_)
open import Kics.Base
open import Kics.Runtime using (ID; Tree; ret; choice; fail)
open import CA15E.Assignments using (Assignment)
open import CA19G.Index using (Index; none; node; insert; first)
open import CA32C.Cost using (long)
open import CA32C.Indexed as Free using (Place; place; Come; to-path; past; Says; path; stopped; and-other)

private variable
  A : Set

-- A result with the credit that is left, or an interruption
data Within (X : Set) : Set where
  within : X → Nat → Within X
  out    : Within X

unless : {X : Set} → Bool → Within X → Within X
unless true  x = out
unless false x = x

pay : {X : Set} → Nat → Nat → (Nat → Within X) → Within X
pay price c go-on = unless (c < price) (go-on (c - price))

-- CA19G's lookup, bit by bit as far as the credit goes
look-with : ID → Index Bool → Nat → Within (Maybe Bool)
look-with []          none          c       = within nothing c
look-with []          (node xs _ _) c       = within (first xs) c
look-with (_ ∷ i)     none          c       = within nothing c
look-with (_ ∷ i)     (node _ l r)  zero    = out
look-with (false ∷ i) (node _ l r)  (suc c) = look-with i l c
look-with (true ∷ i)  (node _ l r)  (suc c) = look-with i r c

module _ (g : Assignment) where

  and-other-within : Place A → Within (Come A) → Within (Come A)
  and-other-within o (within x c) = within (and-other g o x) c
  and-other-within o out          = out

  -- As CA32C's, with the credit
  probe  : Index Bool → Tree A → Nat → Nat → Within (Come A)
  chosen : Within (Maybe Bool) → Index Bool → ID → Tree A → Tree A → Nat → Within (Come A)
  guided : Bool → Index Bool → ID → Tree A → Tree A → Nat → Nat → Within (Come A)
  probe t T              zero    c       = within (to-path t) c
  probe t (ret _)        (suc m) c       = within (past []) c
  probe t fail           (suc m) c       = within (past []) c
  probe t (choice i l r) (suc m) zero    = out
  probe t (choice i l r) (suc m) (suc c) = chosen (look-with i t c) t i l r m
  chosen out                     t i l r m = out
  chosen (within (just false) c) t i l r m = probe t l (suc m) c
  chosen (within (just true)  c) t i l r m = probe t r (suc m) c
  chosen (within nothing      c) t i l r m = pay (long i + long i) c (guided (g i) t i l r m)
  guided false t i l r m c = and-other-within (place (insert i true t) r m) (probe (insert i false t) l m c)
  guided true  t i l r m c = and-other-within (place (insert i false t) l m) (probe (insert i true t) r m c)

  hunt : Nat → List (Place A) → Nat → Says × Nat
  next : Nat → List (Place A) → Within (Come A) → Says × Nat
  hunt n       []                 c = Free.none n , c
  hunt zero    (_ ∷ _)            c = stopped , c
  hunt (suc n) (place t T p ∷ os) c = next n os (probe t T p c)
  next n os out                     = stopped , 0
  next n os (within (to-path t) c)  = path t n , c
  next n os (within (past left) c)  = hunt n (os ++ left) c
