{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA38D, why the cap is right, for any list of different rows, and so for the union of any blocks with hidden names.
--
-- * `all-rows j` has each row of j bits, and it is 2^j long. So a list in which each row is at most once isn't longer (`no-more-rows`).
-- * So the union of a family has at most 2^j tuples (`union-fits`), and capped limits are safe if they were safe before (`capped-safe`). With j = 0 there
--   is one row, and the union has at most one.
-- * `below j h` is the smaller one of h and 2^j (`is-smaller`), and every power that is made for it is 1 or at most 2h (`none-is-large`).
-- * If the lower limit is 2^j, the capped limits meet, and that is the number (`full`).
--
-- "At most once" is needed. Search results can repeat a row, and such a list can be longer: see `Controls.repeated`.
module CA38D.Universe where

open import Kics.Base
open import Kics.Bag using (sym ; trans ; cong ; subst)
open import Kics.Runtime using (_≤_)
open import CA13D.Arithmetic using (_≤ᵇ_ ; choose ; smaller ; Means ; tested ; test-true ; smaller-greatest ; smaller-fits)
open import CA13H.Language using (Val)
open import CA15C.Finite using (Once ; size)
open import CA15D.Rows using (map)
open import CA23F.Numbers using (≤-refl ; ≤-trans ; ≤-more ; ≤-plus)
open import CA23S.Lists using (no-longer)
open import CA27F.Exact using (Lists)
open import CA27F.Union using (Block ; power-of)
open import CA29D.Forest using (Family)
import CA29D.OfBlocks as D
open import CA30R.Ledger using (Limits ; lowest ; highest)
open import CA31E.Resume using (meets)
open import CA37R.PartsRight using (Inside)
open import CA38D.Cap

private variable
  A B : Set
  j n : Nat

------------------------------------------------------------------------
-- 1. The rows of j bits

all-rows : (j : Nat) → List (Val j)
all-rows zero    = tt ∷ []
all-rows (suc j) = map (_, false) (all-rows j) ++ map (_, true) (all-rows j)

private
  mapped : (f : A → B) {a : A} (xs : List A) → a ∈ xs → f a ∈ map f xs
  mapped f (x ∷ xs) (inl e) = inl (cong f e)
  mapped f (x ∷ xs) (inr m) = inr (mapped f xs m)

  on-left : {a : A} (xs ys : List A) → a ∈ xs → a ∈ (xs ++ ys)
  on-left (x ∷ xs) ys (inl e) = inl e
  on-left (x ∷ xs) ys (inr m) = inr (on-left xs ys m)

  on-right : {a : A} (xs ys : List A) → a ∈ ys → a ∈ (xs ++ ys)
  on-right []       ys m = m
  on-right (x ∷ xs) ys m = inr (on-right xs ys m)

  -- Two copies of a list, each row mapped
  both-copies : (f g : A → B) (xs ys : List A) → size (map f xs ++ map g ys) ≡ size xs + size ys
  both-copies f g []       []       = refl
  both-copies f g []       (y ∷ ys) = cong suc (both-copies f g [] ys)
  both-copies f g (x ∷ xs) ys       = cong suc (both-copies f g xs ys)

  plus : {a b c d : Nat} → a ≡ b → c ≡ d → a + c ≡ b + d
  plus refl refl = refl

each-row : (j : Nat) (v : Val j) → v ∈ all-rows j
each-row zero    tt          = inl refl
each-row (suc j) (v , false) = on-left (map (_, false) (all-rows j)) (map (_, true) (all-rows j)) (mapped (_, false) (all-rows j) (each-row j v))
each-row (suc j) (v , true)  = on-right (map (_, false) (all-rows j)) (map (_, true) (all-rows j)) (mapped (_, true) (all-rows j) (each-row j v))

how-many : (j : Nat) → size (all-rows j) ≡ power-of j
how-many zero    = refl
how-many (suc j) = trans (both-copies (_, false) (_, true) (all-rows j) (all-rows j)) (plus (how-many j) (how-many j))

no-more-rows : (vs : List (Val j)) → Once vs → size vs ≤ power-of j
no-more-rows {j} vs o = subst (size vs ≤_) (how-many j) (no-longer vs (all-rows j) o (λ v _ → each-row j v))

-- The blocks may have any hidden names and any conditions.
union-fits : (as : Family (Block j) n) (us : List (Val j)) → Lists (D.Some as) us → size us ≤ power-of j
union-fits as us (o , _) = no-more-rows us o

------------------------------------------------------------------------
-- 2. The smaller one of the two

private
  -- p, doubled k times
  times : (k p : Nat) → Nat
  times zero    p = p
  times (suc k) p = times k (p + p)

  of-two : (k a b : Nat) → times k (a + b) ≡ times k a + times k b
  of-two zero    a b = refl
  of-two (suc k) a b = trans (cong (times k) (swap a b)) (of-two k (a + a) (b + b))
    where
    open import CA13D.Arithmetic using (# ; _⊕_ ; arrange)
    swap : (a b : Nat) → (a + b) + (a + b) ≡ (a + a) + (b + b)
    swap a b = arrange (a ∷ b ∷ []) ((# 0 ⊕ # 1) ⊕ (# 0 ⊕ # 1)) ((# 0 ⊕ # 0) ⊕ (# 1 ⊕ # 1)) refl

  from-one : (k : Nat) → times k 1 ≡ power-of k
  from-one zero    = refl
  from-one (suc k) = trans (of-two k 1 1) (plus (from-one k) (from-one k))

  grows : (k p : Nat) → p ≤ times k p
  grows zero    p = ≤-refl p
  grows (suc k) p = ≤-trans p (p + p) (times k (p + p)) (≤-more p p) (grows k (p + p))

  mutual
    doubled-is : (k p h : Nat) → doubled k p h ≡ smaller h (times k p)
    doubled-is zero    p h = refl
    doubled-is (suc k) p h = either (h ≤ᵇ p) (tested h p)
      where
      either : (b : Bool) → Means h p b → unless-met b k p h ≡ smaller h (times k (p + p))
      either true  l = sym (cong (λ b → choose b h (times k (p + p))) (test-true h (times k (p + p)) (≤-trans h p (times k (p + p)) l (grows (suc k) p))))
      either false _ = doubled-is k (p + p) h

is-smaller : (j h : Nat) → below j h ≡ smaller h (power-of j)
is-smaller j h = trans (doubled-is j 1 h) (cong (smaller h) (from-one j))

no-higher : (j h : Nat) → (below j h ≤ h) × (below j h ≤ power-of j)
no-higher j h = smaller-fits h (power-of j) (below j h) (subst (below j h ≤_) (is-smaller j h) (≤-refl (below j h)))

-- Limits below the cap stay as they are.
as-it-was : (j h : Nat) → h ≤ power-of j → below j h ≡ h
as-it-was j h l = trans (is-smaller j h) (cong (λ b → choose b h (power-of j)) (test-true h (power-of j) l))

-- Every power that is made
Each : (A → Set) → List A → Set
Each P []       = ⊤
Each P (x ∷ xs) = P x × Each P xs

private
  Small : Nat → Nat → Set
  Small h p = (p ≡ 1) ⊎ (p ≤ h + h)

  small : (k p h : Nat) → Small h p → Each (Small h) (powers k p h)
  small zero    p h s = s , tt
  small (suc k) p h s = s , rest (h ≤ᵇ p) (tested h p)
    where
    up : (a : Nat) → a ≤ suc a
    up zero    = tt
    up (suc a) = up a
    rest : (b : Bool) → Means h p b → Each (Small h) (powers-unless b k p h)
    rest true  _ = tt
    rest false l = small k (p + p) h (inr (≤-plus p h p h p≤h p≤h))
      where p≤h = ≤-trans p (suc p) h (up p) l

none-is-large : (j h : Nat) → Each (λ p → (p ≡ 1) ⊎ (p ≤ h + h)) (powers j 1 h)
none-is-large j h = small j 1 h (inl refl)

------------------------------------------------------------------------
-- 3. Limits

capped-safe : (k : Limits) (u : Nat) → u ≤ power-of j → Inside k u → Inside (capped j k) u
capped-safe {j} k u f (l , h) = l , subst (u ≤_) (sym (is-smaller j (highest k))) (smaller-greatest (highest k) (power-of j) u h f)

-- A lower limit of 2^j ends the count, without any payment.
full : (k : Limits) (u : Nat) → u ≤ power-of j → Inside k u → power-of j ≤ lowest k → (meets (capped j k) ≡ true) × (u ≡ power-of j)
full {j} k u f (l , _) p = test-true (below j (highest k)) (lowest k) (≤-trans (below j (highest k)) (power-of j) (lowest k) (snd (no-higher j (highest k))) p)
                         , equal u (power-of j) f (≤-trans (power-of j) (lowest k) u p l)
  where
  equal : (a b : Nat) → a ≤ b → b ≤ a → a ≡ b
  equal zero    zero    _ _ = refl
  equal (suc a) (suc b) p q = cong suc (equal a b p q)
