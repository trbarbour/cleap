{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA30E: a plan places every member exactly once. So what doesn't depend on the order of
-- the members is the same for each plan. These are the sum of all members, the sum of all
-- pairs if a pair weighs the same in both directions, and everything said of "some member".
module CA30E.Orders where

open import Kics.Base
open import Kics.Bag using (sym ; trans ; cong)
open import CA13D.Arithmetic using (arrange ; # ; _⊕_ ; +-zero ; +-comm)
open import CA13H.Language using (Var)
open import CA29D.Forest using (Family ; at ; module Sums)
open import CA30E.Grow using (each ; everyone)
open import CA30E.Plan

private variable
  m n : Nat
  X Y : Set

------------------------------------------------------------------------
-- 1. Where a member was before the step

others : (k : Nat) → Var (suc k) → Var k → Var (suc k)
others k       (inl _) j       = inr j
others (suc k) (inr r) (inl _) = inl tt
others (suc k) (inr r) (inr j) = inr (others k r j)

was : (k : Nat) → Var (suc k) → Place (suc m) k → Place m (suc k)
was k r (inl (inl _)) = inr r
was k r (inl (inr i)) = inl i
was k r (inr j)       = inr (others k r j)

private
  part-self : (k : Nat) (r : Var (suc k)) → part k r r ≡ inl tt
  part-self k       (inl _) = refl
  part-self (suc k) (inr r) = cong one-more-other (part-self k r)

  part-others : (k : Nat) (r : Var (suc k)) (j : Var k) → part k r (others k r j) ≡ inr j
  part-others (suc k) (inl _) j       = refl
  part-others (suc k) (inr r) (inl _) = refl
  part-others (suc k) (inr r) (inr j) = cong one-more-other (part-others k r j)

  higher : {k : Nat} → Place m k → Place m (suc k)
  higher (inl i) = inl i
  higher (inr j) = inr (inr j)

  was-higher : (k : Nat) (r : Var (suc k)) (x : ⊤ ⊎ Var k) → was {m} (suc k) (inr r) (placed (one-more-other x)) ≡ higher (was k r (placed x))
  was-higher k r (inl _) = refl
  was-higher k r (inr j) = refl

was-moved : (k : Nat) (r : Var (suc k)) (l : Place m (suc k)) → was k r (moved k r l) ≡ l
was-moved k       r       (inl i)       = refl
was-moved k       (inl _) (inr (inl _)) = refl
was-moved k       (inl _) (inr (inr j)) = refl
was-moved (suc k) (inr r) (inr (inl _)) = refl
was-moved (suc k) (inr r) (inr (inr j)) = trans (was-higher k r (part k r j)) (cong higher (was-moved k r (inr j)))

moved-was : (k : Nat) (r : Var (suc k)) (l : Place (suc m) k) → moved k r (was k r l) ≡ l
moved-was k r (inl (inl _)) = cong placed (part-self k r)
moved-was k r (inl (inr i)) = refl
moved-was k r (inr j)       = cong placed (part-others k r j)

origin : (k : Nat) → Plan m k → Var (m ⊹ k) → Place m k
origin zero    P             v = inl v
origin (suc k) ((r , _) , P) v = was k r (origin k P v)

origin-final : (k : Nat) (P : Plan m k) (l : Place m k) → origin k P (final k P l) ≡ l
origin-final zero    P             (inl i) = refl
origin-final (suc k) ((r , _) , P) l       = trans (cong (was k r) (origin-final k P (moved k r l))) (was-moved k r l)

final-origin : (k : Nat) (P : Plan m k) (v : Var (m ⊹ k)) → final k P (origin k P v) ≡ v
final-origin zero    P             v = refl
final-origin (suc k) ((r , _) , P) v = trans (cong (final k P) (moved-was k r (origin k P v))) (final-origin k P v)

------------------------------------------------------------------------
-- 2. The member at each place

member : {k : Nat} → Family X m → Family X k → Place m k → X
member ps rs (inl i) = at ps i
member ps rs (inr j) = at rs j

at-others : (k : Nat) (rs : Family X (suc k)) (r : Var (suc k)) (j : Var k) → at (without rs r) j ≡ at rs (others k r j)
at-others (suc k) (rs , x) (inl _) j       = refl
at-others (suc k) (rs , x) (inr r) (inl _) = refl
at-others (suc k) (rs , x) (inr r) (inr j) = at-others k rs r j

member-was : (k : Nat) (ps : Family X m) (rs : Family X (suc k)) (r : Var (suc k)) (l : Place (suc m) k) → member {m = suc m} (ps , at rs r) (without rs r) l ≡ member ps rs (was k r l)
member-was k ps rs r (inl (inl _)) = refl
member-was k ps rs r (inl (inr i)) = refl
member-was k ps rs r (inr j)       = at-others k rs r j

at-ordered : (k : Nat) (P : Plan m k) (ps : Family X m) (rs : Family X k) (v : Var (m ⊹ k)) → at (ordered k P ps rs) v ≡ member ps rs (origin k P v)
at-ordered zero    P             ps rs v = refl
at-ordered (suc k) ((r , _) , P) ps rs v = trans (at-ordered k P (ps , at rs r) (without rs r) v) (member-was k ps rs r (origin k P v))

at-each : (f : X → Y) (xs : Family X n) (i : Var n) → at (each f xs) i ≡ f (at xs i)
at-each {n = suc n} f (xs , x) (inl _) = refl
at-each {n = suc n} f (xs , x) (inr i) = at-each f xs i

at-everyone : (n : Nat) (i : Var n) → at (everyone n) i ≡ i
at-everyone (suc n) (inl _) = refl
at-everyone (suc n) (inr i) = trans (at-each inr (everyone n) i) (cong inr (at-everyone n i))

-- The name, in the order given, of the member with this number in the plan
name : Plan 0 n → Var (0 ⊹ n) → Var n
name {n} P v = at (in-order P (everyone n)) v

private
  only : Place 0 n → Var n
  only (inr j) = j

  back : (l : Place 0 n) → inr (only l) ≡ l
  back (inr j) = refl

  only-member : (xs : Family X n) (l : Place 0 n) → member {m = 0} tt xs l ≡ at xs (only l)
  only-member xs (inr j) = refl

  name-is : (P : Plan 0 n) (v : Var (0 ⊹ n)) → name P v ≡ only (origin n P v)
  name-is {n} P v = trans (at-ordered n P tt (everyone n) v) (trans (only-member (everyone n) (origin n P v)) (at-everyone n (only (origin n P v))))

at-in-order : (P : Plan 0 n) (xs : Family X n) (v : Var (0 ⊹ n)) → at (in-order P xs) v ≡ at xs (name P v)
at-in-order {n} P xs v = trans (at-ordered n P tt xs v) (trans (only-member xs (origin n P v)) (cong (at xs) (sym (name-is P v))))

-- Every member has one number, and every number one member.
name-position : (P : Plan 0 n) (i : Var n) → name P (position P i) ≡ i
name-position {n} P i = trans (name-is P (position P i)) (cong only (origin-final n P (inr i)))

position-name : (P : Plan 0 n) (v : Var (0 ⊹ n)) → position P (name P v) ≡ v
position-name {n} P v = trans (cong (λ i → final n P (inr i)) (name-is P v)) (trans (cong (final n P) (back (origin n P v))) (final-origin n P v))

------------------------------------------------------------------------
-- 3. The sums

module _ (meet : X → X → X) (number : X → Nat) where
  open Sums meet number

  singles-without : (k : Nat) (rs : Family X (suc k)) (r : Var (suc k)) → singles rs ≡ singles (without rs r) + number (at rs r)
  singles-without k       (rs , x) (inl _) = refl
  singles-without (suc k) (rs , x) (inr r) = trans (cong (_+ number x) (singles-without k rs r))
    (arrange (singles (without rs r) ∷ number (at rs r) ∷ number x ∷ []) ((# 0 ⊕ # 1) ⊕ # 2) ((# 0 ⊕ # 2) ⊕ # 1) refl)

  singles-ordered : (k : Nat) (P : Plan m k) (ps : Family X m) (rs : Family X k) → singles (ordered k P ps rs) ≡ singles ps + singles rs
  singles-ordered zero    P             ps rs = sym (+-zero (singles ps))
  singles-ordered (suc k) ((r , _) , P) ps rs = trans (singles-ordered k P (ps , at rs r) (without rs r))
    (trans (arrange (singles ps ∷ number (at rs r) ∷ singles (without rs r) ∷ []) ((# 0 ⊕ # 1) ⊕ # 2) (# 0 ⊕ (# 2 ⊕ # 1)) refl) (cong (singles ps +_) (sym (singles-without k rs r))))

  singles-in-order : (P : Plan 0 n) (xs : Family X n) → singles (in-order P xs) ≡ singles xs
  singles-in-order {n} P xs = singles-ordered n P tt xs

  module _ (symmetric : (x y : X) → number (meet x y) ≡ number (meet y x)) where
    private
      -- What the members not placed share with the placed ones
      crossing : {k : Nat} → Family X m → Family X k → Nat
      crossing {k = zero}  ps _        = 0
      crossing {k = suc k} ps (rs , x) = crossing ps rs + with-each ps x

      each-without : (k : Nat) (rs : Family X (suc k)) (r : Var (suc k)) (x : X) → with-each rs x ≡ with-each (without rs r) x + number (meet (at rs r) x)
      each-without k       (rs , y) (inl _) x = refl
      each-without (suc k) (rs , y) (inr r) x = trans (cong (_+ number (meet y x)) (each-without k rs r x))
        (arrange (with-each (without rs r) x ∷ number (meet (at rs r) x) ∷ number (meet y x) ∷ []) ((# 0 ⊕ # 1) ⊕ # 2) ((# 0 ⊕ # 2) ⊕ # 1) refl)

      pairs-without : (k : Nat) (rs : Family X (suc k)) (r : Var (suc k)) → pairs rs ≡ pairs (without rs r) + with-each (without rs r) (at rs r)
      pairs-without k       (rs , x) (inl _) = refl
      pairs-without (suc k) (rs , x) (inr r) = trans (cong (λ s → s + with-each rs x) (pairs-without k rs r)) (trans (cong (pairs (without rs r) + with-each (without rs r) y +_) (trans (each-without k rs r x) (cong (with-each (without rs r) x +_) (symmetric y x))))
        (arrange (pairs (without rs r) ∷ with-each (without rs r) y ∷ with-each (without rs r) x ∷ number (meet x y) ∷ []) ((# 0 ⊕ # 1) ⊕ (# 2 ⊕ # 3)) ((# 0 ⊕ # 2) ⊕ (# 1 ⊕ # 3)) refl))
        where y = at rs r

      crossing-without : (k : Nat) (ps : Family X m) (rs : Family X (suc k)) (r : Var (suc k)) → crossing ps rs ≡ crossing ps (without rs r) + with-each ps (at rs r)
      crossing-without k       ps (rs , x) (inl _) = refl
      crossing-without (suc k) ps (rs , x) (inr r) = trans (cong (_+ with-each ps x) (crossing-without k ps rs r))
        (arrange (crossing ps (without rs r) ∷ with-each ps (at rs r) ∷ with-each ps x ∷ []) ((# 0 ⊕ # 1) ⊕ # 2) ((# 0 ⊕ # 2) ⊕ # 1) refl)

      crossing-more : (k : Nat) (ps : Family X m) (y : X) (rs : Family X k) → crossing {m = suc m} (ps , y) rs ≡ crossing ps rs + with-each rs y
      crossing-more zero    ps y _        = refl
      crossing-more (suc k) ps y (rs , x) = trans (cong (_+ (with-each ps x + number (meet y x))) (crossing-more k ps y rs)) (trans (cong (λ s → (crossing ps rs + with-each rs y) + (with-each ps x + s)) (symmetric y x))
        (arrange (crossing ps rs ∷ with-each rs y ∷ with-each ps x ∷ number (meet x y) ∷ []) ((# 0 ⊕ # 1) ⊕ (# 2 ⊕ # 3)) ((# 0 ⊕ # 2) ⊕ (# 1 ⊕ # 3)) refl))

      none-placed : (k : Nat) (rs : Family X k) → crossing {m = 0} tt rs ≡ 0
      none-placed zero    _        = refl
      none-placed (suc k) (rs , x) = trans (+-zero (crossing {m = 0} tt rs)) (none-placed k rs)

      pairs-ordered : (k : Nat) (P : Plan m k) (ps : Family X m) (rs : Family X k) → pairs (ordered k P ps rs) ≡ (pairs ps + pairs rs) + crossing ps rs
      pairs-ordered zero    P             ps rs = sym (trans (+-zero (pairs ps + 0)) (+-zero (pairs ps)))
      pairs-ordered (suc k) ((r , _) , P) ps rs = trans (pairs-ordered k P (ps , y) rest) (trans (cong (pairs ps + with-each ps y + pairs rest +_) (crossing-more k ps y rest))
        (trans (arrange (pairs ps ∷ with-each ps y ∷ pairs rest ∷ crossing ps rest ∷ with-each rest y ∷ []) (((# 0 ⊕ # 1) ⊕ # 2) ⊕ (# 3 ⊕ # 4)) ((# 0 ⊕ (# 2 ⊕ # 4)) ⊕ (# 3 ⊕ # 1)) refl)
        (trans (cong (λ s → (pairs ps + s) + (crossing ps rest + with-each ps y)) (sym (pairs-without k rs r))) (cong (pairs ps + pairs rs +_) (sym (crossing-without k ps rs r))))))
        where
        y = at rs r
        rest = without rs r

    pairs-in-order : (P : Plan 0 n) (xs : Family X n) → pairs (in-order P xs) ≡ pairs xs
    pairs-in-order {n} P xs = trans (pairs-ordered n P tt xs) (trans (cong (pairs xs +_) (none-placed n xs)) (+-zero (pairs xs)))
