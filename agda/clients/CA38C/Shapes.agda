{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA38C: what has to go from a draw. On the chain it is always one number, or all numbers under a bound. If that must go from a draw, then the
-- bounds whose draw would be left with nothing are again one number, or all numbers under a bound (`empties-right`).
module CA38C.Shapes where

open import Agda.Builtin.Nat using (_==_; _<_)
open import Kics.Base
open import Kics.Bag using (sym; trans; cong; subst)
open import Kics.Runtime using (_≤_)
open import CA33B.Draws using (Draw; fixed; ask)
open import CA35B.Depths using (not; later)
open import CA35C.Asked using (Offers)
open import CA36C.Kept using (≤-self; offered)
open import CA37C.Depths using (By-depth; leaves; leaves-is; at-top)

data Shape : Set where
  one   : Nat → Shape                   -- this number
  under : Nat → Shape                   -- all numbers under this one. `under 0` is nothing.

hit : Shape → Nat → Bool
hit (one v)   u = u == v
hit (under k) u = u < k

-- Does everything go?
gone : Shape → Draw → Bool
gone S (fixed u) = hit S u
gone S (ask u d) = hit S u && gone S d

low : (f : By-depth) (m : Nat) → Offers (_≤ m) (leaves f m)
low f m = subst (Offers (_≤ m)) (leaves-is f m) (offered _ m m (≤-self m))

------------------------------------------------------------------------
-- The bounds up to b whose draw is left with nothing

-- One more bound in front: 0 stays as it is.
up : Shape → Shape
up (one zero)      = under 2
up (one (suc u))   = one (suc (suc u))
up (under zero)    = under zero
up (under (suc k)) = under (suc (suc k))

-- If the top is open, the draw has several numbers.
several : Shape → Shape
several (one zero)    = under 1
several (one (suc _)) = under 0
several (under k)     = under k

only-zero : Bool → Shape
only-zero true  = under 1
only-zero false = under 0

empties : By-depth → Shape → Nat → Shape
empties f S zero    = only-zero (hit S 0)
empties f S (suc b) = by (f 0)
  where
  by : Maybe Bool → Shape
  by (just false) = S
  by (just true)  = up (empties (later f) S b)
  by nothing      = several S

private
  absurd : {A : Set} → true ≡ false → A
  absurd ()

  up-next : (R : Shape) (i : Nat) → hit (up R) (suc i) ≡ hit R i
  up-next (one zero)      zero    = refl
  up-next (one zero)      (suc i) = refl
  up-next (one (suc u))   i       = refl
  up-next (under zero)    i       = refl
  up-next (under (suc k)) i       = refl

  up-zero : (R : Shape) → hit (up R) 0 ≡ hit R 0
  up-zero (one zero)      = refl
  up-zero (one (suc u))   = refl
  up-zero (under zero)    = refl
  up-zero (under (suc k)) = refl

  several-zero : (S : Shape) → hit (several S) 0 ≡ hit S 0
  several-zero (one zero)    = refl
  several-zero (one (suc v)) = refl
  several-zero (under k)     = refl

  zero-only : (c : Bool) → hit (only-zero c) 0 ≡ c
  zero-only true  = refl
  zero-only false = refl

  other : (u i : Nat) → u ≤ i → (u == suc i) ≡ false
  other zero    i       h = refl
  other (suc u) zero    h = ⊥-elim h
  other (suc u) (suc i) h = other u i h

  same : (m n : Nat) → (m == n) ≡ true → m ≡ n
  same zero    zero    e = refl
  same zero    (suc n) ()
  same (suc m) zero    ()
  same (suc m) (suc n) e = cong suc (same m n e)

  -- Numbers up to i are not suc i.
  stays : (i : Nat) (d : Draw) → Offers (_≤ i) d → gone (one (suc i)) d ≡ false
  stays i (fixed u) h       = other u i h
  stays i (ask u d) (h , _) = cong (_&& gone (one (suc i)) d) (other u i h)

  lower : (u i k : Nat) → u ≤ i → (suc i < k) ≡ true → (u < k) ≡ true
  lower u       i       zero          h ()
  lower zero    i       (suc k)       h e = refl
  lower (suc u) zero    (suc k)       h e = ⊥-elim h
  lower (suc u) (suc i) (suc k)       h e = lower u i k h e

  all-go : (i k : Nat) (d : Draw) → Offers (_≤ i) d → (suc i < k) ≡ true → gone (under k) d ≡ true
  all-go i k (fixed u) h       e = lower u i k h e
  all-go i k (ask u d) (h , r) e = trans (cong (_&& gone (under k) d) (lower u i k h e)) (all-go i k d r e)

  open-top : (S : Shape) (i : Nat) (d : Draw) → Offers (_≤ i) d → hit (several S) (suc i) ≡ (hit S (suc i) && gone S d)
  open-top (one zero)    i d h = refl
  open-top (one (suc v)) i d h = by (i == v) refl
    where
    by : (c : Bool) → (i == v) ≡ c → false ≡ (c && gone (one (suc v)) d)
    by true  e = sym (trans (cong (λ v → gone (one (suc v)) d) (sym (same i v e))) (stays i d h))
    by false e = refl
  open-top (under k)     i d h = by (suc i < k) refl
    where
    by : (c : Bool) → (suc i < k) ≡ c → c ≡ (c && gone (under k) d)
    by true  e = sym (all-go i k d h e)
    by false e = refl

empties-right : (f : By-depth) (S : Shape) (b m : Nat) → m ≤ b → hit (empties f S b) m ≡ gone S (leaves f m)
empties-right f S zero    zero    h = zero-only (hit S 0)
empties-right f S (suc b) zero    h with f 0
... | just false = refl
... | just true  = trans (up-zero (empties (later f) S b)) (empties-right (later f) S b zero tt)
... | nothing    = several-zero S
empties-right f S (suc b) (suc i) h with f 0
... | just false = refl
... | just true  = trans (up-next (empties (later f) S b) i) (empties-right (later f) S b i h)
... | nothing    = open-top S i (leaves (later f) i) (low (later f) i)
