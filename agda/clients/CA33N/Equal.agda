{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA33N, equality of two numbers by one comparison of the compiled program. CA31N's shelf
-- and CA31I's place take one unit off both numbers until one is zero. `_==_` is the builtin that
-- the study uses already (CA32I.Saved), and its own equations are the same recursion. So the
-- proof goes through the units, but the program doesn't: a proof of an equality isn't kept in it.
module CA33N.Equal where

open import Agda.Builtin.Nat using (_==_)
open import Kics.Base
open import Kics.Bag using (Dec ; yes ; no ; Discrete ; _≟_ ; cong ; subst ; unique)
open import CA31I.Place using (same-nat)

-- What the comparison says is so.
sound : (m n : Nat) → (m == n) ≡ true → m ≡ n
sound zero    zero    e = refl
sound (suc m) (suc n) e = cong suc (sound m n e)

complete : (n : Nat) → (n == n) ≡ true
complete zero    = refl
complete (suc n) = complete n

-- A decision from a Boolean that is known to be right
decide : {P : Set} (b : Bool) → (b ≡ true → P) → (P → b ≡ true) → Dec P
decide true  yes! no! = yes (yes! refl)
decide false yes! no! = no λ p → absurd (no! p)
  where
  absurd : {X : Set} → false ≡ true → X
  absurd ()

same-number : Discrete Nat
same-number m n = decide (m == n) (sound m n) λ { refl → complete m }

------------------------------------------------------------------------
-- AGREEMENT, for every two numbers

-- Two decisions of the same question say the same, and where a type has decidable equality,
-- with the same proof.
data Agree {P : Set} : Dec P → Dec P → Set where
  both-yes : (p : P) → Agree (yes p) (yes p)
  both-no  : {¬p ¬q : P → ⊥} → Agree (no ¬p) (no ¬q)

agree : {A : Set} → Discrete A → {x y : A} (d e : Dec (x ≡ y)) → Agree d e
agree same? (yes p) (yes q) = subst (λ q → Agree (yes p) (yes q)) (unique same? p q) (both-yes p)
agree same? (yes p) (no ¬q) = ⊥-elim (¬q p)
agree same? (no ¬p) (yes q) = ⊥-elim (¬p q)
agree same? (no ¬p) (no ¬q) = both-no

as-before : (m n : Nat) → Agree (same-number m n) (m ≟ n)
as-before m n = agree _≟_ (same-number m n) (m ≟ n)

-- CA31I's comparison of the fuel of a saved place is the same function too.
same-nat-is : (m n : Nat) → same-nat m n ≡ (m == n)
same-nat-is zero    zero    = refl
same-nat-is zero    (suc n) = refl
same-nat-is (suc m) zero    = refl
same-nat-is (suc m) (suc n) = same-nat-is m n
