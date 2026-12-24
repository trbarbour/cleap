{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA12C, closed cases with prices and keys written by hand, and what a price
-- of one occurrence can't say.
module CA12C.Controls where

open import Kics.Base
open import Kics.Bag
open import Kics.Runtime
open import Link.Follow using (final)
open import CA9C.Partial using (Compatible; compatible?; merge)
open import CA10E.Fuel using (need)
open import CA10G.Sequence
open import CA11E.Price
open import CA12C.Support hiding (shared)
open import CA12C.Compose

i j l : ID
i = []
j = left []
l = right []

coin : ID → Tree Nat
coin c = choice c (ret 0) (ret 1)

-- An occurrence of a sequence is listed with its price, then with the prices of its
-- two parts begun at the common start, and the keys that both decide.
Account : Set
Account = Nat × (Nat × Nat) × List ID

account : {B : Set} {z : B} {A : Set} (δ : Decisions) (t : Tree A) (k : A → Tree B) → Derivation δ (t >>=ᵀ k) z → Account
account δ t k p = let x = to (dependent≅ δ t k) p ; a , d , e , _ = x in price δ (t >>=ᵀ k) p , (price δ t d , price δ (k a) e) , repeats δ t k x

------------------------------------------------------------------------
-- 1. Disjoint draws: the prices add

disjoint : account {z = 1} [] (coin i) (λ _ → coin j) (inl (inr refl)) ≡ (2 , (1 , 1) , [])
disjoint = refl

-- 2. One shared key: it is paid once. The parts alone pay for it twice.
one-shared : account {z = 1} [] (coin i) (λ _ → coin i) (inr refl) ≡ (1 , (1 , 1) , i ∷ [])
one-shared = refl

not-just-added : ({A B : Set} (t : Tree A) (k : A → Tree B) {z : B} (p : Derivation [] (t >>=ᵀ k) z) → price [] (t >>=ᵀ k) p ≡ split-price [] t k (to (dependent≅ [] t k) p)) → ⊥
not-just-added h = different (h (coin i) (λ _ → coin i) {1} (inr refl))
  where
  different : 1 ≡ 2 → ⊥
  different ()

-- Two of three keys shared, met in another order, and one of them met three times.
first-two : Tree Nat
first-two = choice i fail (choice j (ret 0) fail)

then-three : Nat → Tree Nat
then-three _ = choice j (choice l fail (choice i fail (choice j (ret 7) fail))) fail

two-shared : account {z = 7} [] first-two then-three (inr (inl (inr refl))) ≡ (3 , (2 , 3) , i ∷ j ∷ [])
two-shared = refl

in-order : support {v = 7} [] (first-two >>=ᵀ then-three) (inr (inl (inr refl))) ≡ i ∷ j ∷ l ∷ []
in-order = refl

------------------------------------------------------------------------
-- 3. Conflicting decisions. After 0 the coin should show 1. Each part has its
-- occurrence, and the keys are those of case 2. The union of the keys has one
-- element, and there is no occurrence whose price it could be.

opposite : Nat → Tree Nat
opposite zero    = choice i fail (ret 1)
opposite (suc _) = fail

went-left : Derivation [] (coin i) 0
went-left = inl refl
went-right : Derivation [] (opposite 0) 1
went-right = inr refl

each-alone : (support [] (coin i) went-left ≡ i ∷ []) × (support [] (opposite 0) went-right ≡ i ∷ [])
each-alone = refl , refl

conflict : Compatible (final [] (coin i) went-left) (final [] (opposite 0) went-right) → ⊥
conflict ()

no-occurrence : (z : Nat) → Derivation [] (coin i >>=ᵀ opposite) z → ⊥
no-occurrence z (inl ())
no-occurrence z (inr ())

-- So the keys don't say whether two parts fit. The bits must be compared.
keys-dont-decide : ({A B : Set} (t : Tree A) (u : Tree B) {v : A} {w : B} (d d′ : Derivation [] t v) (e : Derivation [] u w)
                 → support [] t d ≡ support [] t d′ → Compatible (final [] t d) (final [] u e) → Compatible (final [] t d′) (final [] u e)) → ⊥
keys-dont-decide h = h (choice i (ret 0) (ret 0)) (choice i (ret 0) fail) {0} {0} (inl refl) (inr refl) (inl refl) refl tt

------------------------------------------------------------------------
-- 4. A start that holds one key twice. The entry in front counts, the other is never
-- seen, and neither is paid for.

shadowed plain : Decisions
shadowed = (i , false) ∷ (i , true) ∷ []
plain    = (i , false) ∷ []

from-shadowed : account {z = 0} shadowed (coin i) (λ _ → choice i (coin j) fail) (inl refl) ≡ (1 , (0 , 1) , [])
from-shadowed = refl
from-plain : account {z = 0} plain (coin i) (λ _ → choice i (coin j) fail) (inl refl) ≡ (1 , (0 , 1) , [])
from-plain = refl

-- Both parts decide `j`, from the same start.
again-shadowed : account {z = 0} shadowed (coin j) (λ _ → choice i (coin j) fail) (inl refl) ≡ (1 , (1 , 1) , j ∷ [])
again-shadowed = refl

-- Entries aren't keys. The union of CA9C keeps all entries of both lists: here six
-- for two keys, of which one is new.
entries : Decisions → Nat
entries []      = zero
entries (_ ∷ δ) = suc (entries δ)

six-entries : let a , d , e , _ = to (dependent≅ shadowed (coin j) (λ _ → choice i (coin j) fail) {0}) (inl refl) in
              entries (merge (final shadowed (coin j) d) (final shadowed (choice i (coin j) fail) e)) ≡ 6
six-entries = refl

------------------------------------------------------------------------
-- 5. Two intermediate results that a constant continuation erases. Both give 5, at
-- different prices. The price belongs to the occurrence with its label.

unequal : Tree Nat
unequal = choice i (ret 0) (choice j (ret 1) fail)

erased : Tree Nat
erased = unequal >>=ᵀ λ _ → ret 5

by-zero by-one : Derivation [] erased 5
by-zero = inl refl
by-one  = inr (inl refl)

two-prices : (account [] unequal (λ _ → ret 5) by-zero ≡ (1 , (1 , 0) , [])) × (account [] unequal (λ _ → ret 5) by-one ≡ (2 , (2 , 0) , []))
two-prices = refl , refl

erased-results : (fst (to (dependent≅ [] unequal (λ _ → ret 5)) by-zero) ≡ 0) × (fst (to (dependent≅ [] unequal (λ _ → ret 5)) by-one) ≡ 1)
erased-results = refl , refl

no-price-of-result : (g : Nat → Nat) → ({z : Nat} (p : Derivation [] erased z) → price [] erased p ≡ g z) → ⊥
no-price-of-result g h = different (trans (h by-zero) (sym (h by-one)))
  where
  different : 1 ≡ 2 → ⊥
  different ()

-- With a constant part that draws: `i` is shared by one occurrence and by the other,
-- `j` by the second alone.
drawing : Nat → Tree Nat
drawing _ = choice j (ret 5) (ret 5)

drawn : (account {z = 5} [] unequal drawing (inl (inr refl)) ≡ (2 , (1 , 1) , [])) × (account {z = 5} [] unequal drawing (inr (inl refl)) ≡ (2 , (2 , 1) , j ∷ []))
drawn = refl , refl

------------------------------------------------------------------------
-- 6. The price of an occurrence pays for its own path. Nothing in it speaks of the
-- branches that the path didn't take, so it can't say that the search is finished.

by-zero-returned : search 1 [] erased ≡ outcome (5 ∷ []) cut
by-zero-returned = refl

not-finished : ({A : Set} (t : Tree A) {v : A} (d : Derivation [] t v) → Exhausted (status (search (price [] t d) [] t))) → ⊥
not-finished h = h erased by-zero

-- Not even if it is the only occurrence there is: what is left may fail.
only-one : Tree Nat
only-one = choice i (ret 0) fail >>=ᵀ λ _ → ret 5

lonely : Tree Nat
lonely = choice i (ret 0) (choice j fail fail) >>=ᵀ λ _ → ret 5

only : (d : Derivation [] lonely 5) → d ≡ inl refl
only (inl e)        = cong inl (unique _≟_ e refl)
only (inr (inl ()))
only (inr (inr ()))

-- One label and one price, in two trees that finish at 1 and at 2.
same-price : (price {v = 5} [] only-one (inl refl) ≡ 1) × (price {v = 5} [] lonely (inl refl) ≡ 1)
same-price = refl , refl
finish-apart : (need [] only-one ≡ 1) × (need [] lonely ≡ 2)
finish-apart = refl , refl
lonely-1 : search 1 [] lonely ≡ outcome (5 ∷ []) cut
lonely-1 = refl
only-one-1 : search 1 [] only-one ≡ outcome (5 ∷ []) exhausted
only-one-1 = refl
