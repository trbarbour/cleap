{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA20L, the generated family of CA10F whose two numbers are drawn separately. That their
-- trees have no key in common is proved for every bound, from the supplies that the generator
-- gave them. So nothing is tested when it runs.
module CA20L.Loose where

open import Kics.Base
open import Kics.Bag using (trans)
open import Kics.Runtime
open import Kics.Examples using (Natᴸ ; zeroᴸ ; sucᴸ ; choiceᴺ ; failᴺ ; upToᴸ ; observeNat)
open import Kics.Supplies using (Below ; own ; siblings ; sides ; within ; _occurs-in_)
open import Search.Programs using (numᴸ)
open import CA10F.Workload using (independent ; tree)
open import CA13I.Replay using (Trace ; traced)
open import CA19L.Query using (first-number ; second-number ; split-tree)
open import CA20L.Product

------------------------------------------------------------------------
-- Every split of a lifted number is in a set of keys.

All-in : (ID → Set) → Natᴸ → Set
All-in P zeroᴸ           = ⊤
All-in P (sucᴸ n)        = All-in P n
All-in P (choiceᴺ i l r) = P i × (All-in P l × All-in P r)
All-in P failᴺ           = ⊤

in-numeral : (P : ID → Set) (n : Nat) → All-in P (numᴸ n)
in-numeral P zero    = tt
in-numeral P (suc n) = in-numeral P n

-- The generated recursion splits at its own supply and at the splits of its argument only.
in-upTo : (P : ID → Set) (s : Supply) (n : Natᴸ) → ((i : ID) → Below s i → P i) → All-in P n → All-in P (upToᴸ s n)
in-upTo P s zeroᴸ           b a           = tt
in-upTo P s (sucᴸ n)        b a           = b s (own s) , a , in-upTo P (left (right s)) n (λ i o → b i (within (false ∷ true ∷ []) s i o)) a
in-upTo P s (choiceᴺ i l r) b (p , a , c) = p , in-upTo P s l b a , in-upTo P s r b c
in-upTo P s failᴺ           b a           = tt

in-tree : (P : ID → Set) (n : Natᴸ) → All-in P n → (i : ID) → i occurs-in observeNat n → P i
in-tree P n a i o = go n a o
  where
  mapped : {A B : Set} (g : A → B) (t : Tree A) → i occurs-in (t >>=ᵀ λ x → ret (g x)) → i occurs-in t
  mapped g (choice j l r) (inl e)       = inl e
  mapped g (choice j l r) (inr (inl o)) = inr (inl (mapped g l o))
  mapped g (choice j l r) (inr (inr o)) = inr (inr (mapped g r o))
  at-key : {j : ID} → i ≡ j → P j → P i
  at-key refl p = p
  go : (n : Natᴸ) → All-in P n → i occurs-in observeNat n → P i
  go (sucᴸ n)        a           o             = go n a (mapped suc (observeNat n) o)
  go (choiceᴺ j l r) (p , a , c) (inl e)       = at-key e p
  go (choiceᴺ j l r) (p , a , c) (inr (inl o)) = go l a o
  go (choiceᴺ j l r) (p , a , c) (inr (inr o)) = go r c o

separate-draws : (n : Nat) → Separate (first-number n) (second-number n)
separate-draws n i o o′ = siblings (left [])
  (within (false ∷ []) (left (left [])) i (in-tree (Below outer) x (in-upTo (Below outer) outer (numᴸ n) (λ _ o → o) (in-numeral (Below outer) n)) i o))
  (in-tree P y (in-upTo P drawn bound (within (false ∷ false ∷ []) (right (left [])))
    (in-upTo P inner (numᴸ n) (within (false ∷ false ∷ true ∷ false ∷ []) (right (left []))) (in-numeral P n))) i o′)
  where
  outer inner drawn : Supply
  outer = left (left (left []))
  drawn = left (left (right (left [])))
  inner = left (left (right (left (right (left [])))))
  P = Below (right (left []))
  x bound y : Natᴸ
  x     = upToᴸ outer (numᴸ n)
  bound = upToᴸ inner (numᴸ n)
  y     = upToᴸ drawn bound

------------------------------------------------------------------------
-- The generated query, by the product: for every bound, all fuel and all decisions of a caller

loose-pairs : Nat → Nat → Decisions → Outcome (Nat × Nat)
loose-pairs p n δ = pairs n δ (first-number p) (second-number p)

loose-right : (p n : Nat) (δ : Decisions) → loose-pairs p n δ ≡ search n δ (tree independent p)
loose-right p n δ = pairs-right (first-number p) (second-number p) (separate-draws p) n δ

loose-traces : (p n : Nat) (δ : Decisions) → pair-traces n δ (first-number p) (second-number p) ≡ traced n δ (tree independent p)
loose-traces p n δ = traces-right (first-number p) (second-number p) (separate-draws p) n δ
