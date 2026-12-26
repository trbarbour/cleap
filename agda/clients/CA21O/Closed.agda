{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA21O, what the search of the query with the fee returns, for every target, both
-- bounds and EVERY fuel, without a tree. `closed` proves it of the generated tree by
-- following the search. The guard asks for the twos first, so they are the outer draw. The
-- pair still has the ones on the left.
--
-- The guard is read through CA18B's `erased`: as a list of items that are taken from the
-- target one after the other. Here these are y, one unit, y again, and x.
module CA21O.Closed where

open import Kics.Base
open import Kics.Bag using (sym; trans; cong)
open import Kics.Runtime
open import Kics.Supplies using (Below; sides)
open import Kics.Examples using (upToᴸ)
open import Kics.Types
open import Search.Programs using (numᴸ)
open import CA10F.Closed using (walk; single; drawn; followed; Reaches; module Places)
open import CA11H.Closed using (only-if)
open import CA15E.Prune using (erase)
open import CA18B.Syntax using (Guard)
open import CA18B.Hints using (Item; unit; at; Left; less-one; items-tree; number-tree)
open import CA18B.Justified using (erased; plain-erased)
open import CA18B.Payment using (ones; twos)
open import CA18B.Fee using (fee; numbers; tree-of)
open import CA21O.Source using (result)
open import Meaning.Demand using (here; there)

-- What is asked of a payment: x ones and y twos make the target, less the fee.
worth : Nat → Nat → Nat
worth x y = (y + suc y) + x

expected : (t b c fuel : Nat) → Outcome (Nat × Nat)
expected t b c fuel = walk fuel c λ y f → walk f b λ x _ → only-if t (worth x y) (single (x , y))

------------------------------------------------------------------------
-- Taking away

private
  taken : Nat → Left → Left
  taken zero    o = o
  taken (suc k) o = taken k (less-one o)

  taken-after : (j k : Nat) (o : Left) → taken k (taken j o) ≡ taken (j + k) o
  taken-after zero    k o = refl
  taken-after (suc j) k o = taken-after j k (less-one o)

  taken-none : (k : Nat) → taken k nothing ≡ nothing
  taken-none zero    = refl
  taken-none (suc k) = taken-none k

  +-zero : (k : Nat) → k + zero ≡ k
  +-zero zero    = refl
  +-zero (suc k) = cong suc (+-zero k)

  numeral : (m : Nat) → observeNat (numᴸ m) ≡ ret m
  numeral zero    = refl
  numeral (suc m) = cong (λ t → t >>=ᵀ λ x → ret (suc x)) (numeral m)

------------------------------------------------------------------------
-- The generated tree

  -- The places of the two draws, as the generator chose them
  p q : Supply
  p = left (left (left []))
  q = left (left (right (left [])))

  apart : (i : ID) → Below p i → Below q i → ⊥
  apart = sides (false ∷ []) (false ∷ false ∷ []) (left [])

module _ (t b c : Nat) where

  private
    γ = numbers t b c
    T = observePair (pairᴸ (ones b) (twos c))
    Scope = Guard.scope fee
    open Places q p (λ i u v → apart i v u)

    rest : Left → List (Item Scope) → Tree (Nat × Nat)
    rest o us = erase (items-tree γ [] T o us)

    number : List (Item Scope) → Left → Natᴸ → Tree (Nat × Nat)
    number us o a = erase (number-tree γ [] T o a us)

    -- A number that is there is taken away, and that is all.
    counted : (us : List (Item Scope)) (v : Nat) (o : Left) → number us o (numᴸ v) ≡ rest (taken v o) us
    counted us zero    o = refl
    counted us (suc v) o = counted us v (less-one o)

    -- Behind the guard both numbers are known.
    pair-known : (x y f : Nat) (δ : Decisions) → Reaches p b x δ → Reaches q c y δ → search f δ T ≡ single (x , y)
    pair-known x y f δ rx ry =
      trans (followed (λ a → observeNat a >>=ᵀ λ u → observeNat (twos c) >>=ᵀ λ v → ret (u , v)) (λ _ _ _ → refl) b x p f δ rx)
      (trans (cong (λ s → search f δ (s >>=ᵀ λ u → observeNat (twos c) >>=ᵀ λ v → ret (u , v))) (numeral x))
      (trans (followed (λ a → observeNat a >>=ᵀ λ v → ret (x , v)) (λ _ _ _ → refl) c y q f δ ry)
             (cong (λ s → search f δ (s >>=ᵀ λ v → ret (x , v))) (numeral y))))

    -- At the end of the items the target has to be used up.
    decides : (k n : Nat) (f : Nat) (δ : Decisions) {o : Outcome (Nat × Nat)} → search f δ T ≡ o → search f δ (rest (taken n (just k)) []) ≡ only-if k n o
    decides zero    zero    f δ e = trans (cong (search f δ) (plain-erased γ [] T T)) e
    decides (suc k) zero    f δ e = refl
    decides zero    (suc n) f δ e = cong (λ o → search f δ (rest o [])) (taken-none n)
    decides (suc k) (suc n) f δ e = decides k n f δ e

    x₁ y₁ : Item Scope
    x₁ = at (there here)
    y₁ = at here

    along : (fuel : Nat) → search fuel [] (rest (just t) (y₁ ∷ unit ∷ y₁ ∷ x₁ ∷ [])) ≡ expected t b c fuel
    along fuel =
      drawn (number (unit ∷ y₁ ∷ x₁ ∷ []) (just t)) (λ _ _ _ → refl) _ c q fuel [] (λ _ _ → refl) λ y f ε ry ky →
      trans (cong (search f ε) (counted (unit ∷ y₁ ∷ x₁ ∷ []) y (just t)))
      (trans (followed (number (x₁ ∷ []) (less-one (taken y (just t)))) (λ _ _ _ → refl) c y q f ε ry)
      (trans (cong (search f ε) (counted (x₁ ∷ []) y _))
      (drawn (number [] (taken y (less-one (taken y (just t))))) (λ _ _ _ → refl) _ b p f ε (still-open [] ε (λ _ _ → refl) ky) λ x g ζ rx kx →
      trans (cong (search g ζ) (counted [] x _))
      (trans (cong (λ o → search g ζ (rest o [])) (trans (taken-after y x (less-one (taken y (just t))))
        (trans (taken-after y (suc (y + x)) (just t)) (cong (λ n → taken n (just t)) (sum y x)))))
      (decides t (worth x y) g ζ (pair-known x y g ζ rx (still-reached c y ε ζ kx ry)))))))
      where
      sum : (y x : Nat) → y + suc (y + x) ≡ worth x y
      sum y x = sums y (suc y) x
        where
        sums : (i j k : Nat) → i + (j + k) ≡ (i + j) + k
        sums zero    j k = refl
        sums (suc i) j k = cong suc (sums i j k)

  closed : (fuel : Nat) → result t b c fuel ≡ expected t b c fuel
  closed fuel = trans (cong (search fuel []) (sym (erased (Guard.sum fee) (right (right (left []))) t γ (pairᴸ (ones b) (twos c)) []))) (along fuel)
