{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA32B: callers of `Dispatch` see no difference from the program with the variable charge,
-- for every charge, fuel and budget of the solver, and after any decisions.
module CA32B.Charges where

open import Kics.Base
open import Kics.Bag using (sym; trans; cong)
open import Kics.Runtime
open import CA19F.Queries using (_×ⁿ_)
open import CA31A.Stock using (fitᴸ; joinedᴸ; heavyᴸ)
open import CA31A.Same using (guide; fit-same; joined-same; heavy-same; fit-after-same; joined-after-same; heavy-after-same)
open import CA31A.Charge using (ask-charged)
open import CA32B.Dispatch
open import CA32B.Prices

------------------------------------------------------------------------
-- 1. The prices of a long piece. The fixed programs add, and the other one multiplies.

private
  +0 : (m : Nat) → m ≡ (m + 0)
  +0 zero    = refl
  +0 (suc m) = cong suc (+0 m)

  +suc : (m n : Nat) → (m + suc n) ≡ suc (m + n)
  +suc zero    n = refl
  +suc (suc m) n = cong suc (+suc m n)

times-0 : (y : Nat) → (y ×ⁿ 0) ≡ 0
times-0 zero    = refl
times-0 (suc y) = trans (sym (+0 (y ×ⁿ 0))) (times-0 y)

times-1 : (y : Nat) → (y ×ⁿ 1) ≡ y
times-1 zero    = refl
times-1 (suc y) = trans (cong (_+ 1) (times-1 y)) (trans (+suc y 0) (cong suc (sym (+0 y))))

times-2 : (y : Nat) → (y ×ⁿ 2) ≡ (y + y)
times-2 zero    = refl
times-2 (suc y) = trans (cong (_+ 2) (times-2 y)) (trans (+suc (y + y) 1) (cong suc (trans (+suc (y + y) 0) (trans (cong suc (sym (+0 (y + y)))) (sym (+suc y y))))))

------------------------------------------------------------------------
-- 2. Each fixed program is searched like the variable one, at every fuel and after ANY
-- decisions. The two draws have the same places in all four, so a decision means the same.

private
  -- The places of the calls, as the generator chose them. Agda compares them, and those of the
  -- two draws, with the generated programs in the three proofs below.
  g₁ g₂ g₃ from-test in-price : Supply
  from-test = left (right (right (right (left []))))
  in-price  = left (right (right from-test))
  g₁ = left (right (right (left [])))
  g₂ = left (left (right (right (right (left [])))))
  g₃ = left (left (right (right from-test)))

  outer inner : Supply
  outer = left (left (right (right in-price)))
  inner = left (right (right in-price))

  three two : Price
  three = add (left (left (right inner))) the-draw (add (left (left (right (right (left (right inner)))))) the-draw the-draw)
  two   = add (left (left (right (right inner)))) the-draw the-draw

  charged-price : Nat → Price
  charged-price q = add outer three (times (left (left (right (right inner)))) the-draw q)

  like-variable : (t b c fuel : Nat) (δ : Decisions) (M : Price) (q : Nat) → ((y : Nat) → value M y ≡ value (charged-price q) y)
                → search fuel δ (problem for-x for-y t b c g₁ g₂ g₃ M) ≡ ordinary-after t b c q fuel δ
  like-variable t b c fuel δ M q same = alike for-x for-y t b c g₁ g₂ g₃ g₁ g₂ g₃ M (charged-price q) same fuel δ

module _ (t b c fuel : Nat) (δ : Decisions) where

  charge-0 : search fuel δ (guide fitᴸ t b c) ≡ ordinary-after t b c 0 fuel δ
  charge-0 = like-variable t b c fuel δ (add outer the-draw two) 0 λ y → trans (+0 (y + (y + y))) (cong ((y + (y + y)) +_) (sym (times-0 y)))

  charge-1 : search fuel δ (guide joinedᴸ t b c) ≡ ordinary-after t b c 1 fuel δ
  charge-1 = like-variable t b c fuel δ (add outer three the-draw) 1 λ y → cong ((y + (y + y)) +_) (sym (times-1 y))

  charge-2 : search fuel δ (guide heavyᴸ t b c) ≡ ordinary-after t b c 2 fuel δ
  charge-2 = like-variable t b c fuel δ (add outer three two) 2 λ y → cong ((y + (y + y)) +_) (sym (times-2 y))

------------------------------------------------------------------------
-- 3. What a caller may rely on, for every charge, fuel and budget k of the solver

module _ (k t b c : Nat) where

  ask-any-after-right : (q fuel : Nat) (δ : Decisions) → ask-any-after k t b c q fuel δ ≡ ordinary-after t b c q fuel δ
  ask-any-after-right 0 fuel δ = trans (fit-after-same k t b c fuel δ) (charge-0 t b c fuel δ)
  ask-any-after-right 1 fuel δ = trans (joined-after-same k t b c fuel δ) (charge-1 t b c fuel δ)
  ask-any-after-right 2 fuel δ = trans (heavy-after-same k t b c fuel δ) (charge-2 t b c fuel δ)
  ask-any-after-right (suc (suc (suc q))) fuel δ = refl

  -- Order, multiplicity and status are parts of an outcome, so they agree too.
  ask-any-right : (q fuel : Nat) → ask-any k t b c q fuel ≡ ask-charged t b c q fuel
  ask-any-right 0 fuel = trans (fit-same k t b c fuel) (charge-0 t b c fuel [])
  ask-any-right 1 fuel = trans (joined-same k t b c fuel) (charge-1 t b c fuel [])
  ask-any-right 2 fuel = trans (heavy-same k t b c fuel) (charge-2 t b c fuel [])
  ask-any-right (suc (suc (suc q))) fuel = refl

  -- From 3 on nothing is dispatched.
  falls-back : (q fuel : Nat) → ask-any k t b c (3 + q) fuel ≡ search fuel [] (variable-tree t b c (3 + q))
  falls-back q fuel = refl
