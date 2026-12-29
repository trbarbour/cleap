{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA33B, the theorems for the guide's connector problem: what its search returns after ANY
-- decisions δ, for all numbers and every fuel. `x-rest` and `y-rest` are what δ leaves of the
-- two draws, and nothing else of δ matters.
--
--   `after-any`      the guide's search after δ is the loops over the two rests
--   `certified-any`  so is CA31A's certified call, for every budget of the solver
--   `charged-any`    and the program whose charge arrives at run time, through CA32B's dispatch
--   `finished`, `needed`   it ends exactly if the fuel is that of the longest open path
--   `open-again`     with both draws open it's CA32A's theorem
module CA33B.Exact where

open import Agda.Builtin.Nat using (_*_)
open import Kics.Base
open import Kics.Bag
open import Kics.Runtime
open import Kics.Supplies using (Below; sides)
open import CA10F.Closed using (Open)
open import CA19F.Queries using (_×ⁿ_)
open import CA31A.Stock using (joinedᴸ; joined-after)
open import CA31A.Same using (guide; joined-after-same)
open import CA32A.Loops using (filled-in; verdict; _fits_)
open import CA32A.Problems using (for-x; for-y; joined-price)
open import CA32A.Exact using (joined-times; joined-search)
open import CA32B.Dispatch using (ordinary-after; ask-any-after)
open import CA32B.Charges using (ask-any-after-right)
open import CA32B.Prices using (Price; the-draw; add; times; value; problem)
open import CA33B.Draws
open import CA33B.Search
open import CA33B.Loops

private
  apart : (i : ID) → Below for-x i → Below for-y i → ⊥
  apart = sides (false ∷ []) (false ∷ false ∷ []) (left [])

  -- The places of the calls, as in CA32B.Charges. Agda compares them with the generated programs.
  g₁ g₂ g₃ from-test in-price outer inner : Supply
  from-test = left (right (right (right (left []))))
  in-price  = left (right (right from-test))
  g₁ = left (right (right (left [])))
  g₂ = left (left (right (right (right (left [])))))
  g₃ = left (left (right (right from-test)))
  outer = left (left (right (right in-price)))
  inner = left (right (right in-price))

  three : Price
  three = add (left (left (right inner))) the-draw (add (left (left (right (right (left (right inner)))))) the-draw the-draw)

  same-pairs : {p q : Nat → Nat} → ((y : Nat) → p y ≡ q y) → (t : Nat) (dx dy : Draw) (fuel : Nat) → pairs-in p t dx dy fuel ≡ pairs-in q t dx dy fuel
  same-pairs h t dx dy fuel = each≡′ (paths dx) λ { (x , p) → each≡′ (paths dy) λ { (y , q) → cong (λ z → when′ (p + q) fuel t (x + z) (x , y)) (h y) } }
    where
    open import Agda.Builtin.Nat using (_==_)
    open import CA11H.Direct using (when)
    open import CA32A.Loops using () renaming (each≡ to each≡′)
    when′ : (n f t k : Nat) → Nat × Nat → List (Nat × Nat)
    when′ n f t k p = when (n fits f) (when (t == k) (one p))

-- What δ leaves of the draw of the short pieces, up to b, and of the long ones, up to c
x-rest y-rest : Decisions → Nat → Draw
x-rest δ b = rest δ for-x b
y-rest δ c = rest δ for-y c

-- What a long piece takes with q units of connector
price-with : Nat → Nat → Nat
price-with q y = (y + (y + y)) + (y ×ⁿ q)

module _ (t b c fuel : Nat) (δ : Decisions) where

  private
    answer-for : (Nat → Nat) → Outcome (Nat × Nat)
    answer-for price = outcome (pairs-in price t (x-rest δ b) (y-rest δ c) fuel) (verdict (longest (x-rest δ b) (y-rest δ c) fits fuel))

  after-any : search fuel δ (guide joinedᴸ t b c) ≡ answer-for (4 *_)
  after-any = trans (searched for-x for-y apart t b c g₁ g₂ g₃ (add outer three the-draw) fuel δ)
    (trans (by-loops joined-price t (x-rest δ b) (y-rest δ c) fuel)
    (cong (λ xs → outcome xs (verdict (longest (x-rest δ b) (y-rest δ c) fits fuel))) (same-pairs joined-times t (x-rest δ b) (y-rest δ c) fuel)))

  certified-any : (k : Nat) → joined-after k t b c fuel δ ≡ answer-for (4 *_)
  certified-any k = trans (joined-after-same k t b c fuel δ) after-any

  variable-any : (q : Nat) → ordinary-after t b c q fuel δ ≡ answer-for (price-with q)
  variable-any q = trans (searched for-x for-y apart t b c g₁ g₂ g₃ (add outer three (times (left (left (right (right inner)))) the-draw q)) fuel δ)
    (by-loops (price-with q) t (x-rest δ b) (y-rest δ c) fuel)

  charged-any : (k q : Nat) → ask-any-after k t b c q fuel δ ≡ answer-for (price-with q)
  charged-any k q = trans (ask-any-after-right k t b c q fuel δ) (variable-any q)

  -- With the fuel of the longest open path the search ends and has all that δ leaves.
  finished : (k : Nat) → longest (x-rest δ b) (y-rest δ c) ≤ fuel → joined-after k t b c fuel δ ≡ outcome (pairs (4 *_) t (x-rest δ b) (y-rest δ c)) exhausted
  finished k e = trans (certified-any k) (trans (sym (by-loops (4 *_) t (x-rest δ b) (y-rest δ c) fuel)) (ends (4 *_) t (x-rest δ b) (y-rest δ c) fuel e))

  needed : (k : Nat) → Exhausted (status (joined-after k t b c fuel δ)) → longest (x-rest δ b) (y-rest δ c) ≤ fuel
  needed k e = needs-the-longest (4 *_) t (x-rest δ b) (y-rest δ c) fuel
    (subst (λ o → Exhausted (status o)) (trans (certified-any k) (sym (by-loops (4 *_) t (x-rest δ b) (y-rest δ c) fuel))) e)

  -- CA32A's case: nothing is decided about the draws. The rests are whole, and the loops agree.
  open-rests : Open for-x δ → Open for-y δ → (x-rest δ b ≡ whole b) × (y-rest δ c ≡ whole c)
  open-rests ox oy = rest-open b for-x δ ox , rest-open c for-y δ oy

  open-again : Open for-x δ → Open for-y δ → answer-for (4 *_) ≡ outcome (filled-in (4 *_) t b c fuel) (verdict ((b + c) fits fuel))
  open-again ox oy = trans (sym after-any) (joined-search t b c fuel δ ox oy)

------------------------------------------------------------------------
-- Two lists of decisions that leave the same of both draws can't be told apart.

same-rests : (k t b c fuel : Nat) (δ δ′ : Decisions) → x-rest δ b ≡ x-rest δ′ b → y-rest δ c ≡ y-rest δ′ c → joined-after k t b c fuel δ ≡ joined-after k t b c fuel δ′
same-rests k t b c fuel δ δ′ e e′ = trans (certified-any t b c fuel δ k) (trans (as-one e e′) (sym (certified-any t b c fuel δ′ k)))
  where
  as-one : {dx dx′ dy dy′ : Draw} → dx ≡ dx′ → dy ≡ dy′
       → outcome (pairs-in (4 *_) t dx dy fuel) (verdict (longest dx dy fits fuel)) ≡ outcome (pairs-in (4 *_) t dx′ dy′ fuel) (verdict (longest dx′ dy′ fits fuel))
  as-one refl refl = refl
