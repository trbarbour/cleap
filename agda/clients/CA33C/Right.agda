{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA33C: the calls of `Written` give the outcomes of the program with the variable charge,
-- for every charge, budget and fuel, and after any decisions. So they give CA32B's too.
module CA33C.Right where

open import Agda.Builtin.Nat using (_<_)
open import Kics.Base
open import Kics.Bag using (sym; trans; cong)
open import Kics.Runtime
open import Kics.Examples using (_+ᴸ_; upToᴸ)
open import Kics.Types using (Natᴸ; Pairᴸ; pairᴸ; observePair)
open import Link.Places using (Curried)
open import Link.Read using (Envᴸ)
open import Meaning.Demand using (Ctx; nat; _⊗_; Exp)
open import Search.Programs using (numᴸ)
open import CA11H.Workload using (minusᴸ; settledᴸ)
open import CA18B.Syntax using () renaming (run to run-sum)
open import CA19F.Certified
open import CA19F.Queries using (_×ⁿ_)
open import CA31A.Charge using (ask-charged)
open import CA31A.Stock using (Three; start; numbers; drawn; fit-offer; joined-offer; heavy-offer)
open import CA32B.Charges using (times-0; times-1; ask-any-right; ask-any-after-right)
open import CA32B.Dispatch
open import CA32B.Prices
open import CA19F.Package using (Package; checked; ordinary)
open import CA19F.Program using (Program)
open import CA33C.Written

------------------------------------------------------------------------
-- 1. The sum as one of CA32B's prices. Each `+` has its place, as the package's `run` gives it.

uses-price : Supply → Nat → Price
uses-price s zero    = the-draw
uses-price s (suc q) = add (left s) the-draw (uses-price (left (right (right s))) q)

three-price : Supply → Price
three-price s = add (left s) the-draw (add (left (left (right (right s)))) the-draw the-draw)

long-price : Supply → Nat → Price
long-price s zero    = three-price s
long-price s (suc q) = add (left s) (three-price (left (right s))) (uses-price (left (right (right s))) q)

module _ (t x y : Natᴸ) (γ : Envᴸ Three) where

  private
    here-are : Envᴸ Five
    here-are = (γ , x) , y

  uses-run : (q : Nat) (s : Supply) → run-sum (uses q) s here-are ≡ lifted (uses-price s q) y
  uses-run zero    s = refl
  uses-run (suc q) s = cong (left s +ᴸ y) (uses-run q (left (right (right s))))

  long-run : (q : Nat) (s : Supply) → run-sum (long q) s here-are ≡ lifted (long-price s q) y
  long-run zero    s = refl
  long-run (suc q) s = cong (left s +ᴸ lifted (three-price (left (right s))) y) (uses-run q (left (right (right s))))

------------------------------------------------------------------------
-- 2. Writing the product out doesn't change its value.

private
  +0 : (m : Nat) → m ≡ (m + 0)
  +0 zero    = refl
  +0 (suc m) = cong suc (+0 m)

  +suc : (m n : Nat) → (m + suc n) ≡ suc (m + n)
  +suc zero    n = refl
  +suc (suc m) n = cong suc (+suc m n)

  +comm : (m n : Nat) → (m + n) ≡ (n + m)
  +comm zero    n = +0 n
  +comm (suc m) n = trans (cong suc (+comm m n)) (sym (+suc n m))

  -- (m + y) + q = (m + q) + y
  swapped : (m y q : Nat) → ((m + y) + q) ≡ ((m + q) + y)
  swapped zero    zero    q = +0 q
  swapped zero    (suc y) q = trans (cong suc (swapped zero y q)) (sym (+suc q y))
  swapped (suc m) y       q = cong suc (swapped m y q)

-- One unit more is one more use of y.
times-suc : (y q : Nat) → (y ×ⁿ suc q) ≡ ((y ×ⁿ q) + y)
times-suc zero    q = refl
times-suc (suc y) q = trans (cong (_+ suc q) (times-suc y q)) (trans (+suc ((y ×ⁿ q) + y) q) (trans (cong suc (swapped (y ×ⁿ q) y q)) (sym (+suc ((y ×ⁿ q) + q) y))))

uses-value : (s : Supply) (q y : Nat) → value (uses-price s q) y ≡ (y ×ⁿ suc q)
uses-value s zero    y = sym (times-1 y)
uses-value s (suc q) y = trans (cong (y +_) (uses-value (left (right (right s))) q y)) (trans (+comm y (y ×ⁿ suc q)) (sym (times-suc y (suc q))))

long-value : (s : Supply) (q y : Nat) → value (long-price s q) y ≡ ((y + (y + y)) + (y ×ⁿ q))
long-value s zero    y = trans (+0 (y + (y + y))) (cong ((y + (y + y)) +_) (sym (times-0 y)))
long-value s (suc q) y = cong ((y + (y + y)) +_) (uses-value (left (right (right s))) q y)

------------------------------------------------------------------------
-- 3. The two programs, searched

private
  -- As in CA32B.Charges. Agda compares these places with both programs in `one-price`.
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

  own-tree : (t b c q : Nat) → tree (own-offer q) start (numbers t b c) ≡ problem for-x for-y t b c g₁ g₂ g₃ (long-price inner q)
  own-tree t b c q = cong (λ a → observePair (settledᴸ g₁ (minusᴸ g₂ (numᴸ t) ((g₃ +ᴸ X) a)) (pairᴸ X Y))) (long-run (numᴸ t) X Y (numbers t b c) q inner)
    where
    X = upToᴸ for-x (numᴸ b)
    Y = upToᴸ for-y (numᴸ c)

own-search : (t b c q fuel : Nat) (δ : Decisions) → search fuel δ (tree (own-offer q) start (numbers t b c)) ≡ ordinary-after t b c q fuel δ
own-search t b c q fuel δ = trans (cong (search fuel δ) (own-tree t b c q))
  (alike for-x for-y t b c g₁ g₂ g₃ g₁ g₂ g₃ (long-price inner q) (add outer three (times (left (left (right (right inner)))) the-draw q)) (long-value inner q) fuel δ)

------------------------------------------------------------------------
-- 4. What a caller may rely on, for every charge, fuel and budget k of the solver

module _ (k t b c q fuel : Nat) where

  -- After any decisions. A decision means the same in both, for the draws are at the same places.
  own-after-right : (δ : Decisions) → ask-own-after k t b c q fuel δ ≡ ordinary-after t b c q fuel δ
  own-after-right δ = trans (chain-after-right (own-offer q) start (numbers t b c) (drawn t b c) (own-chain q t b c) k fuel δ) (own-search t b c q fuel δ)

  own-right : ask-own k t b c q fuel ≡ ask-charged t b c q fuel
  own-right = trans (chain-right (own-offer q) start (numbers t b c) (drawn t b c) (own-chain q t b c) k fuel) (own-search t b c q fuel [])

  -- The same as CA32B's dispatch, at 0, 1, 2 and any other charge
  own-is-dispatched : ask-own k t b c q fuel ≡ ask-any k t b c q fuel
  own-is-dispatched = trans own-right (sym (ask-any-right k t b c q fuel))

  own-after-is-dispatched : (δ : Decisions) → ask-own-after k t b c q fuel δ ≡ ask-any-after k t b c q fuel δ
  own-after-is-dispatched δ = trans (own-after-right δ) (sym (ask-any-after-right k t b c q fuel δ))

  private
    either : {A : Set} (d : Bool) {a b r : A} → a ≡ r → b ≡ r → by d a b ≡ r
    either true  e e′ = e
    either false e e′ = e′

  -- The limit decides about the work and never about the outcome.
  up-to-right : (limit : Nat) → ask-up-to limit k t b c q fuel ≡ ask-charged t b c q fuel
  up-to-right limit = either (limit < q) refl own-right

  up-to-after-right : (limit : Nat) (δ : Decisions) → ask-up-to-after limit k t b c q fuel δ ≡ ordinary-after t b c q fuel δ
  up-to-after-right limit δ = either (limit < q) refl (own-after-right δ)

------------------------------------------------------------------------
-- 5. For 0, 1 and 2 the programs are those that the generator made for `fit`, `joined` and `heavy`.

program-in : {Δ : Ctx} {e : Exp Δ (nat ⊗ nat)} {f : Supply → Curried Δ Pairᴸ} → Offer e f → Maybe (Program Δ)
program-in (checked p)  = just (Package.program p)
program-in (ordinary _) = nothing

the-generator's : (program-in fit-offer ≡ just (written 0)) × (program-in joined-offer ≡ just (written 1)) × (program-in heavy-offer ≡ just (written 2))
the-generator's = refl , refl , refl

-- `long q` has 3 + q uses of y.
length : (q : Nat) → terms-for q ≡ (3 + q)
length zero    = refl
length (suc q) = cong (3 +_) (trans (counted q) refl)
  where
  counted : (q : Nat) → terms (uses q) ≡ suc q
  counted zero    = refl
  counted (suc q) = cong suc (counted q)
