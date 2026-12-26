{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA21H, closed cases with results written by hand, and wrong ways to go on refuted.
module CA21H.Controls where

open import Kics.Base
open import Kics.Bag using (cong ; each)
open import Kics.Runtime
open import CA14C.Program
open import CA18D.Word using (need ; length)
open import CA19B.Plan using (Plan ; block ; split ; tree ; Route)
open import CA19B.Table using (completions)
open import CA19B.Words using (stopped)
open import CA20C.Ends using (End ; Kind ; won ; lost ; halted ; ends ; read-off)
open import CA21H.Refine

x y z : ID
x = false ∷ []
y = true ∷ []
z = false ∷ false ∷ []

-- The routes, short
x₀ x₁ : Route
x₀ = (x , false) ∷ []
x₁ = (x , true) ∷ []

then-y : Bool → Route → Route
then-y b r = r ++ ((y , b) ∷ [])

------------------------------------------------------------------------
-- 1. A halt before a success. The new results come before the old one.

before-success : Tree Nat
before-success = choice x (choice y (ret 1) (ret 2)) (ret 3)

halt-first : rich 1 [] before-success ≡ (x₀ , open-at x₀ y (ret 1) (ret 2)) ∷ (x₁ , ended (just 3)) ∷ []
halt-first = refl

halt-goes-on : map plain (refine 1 (rich 1 [] before-success)) ≡ (then-y false x₀ , won 1) ∷ (then-y true x₀ , won 2) ∷ (x₁ , won 3) ∷ []
halt-goes-on = refl

-- Wrong: what is new goes behind all that was there.
finished-first : Nat → List (Rich Nat) → List (Rich Nat)
finished-first g es = each es old ++ each es new
  where
  old new : Rich Nat → List (Rich Nat)
  old e@(_ , ended _)         = e ∷ []
  old (_ , open-at _ _ _ _)   = []
  new (_ , ended _)           = []
  new e@(_ , open-at _ _ _ _) = go-on g e

outcome-of-ends : List (Rich Nat) → Outcome Nat
outcome-of-ends es = read-off (map plain es)

two-orders : (outcome-of-ends (refine 1 (rich 1 [] before-success)) ≡ outcome (1 ∷ 2 ∷ 3 ∷ []) exhausted)
           × (outcome-of-ends (finished-first 1 (rich 1 [] before-success)) ≡ outcome (3 ∷ 1 ∷ 2 ∷ []) exhausted)
two-orders = refl , refl

Behind-all : Set
Behind-all = (t : Tree Nat) (f g : Nat) → outcome-of-ends (finished-first g (rich f [] t)) ≡ search (f + g) [] t
not-behind-all : Behind-all → ⊥
not-behind-all h with cong (λ o → first-of (answers o)) (h before-success 1 1)
  where
  first-of : List Nat → Nat
  first-of []      = 0
  first-of (n ∷ _) = n
... | ()

------------------------------------------------------------------------
-- 2. A continuation that fails. No answer is new, but the search isn't cut any more.

failing : Tree Nat
failing = choice x (choice y fail fail) (ret 3)

failing-goes-on : (map plain (refine 1 (rich 1 [] failing)) ≡ (then-y false x₀ , lost) ∷ (then-y true x₀ , lost) ∷ (x₁ , won 3) ∷ [])
                × (outcome-of-ends (rich 1 [] failing) ≡ outcome (3 ∷ []) cut) × (outcome-of-ends (refine 1 (rich 1 [] failing)) ≡ outcome (3 ∷ []) exhausted)
failing-goes-on = refl , refl , refl

------------------------------------------------------------------------
-- 3. A split that was decided on the way. It costs nothing later, because of the decisions.

asks-again : Tree Nat
asks-again = choice x (choice y (choice x (ret 1) (ret 2)) (ret 3)) (ret 4)

again-goes-on : map plain (refine 1 (rich 1 [] asks-again)) ≡ (then-y false x₀ , won 1) ∷ (then-y true x₀ , won 3) ∷ (x₁ , won 4) ∷ []
again-goes-on = refl

-- Wrong: the tree alone is kept.
forgetful : Nat → Rich Nat → List (Rich Nat)
forgetful g (r , ended o)         = (r , ended o) ∷ []
forgetful g (r , open-at δ i l u) = map (behind r) (richC nothing g [] i l u)

Forgetful : Set
Forgetful = (t : Tree Nat) (f g : Nat) → outcome-of-ends (each (rich f [] t) (forgetful g)) ≡ search (f + g) [] t
not-forgetful : Forgetful → ⊥
not-forgetful h with cong status (h asks-again 1 1)
... | ()

------------------------------------------------------------------------
-- 4. The rows of a halted end, before and after. Three keys are asked for, and the third is
-- never drawn.

xyz : Keys 3
xyz = x , y , z , tt

rows-of : List (Rich Nat) → List (Bits 3)
rows-of es = each es λ e → completions 3 xyz [] (fst e)

halt : Rich Nat
halt = x₀ , open-at x₀ y (ret 1) (ret 2)

divided : (rows-of (halt ∷ []) ≡ (false , false , false , tt) ∷ (false , false , true , tt) ∷ (false , true , false , tt) ∷ (false , true , true , tt) ∷ [])
        × (map (λ e → rows-of (e ∷ [])) (go-on 1 halt) ≡ ((false , false , false , tt) ∷ (false , false , true , tt) ∷ []) ∷ ((false , true , false , tt) ∷ (false , true , true , tt) ∷ []) ∷ [])
divided = refl , refl

-- The other end keeps its four rows, all with x true.
others-stay : length (rows-of ((x₁ , ended (just 3)) ∷ [])) ≡ 4
others-stay = refl

------------------------------------------------------------------------
-- 5. Prefixes and unpaid blocks are different numbers.

three-draws : Plan Nat
three-draws = block 3 xyz [] λ _ → 7

halts : List (Rich Nat) → Nat
halts es = length (each es λ { (_ , ended _) → [] ; e@(_ , open-at _ _ _ _) → e ∷ [] })

-- One block: 1, 2, 4 prefixes with 0, 1, 2 units, and none with 3
in-one-block : (halts (rich 0 [] (tree three-draws)) ≡ 1) × (halts (rich 1 [] (tree three-draws)) ≡ 2) × (halts (rich 2 [] (tree three-draws)) ≡ 4) × (halts (rich 3 [] (tree three-draws)) ≡ 0)
             × (length (stopped 0 [] three-draws) ≡ 1) × (length (stopped 1 [] three-draws) ≡ 1) × (length (stopped 2 [] three-draws) ≡ 1) × (length (stopped 3 [] three-draws) ≡ 0)
in-one-block = refl , refl , refl , refl , refl , refl , refl , refl

-- And the other way round: one prefix over two blocks
two-blocks : Plan Nat
two-blocks = split x (block 1 (y , tt) [] λ _ → 1) (block 0 tt [] λ _ → 2)

one-over-two : (halts (rich 0 [] (tree two-blocks)) ≡ 1) × (length (stopped 0 [] two-blocks) ≡ 2)
one-over-two = refl , refl

Same-number : Set
Same-number = (p : Plan Nat) (f : Nat) → halts (rich f [] (tree p)) ≡ length (stopped f [] p)
not-same-number : Same-number → ⊥
not-same-number h with h three-draws 1
... | ()

-- With no fuel a single block doesn't show it.
unnoticed : halts (rich 0 [] (tree three-draws)) ≡ length (stopped 0 [] three-draws)
unnoticed = refl

-- One key twice: two draws, and one unit
twins : Plan Nat
twins = block 2 (x , x , tt) [] λ _ → 7

twins-owe : (need 2 [] (x , x , tt) ≡ 1) × (map plain (refine 1 (rich 0 [] (tree twins))) ≡ (x₀ , won 7) ∷ (x₁ , won 7) ∷ [])
twins-owe = refl , refl
