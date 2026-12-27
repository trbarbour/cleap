{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA27P, the part that runs, for the blocks of a plan and a request. Each block becomes
-- conditions on the positions of the request, as in CA26F, with the bits of its splits among
-- them. Which blocks succeed at all is settled first, with the fuel and the decisions that the
-- search starts with. Only then are bits chosen, and choosing a bit pays for nothing.
-- Blocks from elsewhere may share rows: `checked` finds such a row, or proves that there is none.
-- `checked` has its proof beside it, in `Apart`.
module CA27P.Blocks where

open import Kics.Base
open import Kics.Runtime using (ID ; Decisions ; decided)
open import CA13H.Store using (Store)
open import CA14C.Program using (Keys ; Bits ; bit ; _≐_ ; Guards ; map ; rows ; satisfies)
open import CA15A.Solve using (store)
open import CA15A.Translate using (row ; aged)
open import CA18D.Word using (need)
open import CA19B.Plan using (Plan ; block ; split)
open import CA19B.Told using (told)
open import CA20C.Assign using (draws ; assigned ; or-false)
open import CA22G.Exact using (_!_)
open import CA26F.Block using (place ; carried)
open import Kics.Bag using (each)
open import CA27P.Merge

private variable
  A X : Set
  m : Nat

------------------------------------------------------------------------
-- 1. Blocks over the positions of a request

Block : Nat → Set → Set
Block m X = Guards m × X

-- Solved once. A block without a solution is dropped.
with-store : Maybe (Store m) → X → List (Solved m (Weighed X)) → List (Solved m (Weighed X))
with-store nothing  x bs = bs
with-store (just σ) x bs = one-each (σ , x) ∷ bs

solved-blocks : (m : Nat) → List (Block m X) → List (Solved m (Weighed X))
solved-blocks m []              = []
solved-blocks m ((gs , x) ∷ bs) = with-store (store m gs) x (solved-blocks m bs)

------------------------------------------------------------------------
-- 2. What a caller uses. Solve once, then ask for as many numbers and rows as wanted.

labelled : (m : Nat) → Spot m X → Maybe (Weighed X) → Maybe (Bits m × X)
labelled m s nothing        = nothing
labelled m s (just (_ , x)) = just (row m (bits s) , x)

served : (m : Nat) → Maybe (Spot m X) → Maybe (Bits m × X)
served m nothing  = nothing
served m (just s) = labelled m s (there s ! left s)

-- The row with the number `k`, and its block's label
chosen : (m : Nat) → List (Solved m (Weighed X)) → Nat → Maybe (Bits m × X)
chosen m bs k = served m (pick m bs k)

numbered : Nat × List (Weighed X) → Maybe Nat
numbered (r , [])    = nothing
numbered (r , _ ∷ _) = just r

-- The number of a row, or nothing if no block has it
number-of : (m : Nat) → List (Solved m (Weighed X)) → Bits m → Maybe Nat
number-of m bs ρ = numbered (before m bs (aged m ρ))

how-many : (m : Nat) → List (Solved m (Weighed X)) → Nat
how-many = total

------------------------------------------------------------------------
-- 3. The specification: all rows of the request in order, each with the labels of its blocks

passing : (m : Nat) → List (Block m X) → Bits m → List X
passing m []              ρ = []
passing m ((gs , x) ∷ bs) ρ = put-if (satisfies m gs ρ) x (passing m bs ρ)

successes : (m : Nat) → List (Block m X) → List (Bits m × X)
successes m bs = each (rows m) λ ρ → map (ρ ,_) (passing m bs ρ)

------------------------------------------------------------------------
-- 4. The blocks of a plan. The label makes the result from the row.

within : Nat → Nat → Bool
within zero    f       = true
within (suc n) zero    = false
within (suc n) (suc f) = within n f

if-paid : Bool → X → List X
if-paid true  x = x ∷ []
if-paid false x = []

module _ {A : Set} (m : Nat) (ws : Keys m) (δ : Decisions) where

  Result : Set
  Result = Bits m → A

  -- The split's key has this bit.
  under : ID → Bool → Block m Result → Block m Result
  under i b (gs , g) = (place m ws (or-false (decided i δ)) i ≐ bit b) ∷ gs , g

  -- `ε` is what is decided on the way, and `f` the fuel that is left. The conditions speak of `δ`.
  funded  : Nat → Decisions → Plan A → List (Block m Result)
  fundedC : Maybe Bool → Nat → Decisions → ID → Plan A → Plan A → List (Block m Result)
  funded f ε (block n ks gs g) = if-paid (within (need n ε ks) f) (carried m ws δ n ks gs , λ ρ → g (draws n (assigned m ws δ ρ) ks))
  funded f ε (split i p q)     = fundedC (decided i ε) f ε i p q
  fundedC (just false) f       ε i p q = funded f ε p
  fundedC (just true)  f       ε i p q = funded f ε q
  fundedC nothing      zero    ε i p q = []
  fundedC nothing      (suc f) ε i p q = map (under i false) (funded f ((i , false) ∷ ε) p) ++ map (under i true) (funded f ((i , true) ∷ ε) q)

  -- Earlier decisions and repeated keys, once for each block
  consistent-block : Block m Result → Block m Result
  consistent-block (gs , g) = told m δ ws ++ gs , g

  blocks-of : Nat → Plan A → List (Block m Result)
  blocks-of f p = map consistent-block (funded f δ p)

  result-of : Bits m × Result → Bits m × A
  result-of (ρ , g) = ρ , g ρ
