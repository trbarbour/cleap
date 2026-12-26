{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA22E, closed cases with results written by hand, and wrong pages.
module CA22E.Controls where

open import Kics.Base
open import Kics.Bag using (trans ; sym ; cong)
open import Kics.Runtime
open import CA14C.Program
open import CA14C.Project using (size)
open import CA18D.Word using (need)
open import CA19B.Plan
open import CA20B.Shared
open import CA20B.Plans
open import CA22E.Plans
open import CA22E.Prefix
open import CA22E.Work

a b : ID
a = false ∷ []
b = true ∷ []

-- The page, and what it cost: looks, prices, solver calls, rows made, rows read
first-of : Nat → Nat → Plan Nat → Page Nat
first-of k f p = paged rows-B k f [] p
costs : Nat → Nat → Plan Nat → Cost
costs k f p = snd (charged rows-B k f [] p)

------------------------------------------------------------------------
-- 1. A quota of zero looks at nothing, not even at a plan of 2^200 blocks.

zero-quota : (first-of 0 9 (full 200 []) ≡ page [] filled) × (costs 0 9 (full 200 []) ≡ free)
zero-quota = refl , refl

------------------------------------------------------------------------
-- 2. A success, and then a cut. The other side needs two units.

then-cut : Plan Nat
then-cut = split a (always 7) (one-bit b)

one-asked : first-of 1 1 then-cut ≡ page (7 ∷ []) filled
one-asked = refl
two-asked : (first-of 2 1 then-cut ≡ page (7 ∷ []) (ended 0 cut)) × (first-of 2 2 then-cut ≡ page (7 ∷ 0 ∷ []) filled) × (first-of 9 2 then-cut ≡ page (7 ∷ 0 ∷ 1 ∷ []) (ended 5 exhausted))
two-asked = refl , refl , refl

-- The cut may lie on the left. It is told if the end is reached, and the page shows it in no other way.
cut-first : Plan Nat
cut-first = split a (one-bit b) (always 7)
left-cut : (first-of 1 1 cut-first ≡ page (7 ∷ []) filled) × (first-of 2 1 cut-first ≡ page (7 ∷ []) (ended 0 cut))
left-cut = refl , refl

------------------------------------------------------------------------
-- 3. Nothing on the right. One answer is cheap. To say that there is no other costs the whole side.

one-of-lonely : (first-of 1 9 (lonely 3) ≡ page (7 ∷ []) filled) × (costs 1 9 (lonely 3) ≡ cost 1 1 1 1 1)
one-of-lonely = refl , refl
all-of-lonely : (first-of 2 9 (lonely 3) ≡ page (7 ∷ []) (ended 0 exhausted)) × (costs 2 9 (lonely 3) ≡ cost 8 9 9 1 1)
all-of-lonely = refl , refl

------------------------------------------------------------------------
-- 4. A sibling with 2^200 blocks that isn't reached

beside-huge : (first-of 1 300 (lopsided 200) ≡ page (7 ∷ []) filled) × (costs 1 300 (lopsided 200) ≡ cost 1 1 1 1 1)
beside-huge = refl , refl

------------------------------------------------------------------------
-- 5. A block is made as a whole, also if one row is read.

wide-block : (first-of 1 6 (wide 6 []) ≡ page (0 ∷ []) filled) × (costs 1 6 (wide 6 []) ≡ cost 0 1 1 64 1)
wide-block = refl , refl

-- Repeated values stay, in the solver's order.
repeated : (first-of 3 9 (full 1 []) ≡ page (0 ∷ 1 ∷ 0 ∷ []) filled) × (first-of 5 9 (full 1 []) ≡ page (0 ∷ 1 ∷ 0 ∷ 1 ∷ []) (ended 0 exhausted))
repeated = refl , refl

------------------------------------------------------------------------
-- 6. What a filled page doesn't say

Shows : Status → Set
Shows s = (k f : Nat) (p : Plan Nat) → stop (first-of k f p) ≡ filled → status (search f [] (tree p)) ≡ s

-- Neither that the search was exhausted, nor that it was cut
filled-not-exhausted : Shows exhausted → ⊥
filled-not-exhausted h with h 1 1 then-cut refl
... | ()
filled-not-cut : Shows cut → ⊥
filled-not-cut h with h 1 9 (always 7) refl
... | ()

-- Neither that these are all answers, nor that there is another one
MeansAll MeansMore : Set
MeansAll  = (k f : Nat) (p : Plan Nat) → stop (first-of k f p) ≡ filled → front (first-of k f p) ≡ answers (search f [] (tree p))
MeansMore = (k f : Nat) (p : Plan Nat) → stop (first-of k f p) ≡ filled → suc k ≤ size (answers (search f [] (tree p)))
filled-not-all : MeansAll → ⊥
filled-not-all h with cong size (h 1 9 (one-bit a) refl)
... | ()
filled-not-more : MeansMore → ⊥
filled-not-more h = h 1 9 (always 7) refl

-- The smallest pair of plans with one page and two truths
one-page : (first-of 1 1 (always 7) ≡ first-of 1 1 then-cut) × (search 1 [] (tree (always 7)) ≡ outcome (7 ∷ []) exhausted) × (search 1 [] (tree then-cut) ≡ outcome (7 ∷ []) cut)
one-page = refl , refl , refl

------------------------------------------------------------------------
-- 7. Wrong walks. The first gives the right side the whole quota. The second drops a cut that lies
-- on the left. The third calls a full page the end.

module Wrong (go-on : Nat → Nat → Nat) (keep : Status → Status) (full-is : Stop) where

  wrong-behind : List Nat → Status → Page Nat → Page Nat
  wrong-behind xs s (page ys t) = page (xs ++ ys) (worse (keep s) t)

  walk-on : Nat → Page Nat → (Nat → Page Nat) → Page Nat
  walk-on k (page xs filled)      rest = page xs filled
  walk-on k (page xs (ended j s)) rest = wrong-behind xs s (rest (go-on k (suc j)))

  go : Nat → Nat → Decisions → Plan Nat → Page Nat
  go k f δ (block n ks gs g) = paged rows-B k f δ (block n ks gs g)
  go k f δ (split i p q)     = by (decided i δ) f
    where
    by : Maybe Bool → Nat → Page Nat
    by (just false) f       = go k f δ p
    by (just true)  f       = go k f δ q
    by nothing      zero    = page-of k (outcome [] cut)
    by nothing      (suc f) = walk-on k (go k f ((i , false) ∷ δ) p) λ j → go j f ((i , true) ∷ δ) q

  wrong : Nat → Nat → Plan Nat → Page Nat
  wrong k f p = told (go k f [] p)
    where
    told : Page Nat → Page Nat
    told (page xs filled) = page xs full-is
    told P                = P

rest-only whole-again : Nat → Nat → Nat
rest-only   k j = j
whole-again k j = k
as-it-is forgotten : Status → Status
as-it-is  s = s
forgotten s = exhausted

Works : (Nat → Nat → Plan Nat → Page Nat) → Set
Works w = (k f : Nat) (p : Plan Nat) → w k f p ≡ page-of k (search f [] (tree p))

quota-again : Works (Wrong.wrong whole-again as-it-is filled) → ⊥
quota-again w with cong (λ P → size (front P)) (w 2 9 (split a (always 7) (one-bit b)))
... | ()
cut-dropped : Works (Wrong.wrong rest-only forgotten filled) → ⊥
cut-dropped w with cong (λ P → is-cut (stop P)) (w 2 1 cut-first)
  where
  is-cut : Stop → Bool
  is-cut (ended _ cut) = true
  is-cut _             = false
... | ()
full-as-end : Works (Wrong.wrong rest-only as-it-is (ended 0 exhausted)) → ⊥
full-as-end w with cong (λ P → is-filled (stop P)) (w 1 1 then-cut)
  where
  is-filled : Stop → Bool
  is-filled filled = true
  is-filled _      = false
... | ()
