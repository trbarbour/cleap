{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA14A, closed cases with numbers written by hand.
module CA14A.Controls where

open import Kics.Base
open import Kics.Bag using (sym; trans; cong)
open import Kics.Runtime
open import CA12A.Layers
open import CA14A.Harmless
open import CA14A.Stable
open import CA14A.Bound using (bound)

a b c : ID
a = []
b = left []
c = right []

-- A state of the search, as an outcome
seen : {A : Set} → State A → Outcome A
seen s = outcome (found s) (finished (waiting s))

------------------------------------------------------------------------
-- 1. Nothing waits

ended : Tree Nat
ended = choice a (ret 7) fail

ended-at-1 : layers 1 (start [] ended) ≡ state (7 ∷ []) []
ended-at-1 = refl
ended-settled : Settled (layers 1 (start [] ended))
ended-settled = at-the-end tt

------------------------------------------------------------------------
-- 2. A success, and only failures after it

wasted : Tree Nat
wasted = choice a (ret 7) (choice b fail (choice c fail fail))

wasted-at-1 : seen (layers 1 (start [] wasted)) ≡ outcome (7 ∷ []) cut
wasted-at-1 = refl
wasted-harmless : Harmless (Left 1 [] wasted)
wasted-harmless = (λ ()) , (λ { (inl ()) ; (inr ()) }) , tt
wasted-settled : Settled (layers 1 (start [] wasted))
wasted-settled = failures-only tt wasted-harmless

-- The answers are settled at 1, and the search ends at 3. Evidence isn't exhaustion.
wasted-later : (seen (resume 0 (layers 1 (start [] wasted))) ≡ outcome (7 ∷ []) cut)
             × (seen (resume 1 (layers 1 (start [] wasted))) ≡ outcome (7 ∷ []) exhausted)
wasted-later = refl , refl
wasted-always : (gs : List Nat) → found (resumes gs (layers 1 (start [] wasted))) ≡ 7 ∷ []
wasted-always gs = fst (all-final gs (layers 1 (start [] wasted)) wasted-harmless)

------------------------------------------------------------------------
-- 3. A second copy of an answer that is there already

twin : Tree Nat
twin = choice a (ret 7) (choice b (ret 7) fail)

twin-lists : (answers (ranked 1 [] twin) ≡ 7 ∷ []) × (answers (ranked 2 [] twin) ≡ 7 ∷ 7 ∷ [])
twin-lists = refl , refl

-- As sets the answers at 1 are final, at every larger budget.
twin-as-set : (g : Nat) {v : Nat} → v ∈ found (resume g (layers 1 (start [] twin))) → v ∈ found (layers 1 (start [] twin))
twin-as-set zero    (inl e)       = inl e
twin-as-set zero    (inr (inl e)) = inl e
twin-as-set (suc g) (inl e)       = inl e
twin-as-set (suc g) (inr (inl e)) = inl e

-- By position they aren't, and there is no certificate.
twin-harmful : Harmless (Left 1 [] twin) → ⊥
twin-harmful (h , _) = h refl

------------------------------------------------------------------------
-- 4. The decision on the way in counts

-- `a` is asked for again below itself.
again : Tree Nat
again = choice a (choice a fail (ret 5)) (choice a fail (ret 5))

again-at-0 : layers 0 (start [] again) ≡ state [] (item ((a , false) ∷ []) (choice a fail (ret 5)) ∷ item ((a , true) ∷ []) (choice a fail (ret 5)) ∷ [])
again-at-0 = refl

-- One subtree waits twice. With `a` left it holds nothing. With `a` right it holds 5,
-- which is free there, and is returned by the smallest resume.
again-left : Barren ((a , false) ∷ []) (choice a fail (ret 5))
again-left ()
again-right : Barren ((a , true) ∷ []) (choice a fail (ret 5)) → ⊥
again-right h = h refl
again-resumed : resume 0 (layers 0 (start [] again)) ≡ state (5 ∷ []) []
again-resumed = refl

-- Under no decision at all the left copy would look harmful.
again-forgotten : Barren [] (choice a fail (ret 5)) → ⊥
again-forgotten h = h (inr refl)

------------------------------------------------------------------------
-- 5. The first success after a cut, at exactly one more unit

-- 7 costs 1, and 8 costs 3. `resume g` after budget f is budget f + g + 1.
later : Tree Nat
later = choice a (ret 7) (choice b (choice c fail (ret 8)) fail)

later-after-1 : (seen (resume 0 (layers 1 (start [] later))) ≡ outcome (7 ∷ []) cut)
              × (seen (resume 1 (layers 1 (start [] later))) ≡ outcome (7 ∷ 8 ∷ []) exhausted)
later-after-1 = refl , refl
later-after-2 : (seen (layers 2 (start [] later)) ≡ outcome (7 ∷ []) cut) × (seen (resume 0 (layers 2 (start [] later))) ≡ outcome (7 ∷ 8 ∷ []) exhausted)
later-after-2 = refl , refl
later-harmful : (Harmless (Left 1 [] later) → ⊥) × (Harmless (Left 2 [] later) → ⊥)
later-harmful = (λ { (h , _) → h (inr refl) }) , λ { (_ , h , _) → h refl }

-- The bound is the budget that would end the search: silence at a smaller one shows nothing.
later-bound : (bound (Left 1 [] later) ≡ 1) × (found (layers 0 (Left 1 [] later)) ≡ [])
later-bound = refl , refl

------------------------------------------------------------------------
-- The depth-first search meets answers in another order, and is settled alike.

wasted-searched : (m : Nat) → 1 ≤ m → 7 ∷ [] ≡ answers (search m [] wasted)
wasted-searched = same-searched 1 [] wasted wasted-harmless
