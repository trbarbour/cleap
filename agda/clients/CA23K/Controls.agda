{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA23K, closed cases with results written by hand, and wrong ways to read a budget.
module CA23K.Controls where

open import Kics.Base
open import Kics.Bag using (cong)
open import Kics.Runtime
open import CA13A.Stream using (Taken ; taken)
open import CA13I.Replay using (Trace ; trace)
open import CA20L.Controls using (size)
open import CA20L.Product using (pair ; pairs)
open import CA23K.Bounded
open import CA23K.Inspect
open import CA23K.Shapes

------------------------------------------------------------------------
-- 1. Two separate lines with two splits each. They have five nodes each, and four comparisons
--    are made. One less of either budget is too little.

one two : Tree Nat
one = line true 2
two = line false 2

exact-budgets : (inspect 10 4 one two ≡ apart 0 0) × (inspect 100 100 one two ≡ apart 90 96)
exact-budgets = refl , refl
too-little : (inspect 9 4 one two ≡ no-looks 0) × (inspect 10 3 one two ≡ no-compares 2)
too-little = refl , refl
nothing-allowed : (inspect 0 9 (ret 1) (ret 2) ≡ no-looks 9) × (inspect 2 0 (ret 1) (ret 2) ≡ apart 0 0)
nothing-allowed = refl , refl

-- The ends of the first tree count, though they have no key. Here the second tree isn't begun.
first-tree-only : inspect 4 9 one two ≡ no-looks 9
first-tree-only = refl

------------------------------------------------------------------------
-- 2. The first line's top key is the last one of the second tree. Nine looks go by before it.

late-key : inspect 100 100 one (late 2) ≡ common (key true 1) 90 94
late-key = refl
not-yet-seen : (inspect 9 100 one (late 2) ≡ no-looks 96) × (inspect 100 5 one (late 2) ≡ no-compares 90)
not-yet-seen = refl , refl

late-pairs : List (Nat × Nat)
late-pairs = (2 , 2) ∷ (2 , 1) ∷ (2 , 0) ∷ (1 , 2) ∷ (1 , 1) ∷ (1 , 100) ∷ (0 , 2) ∷ (0 , 1) ∷ (0 , 100) ∷ []
late-right : (Pairs.bounded 100 100 9 [] one (late 2) ≡ outcome late-pairs exhausted) × (Pairs.bounded 9 100 9 [] one (late 2) ≡ outcome late-pairs exhausted)
           × (Pairs.bounded 100 5 9 [] one (late 2) ≡ outcome late-pairs exhausted) × (Pairs.bounded 0 0 9 [] one (late 2) ≡ outcome late-pairs exhausted)
late-right = refl , refl , refl , refl

-- The product makes up three pairs.
late-wrong : size (answers (pairs 9 [] one (late 2))) ≡ 12
late-wrong = refl

-- Wrong: a budget that ran out is taken for "apart".
trusting-looks trusting-compares : Finding → Bool
trusting-looks (common _ _ _)  = false
trusting-looks (no-compares _) = false
trusting-looks _               = true
trusting-compares (common _ _ _) = false
trusting-compares (no-looks _)   = false
trusting-compares _              = true

ReadsAs : (Finding → Bool) → Set
ReadsAs yes = (b c n : Nat) (t u : Tree Nat) → Pairs.by-finding (yes (inspect b c t u)) n [] t u ≡ search n [] (pair t u)
looks-matter : ReadsAs trusting-looks → ⊥
looks-matter h with cong (λ o → size (answers o)) (h 9 100 9 one (late 2))
... | ()
compares-matter : ReadsAs trusting-compares → ⊥
compares-matter h with cong (λ o → size (answers o)) (h 100 5 9 one (late 2))
... | ()

------------------------------------------------------------------------
-- 3. Both ways give the same decisions, newest first, and the same spare fuel.

short-traces : List (Trace (Nat × Nat))
short-traces = trace (1 , 1) ((y , false) ∷ (x , false) ∷ []) 1 ∷ trace (1 , 0) ((y , true) ∷ (x , false) ∷ []) 1
             ∷ trace (0 , 1) ((y , false) ∷ (x , true) ∷ []) 1 ∷ trace (0 , 0) ((y , true) ∷ (x , true) ∷ []) 1 ∷ []
  where
  x y : ID
  x = key true 0
  y = key false 0
both-traced : (Traces.bounded 6 1 3 [] (line true 1) (line false 1) ≡ outcome short-traces exhausted) × (Traces.bounded 5 1 3 [] (line true 1) (line false 1) ≡ outcome short-traces exhausted)
            × (inspect 6 1 (line true 1) (line false 1) ≡ apart 0 0) × (inspect 5 1 (line true 1) (line false 1) ≡ no-looks 0)
both-traced = refl , refl , refl , refl

-- A cut, with either way
both-cut : (Pairs.bounded 10 4 2 [] one two ≡ outcome ((2 , 2) ∷ []) cut) × (Pairs.bounded 0 0 2 [] one two ≡ outcome ((2 , 2) ∷ []) cut)
both-cut = refl , refl

------------------------------------------------------------------------
-- 4. The fuel isn't a budget for the test. Four units finish this search, and the test needs ten
--    looks. The other way round, one unit of fuel is little and the tree is large.

fuel-is-no-budget : (status (search 4 [] (pair one two)) ≡ exhausted) × (inspect 4 4 one two ≡ no-looks 4)
fuel-is-no-budget = refl , refl

-- 2^200 ends, all of them within the fuel. A test without a budget would read them all.
wide-unread : inspect 50 1000 one (wide 200) ≡ no-looks 910
wide-unread = refl
wide-first : first-pairs 2 50 1000 300 [] one (wide 200) ≡ taken ((2 , 0) ∷ (2 , 1) ∷ []) nothing
wide-first = refl
wide-cut : Pairs.bounded 50 1000 1 [] one (wide 200) ≡ outcome [] cut
wide-cut = refl
-- The same tree on the left: the second tree isn't begun, whatever it is.
wide-left : (u : Tree Nat) → inspect 50 1000 (wide 200) u ≡ no-looks 1000
wide-left u = refl
