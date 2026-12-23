{-# OPTIONS --safe --cubical-compatible #-}

-- Faults put in by hand, and the answers written by hand that find them. The
-- faults that a refusal finds are in test/refused.
module Link.Faults where

open import Kics.Base
open import Kics.Source
open import Kics.Lift using (_≡ᵇ_; liftFun)
open import Kics.Runtime
open import Kics.Examples
open import Meaning.Demand
open import Meaning.Answers using (results)
import Meaning.Contract as C

numbers : Natᴸ → List Nat
numbers n = fst (runAll (observeNat n))

------------------------------------------------------------------------
-- Why two recursive calls are refused. The generator can lift this declaration,
-- so it is available outside `certify`. A reader that took both calls for the
-- one recursive result would give it the term `one-result`, with other answers.

freshCalls : Nat → Nat
freshCalls zero    = coin
freshCalls (suc n) = freshCalls n + fresh (freshCalls n)

unquoteDecl freshCallsᴸ = liftFun Γ₂ (quote freshCalls) freshCallsᴸ

one-result : Exp (∅ ▸ nat) nat
one-result = rec (var here) C.coin (call C.plus (ε ▹ var here ▹ var here))

two-evaluations : numbers (freshCallsᴸ [] (sucᴸ zeroᴸ)) ≡ 0 ∷ 1 ∷ 1 ∷ 2 ∷ []
two-evaluations = refl
one-evaluation : results (call one-result (ε ▹ C.# 1)) ≡ 0 ∷ 2 ∷ []
one-evaluation = refl

------------------------------------------------------------------------
-- A wrong body under the right type. The answers that `twice` must give at 0 and
-- 1 are written here, and nothing generated is asked for them. (Entered in the
-- registry it would be refused: test/refused/ChangedBody.agda.)

twice-answers : (Supply → Natᴸ → Natᴸ) → List Nat × List Nat
twice-answers f = numbers (f [] zeroᴸ) , numbers (f [] (sucᴸ zeroᴸ))

wrongTwiceᴸ : Supply → Natᴸ → Natᴸ
wrongTwiceᴸ s zeroᴸ           = zeroᴸ
wrongTwiceᴸ s (sucᴸ n)        = sucᴸ (wrongTwiceᴸ (left (left (left s))) n)
wrongTwiceᴸ s (choiceᴺ i l r) = choiceᴺ i (wrongTwiceᴸ s l) (wrongTwiceᴸ s r)
wrongTwiceᴸ s failᴺ           = failᴺ

twice-right : twice-answers twiceᴸ ≡ ((0 ∷ []) , (2 ∷ []))
twice-right = refl
twice-wrong : twice-answers wrongTwiceᴸ ≡ ((0 ∷ []) , (1 ∷ []))
twice-wrong = refl
one-instead : twice-answers oneᴸ ≡ ((1 ∷ []) , (1 ∷ []))
one-instead = refl

------------------------------------------------------------------------
-- Observers of pairs. Three rows decide, and each fault below fails one of them.

PairObserver : Set
PairObserver = Pairᴸ → Tree (Nat × Nat)

sameAnswers : List (Nat × Nat) → List (Nat × Nat) → Bool
sameAnswers [] [] = true
sameAnswers ((a , b) ∷ xs) ((c , d) ∷ ys) = (a ≡ᵇ c) && (b ≡ᵇ d) && sameAnswers xs ys
sameAnswers _ _ = false

asks : PairObserver → Pairᴸ → List (Nat × Nat) → Bool
asks observe p vs = sameAnswers (fst (runAll (observe p))) vs

record Rows : Set where
  constructor rows
  field
    in-order second-fails two-choices : Bool

judge : PairObserver → Rows
judge observe = rows
  (asks observe (pairᴸ zeroᴸ (sucᴸ zeroᴸ)) ((0 , 1) ∷ []))
  (asks observe (pairᴸ zeroᴸ failᴺ) [])
  (asks observe (pairᴸ (choiceᴺ (false ∷ []) zeroᴸ (sucᴸ zeroᴸ)) (choiceᴺ (true ∷ []) zeroᴸ (sucᴸ zeroᴸ)))
    ((0 , 0) ∷ (0 , 1) ∷ (1 , 0) ∷ (1 , 1) ∷ []))

_ : judge observePair ≡ rows true true true
_ = refl

-- A choice or a failure of the pair itself passes through every one of them.
reading : (Natᴸ → Natᴸ → Tree (Nat × Nat)) → PairObserver
reading k (pairᴸ a b)     = k a b
reading k (choiceᴾ i l r) = choice i (reading k l) (reading k r)
reading k failᴾ           = fail

swaps-fields reads-first-twice skips-second : PairObserver
swaps-fields      = reading λ a b → observeNat b >>=ᵀ λ x → observeNat a >>=ᵀ λ y → ret (x , y)
reads-first-twice = reading λ a b → observeNat a >>=ᵀ λ x → observeNat a >>=ᵀ λ y → ret (x , y)
skips-second      = reading λ a b → observeNat a >>=ᵀ λ x → ret (x , 1)

_ : judge swaps-fields ≡ rows false true true
_ = refl
_ : judge reads-first-twice ≡ rows false false false
_ = refl
_ : judge skips-second ≡ rows true false false
_ = refl
