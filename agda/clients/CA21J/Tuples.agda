{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA21J, the part that runs. The different values of some selected bits, over all answers
-- of the runtime's search. The bits are decided one after another. Each time the answers are
-- asked, by CA20E's count, whether any completion is left. A value is given once, however many
-- answers and private completions have it. Nothing is listed but the result. No proof is here.
module CA21J.Tuples where

open import Kics.Base
open import Kics.Bag using (each)
open import Kics.Runtime using (Outcome ; outcome ; answers ; status)
open import CA13H.Language using (Var ; Val ; look ; _is_ ; Problem)
open import CA15B.Link using (Keys)
open import CA15D.Rows using (map)
open import CA19D.Spec using (Search ; Branch ; branch ; locals ; lifted ; Tagged ; outer)
open import CA20E.Count using (Found ; runtime) renaming (completions to completions-of)

-- Which bits: any of the k that the caller sees and of the n common ones. The newest is last,
-- as in a valuation. A bit may be selected twice.
Selection : Nat → Nat → Set
Selection w zero    = ⊤
Selection w (suc j) = Selection w j × Var w

-- What the selection shows of a total row, and of a tagged completion
picked : (w j : Nat) → Selection w j → Val w → Val j
picked w zero    s       θ = tt
picked w (suc j) (s , x) θ = picked w j s θ , look w θ x

tuple-of : (n k j : Nat) → Selection (k + n) j → Tagged n k → Val j
tuple-of n k j s (_ , w) = picked (k + n) j s (outer w)

------------------------------------------------------------------------
-- An answer with more conditions on the bits outside its alternative

asked : {n k : Nat} → Problem (k + n) → Found n k → Found n k
asked ds (σ , (v , branch m cs)) = σ , (v , branch m (lifted m ds ++ cs))

positive : Nat → Bool
positive zero    = false
positive (suc _) = true

-- Is a completion left? The first answer that has one ends the question.
any-left : (n k : Nat) → Problem k → Problem (k + n) → List (Found n k) → Bool
any-left n k cs ds []       = false
any-left n k cs ds (z ∷ zs) = positive (completions-of n k cs (asked ds z)) || any-left n k cs ds zs

only-if : {A : Set} → Bool → List A → List A
only-if true  xs = xs
only-if false xs = []

two-bits : List Bool
two-bits = false ∷ true ∷ []

tuples : (n k j : Nat) → Selection (k + n) j → Problem k → Problem (k + n) → List (Found n k) → List (Val j)
tuples n k zero    s       cs ds zs = only-if (any-left n k cs ds zs) (tt ∷ [])
tuples n k (suc j) (s , x) cs ds zs = only-if (any-left n k cs ds zs) (each two-bits λ b → map (_, b) (tuples n k j s cs (x is b ∷ ds) zs))

-- The result of a run, with its status beside it. A cut says that tuples may be missing.
tuples-now : (n k j : Nat) → Keys n → Nat → Selection (k + n) j → Problem k → Search n k → Outcome (Val j)
tuples-now n k j key f s cs t = by (runtime n k key f t)
  where
  by : Outcome (Found n k) → Outcome (Val j)
  by (outcome zs st) = outcome (tuples n k j s cs [] zs) st
