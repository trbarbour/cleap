{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA10A, both of CA8's queries: two budgets, and the search against the source's
-- own list. The general statements hold for every number, fuel and score.
module CA10A.Examples where

open import Kics.Base
open import Kics.Runtime using (outcome; answers; status; Exhausted; exhausted; cut)
open import Meaning.Demand using (Val)
open import Meaning.Answers using (results)
open import Search.Programs using (Query; up-to; two-zeros; type; result)
open import Search.Sources using (source-of)
open import CA9C.Observers using (Monoid; Commutative; fold; how-many)
open import CA10A.Answers
open import CA10A.FromSearch
open import CA10A.FromSource
open import CA10A.Scores

-- Any two budgets that finish. Neither run is computed again to prove this.
any-fuel : (q : Query) (n k : Nat) → Exhausted (status (result q n)) → Exhausted (status (result q k))
         → {M : Set} (m : Monoid M) → Commutative m → (f : Val (type q) → M) → fold m f (answers (result q n)) ≡ fold m f (answers (result q k))
any-fuel q n k = one-score (searched q n) (searched q k)

as-reference : (q : Query) (n : Nat) → Exhausted (status (result q n))
             → {M : Set} (m : Monoid M) → Commutative m → (f : Val (type q) → M) → fold m f (answers (result q n)) ≡ fold m f (results {type q} (source-of q))
as-reference q n x = one-score (searched q n) (reference (source-of q)) x tt

-- Any budget, also one that is cut: what was returned has its places in the reference.
in-reference : (q : Query) (n : Nat) {v : Val (type q)} → v ∈ answers (result q n) → v ∈ results {type q} (source-of q)
in-reference q n = part-of (searched q n) (reference (source-of q)) tt

-- The runs, by hand. The comparisons above apply to the finished ones.
_ : result (up-to 2) 1 ≡ outcome (2 ∷ []) cut
_ = refl
_ : result (up-to 2) 2 ≡ outcome (2 ∷ 1 ∷ 0 ∷ []) exhausted
_ = refl
_ : result (up-to 2) 7 ≡ outcome (2 ∷ 1 ∷ 0 ∷ []) exhausted
_ = refl
_ : results {type (up-to 2)} (source-of (up-to 2)) ≡ 2 ∷ 1 ∷ 0 ∷ []
_ = refl
_ : result two-zeros 0 ≡ outcome [] cut
_ = refl
_ : result two-zeros 1 ≡ outcome ((0 , 0) ∷ (0 , 0) ∷ []) exhausted
_ = refl
_ : result two-zeros 4 ≡ outcome ((0 , 0) ∷ (0 , 0) ∷ []) exhausted
_ = refl
_ : results {type two-zeros} (source-of two-zeros) ≡ (0 , 0) ∷ (0 , 0) ∷ []
_ = refl
_ : how-many (results {type two-zeros} (source-of two-zeros)) ≡ 2
_ = refl

-- Two budgets of each query, and one absence that needs no run of more fuel.
two-budgets : {M : Set} (m : Monoid M) → Commutative m → (f : Nat → M) → fold m f (answers (result (up-to 2) 2)) ≡ fold m f (answers (result (up-to 2) 7))
two-budgets = any-fuel (up-to 2) 2 7 tt tt
two-zeros-budgets : {M : Set} (m : Monoid M) → Commutative m → (f : Nat × Nat → M) → fold m f (answers (result two-zeros 1)) ≡ fold m f (answers (result two-zeros 4))
two-zeros-budgets = any-fuel two-zeros 1 4 tt tt
