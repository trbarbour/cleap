{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA38P: what CA37A and CA37Q need to know about the landed selection, in public words only. There is one statement for each of the three landed
-- functions. Nothing here or in CA38P.Route names a private definition of CA35B or CA36A.
module CA38P.Statements where

open import Agda.Builtin.Nat using (_-_; _==_)
open import Kics.Base
open import CA31A.Stock using (Answer) renaming (yes to says-yes; no to says-no)
open import CA34A.Asked using (Question; x-is; y-below-x) renaming (Said to Answers)
open import CA35B.Depths using (not; every; keeps; propose)
open import CA35B.Language
open import CA36A.Select
open import CA36A.Wider

-- A guard's pair, and the names beside it
Pair-and-names : Set
Pair-and-names = Nat × Nat × Answers

or-else : {A : Set} → Maybe A → Maybe A → Maybe A
or-else (just a) _ = just a
or-else nothing  m = m

at : (u v : Nat) → Maybe Answers → Maybe Pair-and-names
at u v (just l) = just (u , v , l)
at u v nothing  = nothing

------------------------------------------------------------------------
-- 1. `names?` gives a list of the proposed answers, if the proposal passes the test.

listed : {H : Condition} {b : Nat} → Named H b ⊎ No-names H b → Maybe Answers
listed (inl n) = just (list n)
listed (inr _) = nothing

-- "No" is `true`, as in the runtime.
in-front-of : Question → Maybe Bool → Answers → Answers
in-front-of q nothing      l = l
in-front-of q (just false) l = (q , says-yes) ∷ l
in-front-of q (just true)  l = (q , says-no) ∷ l

answers : (Nat → Question) → (Nat → Maybe Bool) → Nat → Answers → Answers
answers q f zero    l = l
answers q f (suc n) l = in-front-of (q n) (f n) (answers q f n l)

equal? : Bool → Bool → Bool
equal? true  b = b
equal? false b = not b

module _ (H : Condition) (b : Nat) where

  has-y : Nat → Bool
  has-y x = not (every x λ y → not (H x y))

  about-first about-second : Nat → Maybe Bool
  about-first  = propose b (_== b) λ _ k → has-y (b - k)
  about-second = propose b has-y λ x k → H x (x - k)

  proposed-list : Answers
  proposed-list = answers (λ k → x-is (b - k)) about-first b (answers y-below-x about-second b [])

  passes : Bool
  passes = every b λ x → every x λ y → equal? (keeps about-first b (b - x) && keeps about-second x (x - y)) (H x y)

  if-it-passes : Bool → Maybe Answers
  if-it-passes true  = just proposed-list
  if-it-passes false = nothing

  Names-found : Set
  Names-found = listed (names? H b) ≡ if-it-passes passes

------------------------------------------------------------------------
-- 2. After a refusal `from-plan` takes the first exclusion of the request that works.

planned : {r : Request} {b : Nat} → Selected r b → Maybe Pair-and-names
planned (inl (by-guard u v _ n _ _ , _)) = just (u , v , list n)
planned (inl (by-names _ , _))           = nothing
planned (inl (no-way _ , _))             = nothing
planned (inr _)                          = nothing

module _ (r : Request) (b : Nat) where

  first-exclusion : Request → Maybe Pair-and-names
  first-exclusion []                 = nothing
  first-exclusion (not-both u v ∷ l) = or-else (at u v (listed (names? (meant (without u v r)) b))) (first-exclusion l)
  first-exclusion (_ ∷ l)            = first-exclusion l

  Guard-found : Set
  Guard-found = (un : No-names (meant r) b) → planned (from-plan r b (no-way un)) ≡ first-exclusion r

------------------------------------------------------------------------
-- 3. Without names `decide` takes the first unwanted pair that works.

first-of : {A : Set} → Nat → (Nat → Maybe A) → Maybe A
first-of zero    h = h 0
first-of (suc m) h = or-else (h 0) (first-of m λ i → h (suc i))

beside-it : {H : Condition} {b : Nat} {P : Set} → Named H b ⊎ Single H b ⊎ P → Maybe Pair-and-names
beside-it (inl _)                                = nothing
beside-it (inr (inl (single-guard u v _ _ n))) = just (u , v , list n)
beside-it (inr (inr _))                          = nothing

module _ (H : Condition) (b : Nat) where

  if-unwanted : (u v : Nat) → Bool → Maybe Pair-and-names
  if-unwanted u v true  = nothing
  if-unwanted u v false = at u v (listed (names? (or-pair u v H) b))

  Pair-found : Set
  Pair-found = No-names H b → beside-it (decide H b) ≡ first-of b λ u → first-of u λ v → if-unwanted u v (H u v)

------------------------------------------------------------------------

record Facts : Set where
  field
    names-found : (H : Condition) (b : Nat) → Names-found H b
    guard-found : (r : Request) (b : Nat) → Guard-found r b
    pair-found  : (H : Condition) (b : Nat) → Pair-found H b
open Facts public
