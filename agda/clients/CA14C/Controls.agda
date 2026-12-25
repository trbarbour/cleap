{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA14C, closed cases with results written by hand. The later ones drop one
-- hypothesis each, and show what goes wrong.
module CA14C.Controls where

open import Kics.Base
open import Kics.Bag using (_≅_; id≅; _∘≅_; _⊎≅_; iso; ∈-++; ∈-one; from)
open import Kics.Runtime
open import CA14C.Program
open import CA14C.Paths
open import CA14C.Order
open import CA14C.Project
open import CA14C.Contract

a b c : ID
a = []
b = false ∷ []
c = true ∷ []

two : Keys 2
two = a , b , tt

two-distinct : Distinct 2 two
two-distinct = (refl , tt) , tt , tt

x y : Term 2
x = var (inl tt)
y = var (inr (inl tt))

⟨_,_⟩ : Bool → Bool → Bits 2
⟨ p , q ⟩ = p , q , tt

row : {n : Nat} → Bits n → Bits n
row ρ = ρ

------------------------------------------------------------------------
-- 1. One condition on two bits, at fuel 2 and at one unit less

unequal : Guards 2
unequal = x ≠ y ∷ []

unequal-models : models 2 unequal ≡ ⟨ false , true ⟩ ∷ ⟨ true , false ⟩ ∷ []
unequal-models = refl
at-two : search 2 [] (program 2 two unequal row) ≡ outcome (⟨ false , true ⟩ ∷ ⟨ true , false ⟩ ∷ []) exhausted
at-two = refl
at-one : search 1 [] (program 2 two unequal row) ≡ outcome [] cut
at-one = refl

------------------------------------------------------------------------
-- 2. No variables. There is one row and no draw, so no fuel is needed.

nothing-drawn : (search 0 [] (program 0 tt (bit true ≐ bit true ∷ []) row) ≡ outcome (tt ∷ []) exhausted)
              × (search 0 [] (program 0 tt (bit true ≐ bit false ∷ []) row) ≡ outcome [] exhausted)
nothing-drawn = refl , refl

------------------------------------------------------------------------
-- 3. A contradiction. That there is no model doesn't tell the status.

contradiction : Guards 2
contradiction = x ≐ y ∷ x ≠ y ∷ []

no-model : models 2 contradiction ≡ []
no-model = refl
contradiction-search : (search 2 [] (program 2 two contradiction row) ≡ outcome [] exhausted)
                     × (search 1 [] (program 2 two contradiction row) ≡ outcome [] cut)
contradiction-search = refl , refl

------------------------------------------------------------------------
-- 4. Returning the first bit only

first-bit : Mask 2
first-bit = true , false , tt

-- Without a condition each value comes twice, once for each value of the hidden bit.
free-copies : answers (search 2 [] (program 2 two [] (see 2 first-bit))) ≡ (false , tt) ∷ (false , tt) ∷ (true , tt) ∷ (true , tt) ∷ []
free-copies = refl
-- `x ≐ true` leaves two copies of `true`, and no other answer.
one-value-twice : answers (search 2 [] (program 2 two (x ≐ bit true ∷ []) (see 2 first-bit))) ≡ (true , tt) ∷ (true , tt) ∷ []
one-value-twice = refl
counted : (completions 2 first-bit (x ≐ bit true ∷ []) (true , tt) ≡ 2) × (completions 2 first-bit (x ≐ bit true ∷ []) (false , tt) ≡ 0)
counted = refl , refl

------------------------------------------------------------------------
-- 5. A draw that is dropped because nobody reads it

-- The same visible answers once, and not twice
undrawn : Tree (Bits 1)
undrawn = program 1 (a , tt) [] row
undrawn-answers : search 2 [] undrawn ≡ outcome ((false , tt) ∷ (true , tt) ∷ []) exhausted
undrawn-answers = refl
-- And it needs less fuel.
undrawn-fuel : (status (search 1 [] undrawn) ≡ exhausted) × (status (search 1 [] (program 2 two [] (see 2 first-bit))) ≡ cut)
undrawn-fuel = refl , refl

------------------------------------------------------------------------
-- 6. A key that is used twice

twice : Keys 2
twice = a , a , tt

not-distinct : Distinct 2 twice → ⊥
not-distinct ((() , _) , _)

-- Two of the four models have a path, and one unit of fuel is enough.
twice-search : search 1 [] (program 2 twice [] row) ≡ outcome (⟨ false , false ⟩ ∷ ⟨ true , true ⟩ ∷ []) exhausted
twice-search = refl
four-models : size (models 2 []) ≡ 4
four-models = refl
lost-model : Derivation [] (program 2 twice [] row) ⟨ false , true ⟩ → ⊥
lost-model (inl ())
lost-model (inr ())
-- `Paths.all-paths` covers this too: the lost row doesn't keep to its own first draw.
lost-row : Fits 2 [] twice ⟨ false , true ⟩ → ⊥
lost-row (() , _)

------------------------------------------------------------------------
-- 7. A branch that is duplicated under a key of its own

doubled : Tree (Bits 1)
doubled = choice c (program 1 (a , tt) [] row) (program 1 (a , tt) [] row)
doubled-answers : answers (search 2 [] doubled) ≡ (false , tt) ∷ (true , tt) ∷ (false , tt) ∷ (true , tt) ∷ []
doubled-answers = refl
-- Two different paths for one row
two-paths : Σ (Derivation [] doubled (false , tt)) λ p → Σ (Derivation [] doubled (false , tt)) λ q → p ≡ q → ⊥
two-paths = inl (inl refl) , inr (inl refl) , λ ()

------------------------------------------------------------------------
-- 8. A key that was decided before the program began

earlier : Decisions
earlier = (a , false) ∷ []
half-the-models : search 1 earlier (program 2 two [] row) ≡ outcome (⟨ false , false ⟩ ∷ ⟨ false , true ⟩ ∷ []) exhausted
half-the-models = refl

------------------------------------------------------------------------
-- 9. A test between the draws

-- `x ≐ true` is tested before `b` is drawn. With enough fuel nothing changes.
early : Tree (Bits 2)
early = choice a fail (choice b (ret ⟨ true , false ⟩) (ret ⟨ true , true ⟩))
late : Tree (Bits 2)
late = program 2 two (x ≐ bit true ∷ []) row
early-late : search 2 [] early ≡ search 2 [] late
early-late = refl
-- If the early test always fails, no draw follows and less fuel is enough.
early-failure : Tree (Bits 2)
early-failure = choice a fail fail
early-status : (search 1 [] early-failure ≡ outcome [] exhausted) × (search 1 [] (program 2 two contradiction row) ≡ outcome [] cut)
early-status = refl , refl

------------------------------------------------------------------------
-- 10. Solvers

reference : Solver
reference = models
reference-in-order : InOrder reference
reference-in-order n gs = refl

backwards : {A : Set} → List A → List A
backwards []       = []
backwards (x ∷ xs) = backwards xs ++ (x ∷ [])

backwards-in : {A : Set} (xs : List A) (v : A) → v ∈ backwards xs ≅ v ∈ xs
backwards-in []       v = id≅
backwards-in (x ∷ xs) v = ∈-++ (backwards xs) ∘≅ (backwards-in xs v ⊎≅ ∈-one) ∘≅
  iso (λ { (inl m) → inr m ; (inr e) → inl e }) (λ { (inl e) → inr e ; (inr m) → inl m })
      (λ { (inl _) → refl ; (inr _) → refl }) (λ { (inl _) → refl ; (inr _) → refl })

-- One that keeps the occurrences and not the order
reversed : Solver
reversed n gs = backwards (models n gs)
reversed-exact : Exact reversed
reversed-exact n gs ρ = backwards-in (models n gs) ρ ∘≅ models-once n gs ρ
reversed-out-of-order : InOrder reversed → ⊥
reversed-out-of-order o = off (o 1 [])
  where
  off : _≡_ {A = List (Bits 1)} ((true , tt) ∷ (false , tt) ∷ []) ((false , tt) ∷ (true , tt) ∷ []) → ⊥
  off ()

-- One that lists only rows whose last bit is `false`: every visible first bit is there, once.
representatives : Solver
representatives zero    gs = models zero gs
representatives (suc n) gs = select (λ ρ → satisfies (suc n) gs ρ && last n ρ) (rows (suc n))
  where
  last : (n : Nat) → Bits (suc n) → Bool
  last zero    (b , _) = flip b
  last (suc n) (_ , ρ) = last n ρ
representatives-lose : map (see 2 first-bit) (representatives 2 []) ≡ (false , tt) ∷ (true , tt) ∷ []
representatives-lose = refl
not-exact : Exact representatives → ⊥
not-exact e = missing (from (e 2 [] ⟨ false , true ⟩) tt)
  where
  missing : ⟨ false , true ⟩ ∈ (⟨ false , false ⟩ ∷ ⟨ true , false ⟩ ∷ []) → ⊥
  missing (inl ())
  missing (inr (inl ()))
  missing (inr (inr ()))
