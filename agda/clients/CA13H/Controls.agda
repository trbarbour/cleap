{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA13H, closed cases with expected results written by hand.
module CA13H.Controls where

open import Kics.Base
open import Kics.Bag using (sym; trans; cong)
open import CA13H.Language
open import CA13H.Store
open import CA13H.Brute
open import CA13H.Enumerate
open import CA13H.Query

-- `x` is older than `y`, and `y` older than `z`.
x₂ y₂ : Var 2
x₂ = inr (inl tt)
y₂ = inl tt

x y z : Var 3
x = inr (inr (inl tt))
y = inr (inl tt)
z = inl tt

pattern pair a b     = (tt , a) , b
pattern triple a b c = ((tt , a) , b) , c

-- What a problem tells of one unknown. A contradiction is no reply.
data Heard : Set where
  heard : Reply → Heard
  none  : Heard

hear : (n : Nat) → Problem n → Var n → Heard
hear n cs v with solve n cs
... | nothing = none
... | just σ  = heard (ask n σ v)

------------------------------------------------------------------------
-- 1. An alias carries a bit both ways, however it was written and whichever of the
-- two is bound, before or after

forwards : (hear 2 (x₂ ≐ y₂ ∷ x₂ is true ∷ []) y₂ ≡ heard (known true)) × (hear 2 (y₂ ≐ x₂ ∷ x₂ is true ∷ []) y₂ ≡ heard (known true))
forwards = refl , refl

backwards : (hear 2 (x₂ ≐ y₂ ∷ y₂ is true ∷ []) x₂ ≡ heard (known true)) × (hear 2 (y₂ ≐ x₂ ∷ y₂ is true ∷ []) x₂ ≡ heard (known true))
backwards = refl , refl

bound-first : (hear 2 (x₂ is true ∷ x₂ ≐ y₂ ∷ []) y₂ ≡ heard (known true)) × (hear 2 (y₂ is true ∷ x₂ ≐ y₂ ∷ []) x₂ ≡ heard (known true))
bound-first = refl , refl

by-difference : (hear 2 (x₂ ≢ y₂ ∷ x₂ is true ∷ []) y₂ ≡ heard (known false)) × (hear 2 (x₂ ≢ y₂ ∷ y₂ is true ∷ []) x₂ ≡ heard (known false))
by-difference = refl , refl

------------------------------------------------------------------------
-- 2. Contradictions that no two constraints show

chain : Problem 3
chain = x ≐ y ∷ y ≐ z ∷ x ≢ z ∷ []

chain-found : (solve 3 chain ≡ nothing) × (brute 3 chain ≡ [])
chain-found = refl , refl

-- Without any one of them there are solutions.
chain-minimal : (brute 3 (y ≐ z ∷ x ≢ z ∷ []) ≡ triple false true true ∷ triple true false false ∷ [])
              × (brute 3 (x ≐ y ∷ x ≢ z ∷ []) ≡ triple false false true ∷ triple true true false ∷ [])
              × (brute 3 (x ≐ y ∷ y ≐ z ∷ []) ≡ triple false false false ∷ triple true true true ∷ [])
chain-minimal = refl , refl , refl

-- Three unknowns can't all be different: there are two bits.
all-different : solve 3 (x ≢ y ∷ y ≢ z ∷ x ≢ z ∷ []) ≡ nothing
all-different = refl

itself : (solve 2 (x₂ ≢ x₂ ∷ []) ≡ nothing) × (solve 2 (x₂ ≐ x₂ ∷ []) ≡ just (start 2))
itself = refl , refl

------------------------------------------------------------------------
-- 3. A constraint that follows from the others changes nothing, not even the text

redundant : (solve 3 (x ≐ y ∷ y ≐ z ∷ x ≐ z ∷ z ≐ x ∷ []) ≡ solve 3 (x ≐ y ∷ y ≐ z ∷ []))
          × (solve 2 (x₂ is true ∷ x₂ is true ∷ []) ≡ solve 2 (x₂ is true ∷ []))
redundant = refl , refl

------------------------------------------------------------------------
-- 4. Two stores that agree on each unknown and differ on the pair. This is the
-- correlation that a table of single unknowns loses.

equal different : Store 2
equal     = start 1 , just (false , just (inl tt))
different = start 1 , just (true  , just (inl tt))

come-from : (solve 2 (x₂ ≐ y₂ ∷ []) ≡ just equal) × (solve 2 (x₂ ≢ y₂ ∷ []) ≡ just different)
come-from = refl , refl

each-open : (v : Var 2) → (ask 2 equal v ≡ unresolved) × (ask 2 different v ≡ unresolved)
each-open (inl _)       = refl , refl
each-open (inr (inl _)) = refl , refl

joint : (listed 2 equal ≡ pair false false ∷ pair true true ∷ []) × (listed 2 different ≡ pair false true ∷ pair true false ∷ [])
joint = refl , refl

marginals-dont-decide : ((σ τ : Store 2) → ((v : Var 2) → ask 2 σ v ≡ ask 2 τ v) → (vs : View 2) → can 2 σ vs ≡ can 2 τ vs) → ⊥
marginals-dont-decide h = no (h equal different (λ v → trans (fst (each-open v)) (sym (snd (each-open v)))) ((x₂ , true) ∷ (y₂ , true) ∷ []))
  where
  no : true ≡ false → ⊥
  no ()

-- One unknown for sixteen: the store has an entry each, and two models. It is asked
-- without listing any valuation. `all-one` ties each unknown to the next older one.
all-one : (n : Nat) → Store (suc n)
all-one zero    = tt , nothing
all-one (suc n) = all-one n , just (false , just (inl tt))

oldest : (n : Nat) → Var (suc n)
oldest zero    = inl tt
oldest (suc n) = inr (oldest n)

two-models : models 16 (all-one 15) ≡ 2
two-models = refl

ends-tied : (ask 16 (all-one 15) (inl tt) ≡ unresolved)
          × (can 16 (all-one 15) ((inl tt , true) ∷ (oldest 15 , true) ∷ []) ≡ true)
          × (can 16 (all-one 15) ((inl tt , true) ∷ (oldest 15 , false) ∷ []) ≡ false)
ends-tied = refl , refl , refl

------------------------------------------------------------------------
-- 5. Open, contradictory and stopped are three things

open-unknown : hear 2 (x₂ is true ∷ []) y₂ ≡ heard unresolved
open-unknown = refl
no-solution : hear 2 (x₂ is true ∷ x₂ is false ∷ []) y₂ ≡ none
no-solution = refl

-- The same stop with the same store. More budget finds a solution for the one, and
-- shows that the other has none.
fine broken : Problem 2
fine   = x₂ ≐ y₂ ∷ x₂ is true ∷ y₂ is true  ∷ []
broken = x₂ ≐ y₂ ∷ x₂ is true ∷ y₂ is false ∷ []

bothTrue : Store 2
bothTrue = (tt , just (true , nothing)) , just (false , just (inl tt))

stops : (run 2 2 (start 2) fine ≡ stopped bothTrue (y₂ is true ∷ [])) × (run 2 2 (start 2) broken ≡ stopped bothTrue (y₂ is false ∷ []))
stops = refl , refl
goes-on : (run 2 3 (start 2) fine ≡ solved bothTrue) × (run 2 3 (start 2) broken ≡ contradictory)
goes-on = refl , refl

-- A contradiction is reported at a budget that doesn't reach the last constraint.
early : run 2 2 (start 2) (x₂ is true ∷ x₂ is false ∷ x₂ ≐ y₂ ∷ []) ≡ contradictory
early = refl

------------------------------------------------------------------------
-- 6. Hiding `y`, whether it is open or tied

hidden : (hide 1 1 (start 2) ≡ start 1) × (hide 1 1 equal ≡ start 1) × (hide 1 1 bothTrue ≡ (tt , just (true , nothing)))
hidden = refl , refl , refl

------------------------------------------------------------------------
-- 7. Outside the fragment. `x or y` has three models of the four, and no store has
-- exactly these. So a disjunction needs another store, or a choice.

Or : Val 2 → Set
Or (pair false b) = b ≡ true
Or (pair true  b) = ⊤

no-store-for-or : (σ : Store 2) → ((ρ : Val 2) → In 2 ρ σ ⇔ Or ρ) → ⊥
no-store-for-or ((tt , nothing) , nothing) h = no (fst (h (pair false false)) ((tt , tt) , tt))
  where
  no : false ≡ true → ⊥
  no ()
no-store-for-or ((tt , just (p , nothing)) , d) h =
  apart (snd (fst (snd (h (pair false true)) refl))) (snd (fst (snd (h (pair true true)) tt)))
  where
  apart : {b : Bool} → false ≡ b → true ≡ b → ⊥
  apart refl ()
no-store-for-or ((tt , nothing) , just f) h =
  apart (snd (snd (h (pair true false)) tt)) (snd (snd (h (pair true true)) tt))
  where
  apart : {b : Bool} → false ≡ b → true ≡ b → ⊥
  apart refl ()
