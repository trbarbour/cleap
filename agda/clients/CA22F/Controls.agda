{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA22F, closed cases with results written by hand, and wrong tests refuted.
module CA22F.Controls where

open import Kics.Base
open import Kics.Runtime using (Tree ; Decisions ; ret ; fail ; choice ; answers ; search)
open import CA14C.Program using (Keys ; Bits)
open import CA18D.Keyed using (Rising)
open import CA19B.Plan using (tree)
open import CA19B.Table using (follow)
open import CA20C.Ends using (End ; won ; ends)
open import CA20C.Controls using (x ; y ; z ; row ; xyz ; three ; sevens ; mixed)
open import CA20C.Order using (assignments ; by-path)
open import CA22F.Span
open import CA22F.Exact

private variable
  A : Set

rows-at : Nat → Tree A → List (Bits 3)
rows-at f t = successful 3 xyz [] (ends f [] t)

------------------------------------------------------------------------
-- 1. After `x` true, `three` draws `z` and leaves `y` open. So 110 comes before 101.

inversion : (ordered? 3 xyz 2 [] (tree three) ≡ false)
          × (rows-at 2 (tree three) ≡ row false false false ∷ row false false true ∷ row false true false ∷ row false true true
                                    ∷ row true false false ∷ row true true false ∷ row true false true ∷ row true true true ∷ [])
inversion = refl , refl

-- One side of that draw fails. The inversion is gone, though the failed rows are still out of place.
hidden : Tree Nat
hidden = choice x (ret 1) (choice z (ret 2) fail)

hidden-inversion : (ordered? 3 xyz 2 [] hidden ≡ true) × (by-path 3 xyz [] (ends 2 [] hidden) ≡ assignments 3 xyz [] → ⊥)
                 × (rows-at 2 hidden ≡ row false false false ∷ row false false true ∷ row false true false ∷ row false true true ∷ row true false false ∷ row true true false ∷ [])
hidden-inversion = refl , (λ ()) , refl

-- An empty branch between two others. The rows on both sides of it are compared.
middle-inverted middle-in-order : Tree Nat
middle-inverted = choice z (ret 1) (choice x fail (ret 3))
middle-in-order = choice x (ret 1) (choice y fail (ret 3))

empty-middle : (ordered? 3 xyz 2 [] middle-inverted ≡ false) × (ordered? 3 xyz 2 [] middle-in-order ≡ true)
empty-middle = refl , refl

-- An unused key before the drawn one, and after it
one-draw : Tree Nat
one-draw = choice x (ret 1) (ret 2)

unused-key : (ordered? 2 (y , x , tt) 1 [] one-draw ≡ false) × (successful 2 (y , x , tt) [] (ends 1 [] one-draw) ≡ (false , false , tt) ∷ (true , false , tt) ∷ (false , true , tt) ∷ (true , true , tt) ∷ [])
           × (ordered? 2 (x , y , tt) 1 [] one-draw ≡ true)
unused-key = refl , refl , refl

-- If the unused key was decided before, it does no harm.
decided-key : ordered? 2 (y , x , tt) 1 ((y , true) ∷ []) one-draw ≡ true
decided-key = refl

-- Halted rows don't count. With one unit more the inversion is there.
stopped : (ordered? 3 xyz 1 [] (tree three) ≡ true) × (rows-at 1 (tree three) ≡ [])
stopped = refl , refl

mixed-in-order : (ordered? 3 xyz 3 [] (tree mixed) ≡ true) × (rows-at 3 (tree mixed) ≡ row true false false ∷ row true false true ∷ row true true true ∷ [])
mixed-in-order = refl , refl

------------------------------------------------------------------------
-- 2. The order of the results is another matter.

-- A constant result: four times 7, and the rows are out of order.
constant : (answers (search 2 [] (tree sevens)) ≡ 7 ∷ 7 ∷ 7 ∷ 7 ∷ []) × (ordered? 3 xyz 2 [] (tree sevens) ≡ false)
constant = refl , refl

-- Rising results from rows out of order, and falling results from rows in order
rising-results : (answers (search 2 [] (tree three)) ≡ 0 ∷ 1 ∷ 2 ∷ 3 ∷ []) × (ordered? 3 xyz 2 [] (tree three) ≡ false)
rising-results = refl , refl

falling-results : (answers (search 1 [] (choice x (ret 2) (ret 1))) ≡ 2 ∷ 1 ∷ []) × (ordered? 3 xyz 1 [] (choice x (ret 2) (ret 1)) ≡ true)
falling-results = refl , refl

------------------------------------------------------------------------
-- 3. Wrong tests

-- Only ends that stand side by side are compared, so an empty branch separates its neighbours.
side-by-side : (m : Nat) → Keys m → Decisions → List (End A) → Bool
side-by-side m ws δ ((r , won _) ∷ (q , won w) ∷ es) = less? m (edge true m (follow δ r) ws) (edge false m (follow δ q) ws) && side-by-side m ws δ ((q , won w) ∷ es)
side-by-side m ws δ (_ ∷ es)                         = side-by-side m ws δ es
side-by-side m ws δ []                               = true

Side-by-side-enough : Set
Side-by-side-enough = (t : Tree Nat) → side-by-side 3 xyz [] (ends 2 [] t) ≡ true → Rising 3 (rows-at 2 t)
not-side-by-side : Side-by-side-enough → ⊥
not-side-by-side h with snd (exact 3 xyz 2 [] middle-inverted) (h middle-inverted refl)
... | ()

-- Where every branch succeeds it is right.
side-by-side-neighbour : (side-by-side 3 xyz [] (ends 2 [] (tree three)) ≡ false) × (side-by-side 3 xyz [] (ends 1 [] one-draw) ≡ true)
side-by-side-neighbour = refl , refl

-- Only the first rows are compared.
first-rows : (m : Nat) → Keys m → Decisions → List (End A) → Bool
first-rows m ws δ es = go nothing es
  where
  go : Maybe (Bits m) → List (End _) → Bool
  go before   []                 = true
  go nothing  ((r , won _) ∷ es) = go (just (edge false m (follow δ r) ws)) es
  go (just ρ) ((r , won _) ∷ es) = less? m ρ (edge false m (follow δ r) ws) && go (just (edge false m (follow δ r) ws)) es
  go before   (_ ∷ es)           = go before es

First-rows-enough : Set
First-rows-enough = (ws : Keys 2) (t : Tree Nat) → first-rows 2 ws [] (ends 1 [] t) ≡ true → Rising 2 (successful 2 ws [] (ends 1 [] t))
not-first-rows : First-rows-enough → ⊥
not-first-rows h with snd (exact 2 (y , x , tt) 1 [] one-draw) (h (y , x , tt) one-draw refl)
... | ()

first-rows-neighbour : (first-rows 2 (x , y , tt) [] (ends 1 [] one-draw) ≡ true) × (first-rows 3 xyz [] (ends 2 [] middle-inverted) ≡ true)
first-rows-neighbour = refl , refl

-- The results rise exactly if the rows do. Both directions are wrong, see part 2.
no-more : Nat → Nat → Bool
no-more zero    n       = true
no-more (suc m) zero    = false
no-more (suc m) (suc n) = no-more m n

up : List Nat → Bool
up []           = true
up (a ∷ [])     = true
up (a ∷ b ∷ as) = no-more a b && up (b ∷ as)

Results-tell : Set
Results-tell = (f : Nat) (t : Tree Nat) → up (answers (search f [] t)) ≡ ordered? 3 xyz f [] t
not-results-tell : Results-tell → ⊥
not-results-tell h with h 2 (tree three)
... | ()

------------------------------------------------------------------------
-- 4. The list itself, for comparison: every row is made, and each one compared with the next.

climbs : (m : Nat) → List (Bits m) → Bool
climbs m []           = true
climbs m (ρ ∷ [])     = true
climbs m (ρ ∷ ω ∷ ρs) = less? m ρ ω && climbs m (ω ∷ ρs)
