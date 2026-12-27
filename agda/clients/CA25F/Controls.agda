{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA25F, closed cases with results written by hand, and two wrong selectors refuted.
module CA25F.Controls where

open import Kics.Base
open import Kics.Bag using (each)
open import Kics.Runtime using (Tree ; Decisions ; ret ; fail ; choice)
open import CA14C.Program using (Keys ; map)
open import CA19B.Plan using (tree)
open import CA20C.Controls using (x ; y ; z ; row ; xyz ; mixed ; again)
open import CA21G.Controls using (binary ; first ; wide)
open import CA22G.Exact using (mapped)
open import CA23P.Select using () renaming (selected to path-selected)
open import CA24L.Controls using (xy ; second-first ; first-only)
open import CA25F.Select
open import CA25F.Exact using (successes ; unnumbered)

private variable
  A : Set

-- The results of the first `n` numbers
results : (m : Nat) → Keys m → Nat → Decisions → Tree A → Nat → List (Maybe A)
results m ws f δ t n = map (λ k → mapped (λ s → snd (snd s)) (selected m ws f δ t k)) (first n)

------------------------------------------------------------------------
-- 1. After x the two sides draw y and z in opposite orders, and two rows fail. A result is
-- the number that its row has among all eight; both rows of the path that skips z have 2.

gaps : Tree Nat
gaps = choice x (choice y (choice z (ret 0) fail) (ret 2))
                (choice z (choice y fail (ret 6)) (choice y (ret 5) (ret 7)))

in-order : results 3 xyz 3 [] gaps 7 ≡ just 0 ∷ just 2 ∷ just 2 ∷ just 5 ∷ just 6 ∷ just 7 ∷ nothing ∷ []
in-order = refl

-- By path, 6 comes before 5.
by-path-differs : map (λ k → mapped (λ s → snd (snd (unnumbered s))) (path-selected 3 xyz 3 [] gaps k)) (first 7)
                ≡ just 0 ∷ just 2 ∷ just 2 ∷ just 6 ∷ just 5 ∷ just 7 ∷ nothing ∷ []
by-path-differs = refl

-- The row between them, with the route of its path, z before y, and the last one
whole : (selected 3 xyz 3 [] gaps 3 ≡ just (row true false true , (x , true) ∷ (z , true) ∷ (y , false) ∷ [] , 5))
      × (selected 3 xyz 3 [] gaps 2 ≡ just (row false true true , (x , false) ∷ (y , true) ∷ [] , 2))
      × (selected 3 xyz 3 [] gaps 5 ≡ just (row true true true , (x , true) ∷ (z , true) ∷ (y , true) ∷ [] , 7))
whole = refl , refl , refl

-- Successes with given first bits: all, 0, 1, 10, 11, 110, and four bits for three keys
prefixes : map (counted 3 xyz 3 [] gaps) ([] ∷ (false ∷ []) ∷ (true ∷ []) ∷ (true ∷ false ∷ []) ∷ (true ∷ true ∷ []) ∷ (true ∷ true ∷ false ∷ []) ∷ (true ∷ true ∷ true ∷ true ∷ []) ∷ [])
         ≡ 6 ∷ 3 ∷ 3 ∷ 1 ∷ 2 ∷ 1 ∷ 0 ∷ []
prefixes = refl

-- Another request, another order: z first
z-first : results 3 (z , y , x , tt) 3 [] gaps 6 ≡ just 0 ∷ just 2 ∷ just 6 ∷ just 5 ∷ just 2 ∷ just 7 ∷ []
z-first = refl

-- The table without the other rows, computed
present : Maybe A → List A
present (just s) = s ∷ []
present nothing  = []

as-filtered : successes 3 xyz 3 [] gaps ≡ each (first 6) λ k → present (selected 3 xyz 3 [] gaps k)
as-filtered = refl

------------------------------------------------------------------------
-- 2. Little fuel, repeated keys, decided keys, no success

-- With two units only the path that skips z has won.
stopped : (results 3 xyz 2 [] gaps 3 ≡ just 2 ∷ just 2 ∷ nothing ∷ []) × (counted 3 xyz 2 [] gaps (true ∷ []) ≡ 0)
stopped = refl , refl

-- The review's plan: failures, successes and a halted path
three-ends : (results 3 xyz 2 [] (tree mixed) 3 ≡ just 2 ∷ just 2 ∷ nothing ∷ []) × (results 3 xyz 3 [] (tree mixed) 4 ≡ just 2 ∷ just 2 ∷ just 3 ∷ nothing ∷ [])
three-ends = refl , refl

-- The request names y twice, and the tree draws x twice. The bits of y agree.
repeated : (selected 3 (y , x , y , tt) 1 [] (tree again) 2 ≡ just ((true , false , true , tt) , (x , false) ∷ [] , (false , false)))
         × (selected 3 (y , x , y , tt) 1 [] (tree again) 4 ≡ nothing)
         × (map (counted 3 (y , x , y , tt) 1 [] (tree again)) ((true ∷ []) ∷ (true ∷ true ∷ true ∷ []) ∷ (true ∷ true ∷ false ∷ []) ∷ []) ≡ 2 ∷ 1 ∷ 0 ∷ [])
repeated = refl , refl , refl

-- x was decided: its bit is there, and it isn't on a route.
preset : (selected 3 xyz 2 ((x , true) ∷ []) gaps 0 ≡ just (row true false true , (z , true) ∷ (y , false) ∷ [] , 5))
       × (results 3 xyz 2 ((x , true) ∷ []) gaps 4 ≡ just 5 ∷ just 6 ∷ just 7 ∷ nothing ∷ [])
preset = refl , refl

none-won : (results 3 xyz 0 [] gaps 2 ≡ nothing ∷ nothing ∷ []) × (results {A = Nat} 2 xy 1 [] (choice x fail fail) 1 ≡ nothing ∷ [])
none-won = refl , refl

------------------------------------------------------------------------
-- 3. Without coverage: the request leaves y out. Both paths fit each row, so each row is
-- there twice. CA24L's table reads y as false and has each row once.

uncovered : (results 1 (x , tt) 1 [] second-first 5 ≡ just 1 ∷ just 2 ∷ just 1 ∷ just 2 ∷ nothing ∷ [])
          × (map (λ s → snd (snd s)) (successes 1 (x , tt) 1 [] second-first) ≡ 1 ∷ 1 ∷ [])
uncovered = refl , refl

------------------------------------------------------------------------
-- 4. Wrong: the k-th success of the paths, by CA23P. Two keys are enough.

By-path-right : Set
By-path-right = (t : Tree Nat) (k : Nat) → mapped unnumbered (path-selected 2 xy 1 [] t k) ≡ selected 2 xy 1 [] t k
not-by-path : By-path-right → ⊥
not-by-path h with h second-first 1
... | ()

by-path-neighbour : (mapped unnumbered (path-selected 2 xy 1 [] first-only 1) ≡ selected 2 xy 1 [] first-only 1) × (mapped unnumbered (path-selected 2 xy 1 [] second-first 0) ≡ selected 2 xy 1 [] second-first 0)
by-path-neighbour = refl , refl

-- Wrong: count below a bit of the request as if the key had been decided before. The tree's
-- draw of that key is then free, and with little fuel there are too many successes.
as-decided : {m : Nat} → Keys (suc m) → Nat → Decisions → Tree A → Bool → Nat
as-decided {m = m} (i , is) f δ t b = total (won-paths m is f ((i , b) ∷ δ) t)

both-keys : Tree Nat
both-keys = choice x (choice y (ret 0) (ret 1)) (choice y (ret 2) (ret 3))

As-decided-right : Set
As-decided-right = (f : Nat) → as-decided xy f [] both-keys false ≡ counted 2 xy f [] both-keys (false ∷ [])
not-as-decided : As-decided-right → ⊥
not-as-decided h with h 1
... | ()

as-decided-neighbour : (as-decided xy 0 [] both-keys false ≡ counted 2 xy 0 [] both-keys (false ∷ [])) × (as-decided xy 2 [] both-keys false ≡ counted 2 xy 2 [] both-keys (false ∷ []))
as-decided-neighbour = refl , refl

------------------------------------------------------------------------
-- 5. A request of 64 keys, computed inside Agda. The first and the last key are drawn, the
-- last one first, and three quarters of the rows win: 13,835,058,055,282,163,712 of them.

crossed-wide : Tree Nat
crossed-wide = choice (binary 63) (choice (binary 0) (ret 0) (ret 1)) (choice (binary 0) fail (ret 3))

results-at : Nat → Maybe Nat
results-at k = mapped (λ s → snd (snd s)) (selected 64 (wide 64 0) 2 [] crossed-wide k)

wide-ends : (counted 64 (wide 64 0) 2 [] crossed-wide [] ≡ 13835058055282163712)
          × (results-at 4611686018427387903 ≡ just 0) × (results-at 4611686018427387904 ≡ just 1) × (results-at 4611686018427387905 ≡ just 3)
          × (results-at 13835058055282163711 ≡ just 3) × (results-at 13835058055282163712 ≡ nothing)
wide-ends = refl , refl , refl , refl , refl , refl
