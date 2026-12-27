{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA26G, closed cases with results written by hand, and wrong accounts refuted.
module CA26G.Controls where

open import Kics.Base
open import Kics.Runtime using (ID ; Tree ; Decisions ; ret ; fail ; choice)
open import CA14C.Program using (Keys ; map)
open import CA19B.Plan using (tree)
open import CA20C.Controls using (x ; y ; z ; xyz ; again)
open import CA20C.Ends using (Kind ; won ; lost ; halted)
open import CA24L.Controls using (opposed ; xy)
open import CA24L.Slice using (table)
open import CA26G.Update

private variable
  A : Set

-- From the start: the updates between `f` and `f + g`, and the rows that are halted again
settle grow : (m : Nat) → Keys m → (f g : Nat) → Decisions → Tree A → List (Change A)
settle m ws f g δ t = updates m ws δ g (stops f δ t)
grow   m ws f g δ t = longer m ws δ g (stops f δ t)

-- Without the routes
results : List (Change A) → List (Nat × Kind A)
results = map λ u → fst u , snd (snd u)

------------------------------------------------------------------------
-- 1. Two sides that draw y and z in opposite orders. The numbers are those of the request, in
-- the order of the paths. Each result is the number of its row.

last-unit : results (settle 3 xyz 2 1 [] opposed)
  ≡ (0 , won 0) ∷ (1 , won 1) ∷ (2 , won 2) ∷ (3 , won 3) ∷ (4 , won 4) ∷ (6 , won 6) ∷ (5 , won 5) ∷ (7 , won 7) ∷ []
last-unit = refl

-- No progress: nothing is settled, though all routes get longer. The next unit then settles all.
no-progress : (settle 3 xyz 1 1 [] opposed ≡ [])
            × (map fst (grow 3 xyz 1 1 [] opposed) ≡ 0 ∷ 1 ∷ 2 ∷ 3 ∷ 4 ∷ 6 ∷ 5 ∷ 7 ∷ [])
            × (updates 3 xyz [] 1 (further 1 (stops 1 [] opposed)) ≡ settle 3 xyz 2 1 [] opposed)
no-progress = refl , refl , refl

-- No new unit: nothing is settled, and the halted rows keep their routes.
no-unit : (settle 3 xyz 1 0 [] opposed ≡ []) × (patched (grow 3 xyz 1 0 [] opposed) 0 (table 3 xyz 1 [] opposed) ≡ table 3 xyz 1 [] opposed)
no-unit = refl , refl

------------------------------------------------------------------------
-- 2. A single late winner. The side with x false is finished at once and isn't kept.

late : Tree Nat
late = choice x (ret 1) (choice y fail (choice z fail (ret 9)))

late-kept : (map route (stops 1 [] late) ≡ ((x , true) ∷ []) ∷ []) × (map route (stops 2 [] late) ≡ ((x , true) ∷ (y , true) ∷ []) ∷ []) × (stops 3 [] late ≡ [])
late-kept = refl , refl , refl

late-steps : (settle 3 xyz 1 1 [] late ≡ (4 , (x , true) ∷ (y , false) ∷ [] , lost) ∷ (5 , (x , true) ∷ (y , false) ∷ [] , lost) ∷ [])
           × (settle 3 xyz 2 1 [] late ≡ (6 , (x , true) ∷ (y , true) ∷ (z , false) ∷ [] , lost) ∷ (7 , (x , true) ∷ (y , true) ∷ (z , true) ∷ [] , won 9) ∷ [])
           × (settle 3 xyz 3 5 [] late ≡ [])
late-steps = refl , refl , refl

is-won : Kind A → Bool
is-won (won _) = true
is-won lost    = false
is-won halted  = false

only-winner : changes is-won 3 xyz [] 2 (stops 1 [] late) ≡ (7 , (x , true) ∷ (y , true) ∷ (z , true) ∷ [] , won 9) ∷ []
only-winner = refl

-- The old table with the updates has the new results. The rows 6 and 7 are halted again.
late-patched : map (λ p → snd (snd p)) (patched (settle 3 xyz 1 1 [] late) 0 (table 3 xyz 1 [] late))
             ≡ won 1 ∷ won 1 ∷ won 1 ∷ won 1 ∷ lost ∷ lost ∷ halted ∷ halted ∷ []
late-patched = refl

------------------------------------------------------------------------
-- 3. Repeated and decided keys

-- The request names y twice, and the tree draws x twice.
repeated : settle 3 (y , x , y , tt) 0 1 [] (tree again)
  ≡ (0 , (x , false) ∷ [] , won (false , false)) ∷ (2 , (x , false) ∷ [] , won (false , false)) ∷ (1 , (x , true) ∷ [] , won (true , true)) ∷ (3 , (x , true) ∷ [] , won (true , true)) ∷ []
repeated = refl

-- x was decided. So the table has four rows, and one unit less is needed.
preset : settle 3 xyz 1 1 ((x , true) ∷ []) late ≡ (2 , (y , true) ∷ (z , false) ∷ [] , lost) ∷ (3 , (y , true) ∷ (z , true) ∷ [] , won 9) ∷ []
preset = refl

------------------------------------------------------------------------
-- 4. 64 keys. The last unit of a long path settles the last two of 2^64 rows.

key-of : Nat → ID
key-of zero    = []
key-of (suc n) = true ∷ key-of n

span : (m : Nat) → Nat → Keys m
span zero    k = tt
span (suc m) k = key-of k , span m (suc k)

-- Every draw must be true.
all-true : Nat → Nat → Tree Nat
all-true zero    k = ret 5
all-true (suc n) k = choice (key-of k) fail (all-true n (suc k))

long : results (settle 64 (span 64 0) 63 1 [] (all-true 64 0)) ≡ (18446744073709551614 , lost) ∷ (18446744073709551615 , won 5) ∷ []
long = refl

------------------------------------------------------------------------
-- 5. Coverage. The tree draws y, and the request has only x. Then each row completes both paths
-- and is listed twice.

second-draw : Tree Nat
second-draw = choice y (ret 1) (ret 2)

uncovered : (results (settle 1 (x , tt) 0 1 [] second-draw) ≡ (0 , won 1) ∷ (1 , won 1) ∷ (0 , won 2) ∷ (1 , won 2) ∷ [])
          × (results (settle 2 (x , y , tt) 0 1 [] second-draw) ≡ (0 , won 1) ∷ (2 , won 1) ∷ (1 , won 2) ∷ (3 , won 2) ∷ [])
uncovered = refl , refl

------------------------------------------------------------------------
-- 6. Wrong on purpose

-- Whatever got another end is settled. This takes a longer route for a result.
any-change : (m : Nat) → Keys m → (f g : Nat) → Decisions → Tree A → List (Change A)
any-change m ws f g δ t = changes (λ _ → true) m ws δ g (stops f δ t)

not-any-change : any-change 3 xyz 1 1 [] opposed ≡ settle 3 xyz 1 1 [] opposed → ⊥
not-any-change ()

any-change-neighbour : any-change 3 xyz 2 1 [] opposed ≡ settle 3 xyz 2 1 [] opposed
any-change-neighbour = refl

-- The rows are numbered along the paths, from the first new end on. This is right if the tree
-- draws the keys in the order of the request.
along : Nat → List Nat → List Nat
along k []       = []
along k (_ ∷ ns) = k ∷ along (suc k) ns

path-numbers : (m : Nat) → Keys m → (f g : Nat) → Decisions → Tree A → List Nat
path-numbers m ws f g δ t = along 0 (map fst (settle m ws f g δ t))

not-path-numbers : path-numbers 2 xy 0 1 [] second-draw ≡ map fst (settle 2 xy 0 1 [] second-draw) → ⊥
not-path-numbers ()

path-numbers-neighbour : path-numbers 2 (y , x , tt) 0 1 [] second-draw ≡ map fst (settle 2 (y , x , tt) 0 1 [] second-draw)
path-numbers-neighbour = refl
