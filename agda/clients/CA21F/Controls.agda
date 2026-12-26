{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA21F, closed cases with results written by hand, and wrong accounts refuted.
module CA21F.Controls where

open import Kics.Base
open import Kics.Bag using (Dec ; yes ; no)
open import Kics.Runtime using (ID ; Tree ; Decisions ; ret ; fail ; choice)
open import CA14C.Program using (Keys ; Bits ; map ; select)
open import CA19B.Plan using (tree)
open import CA20C.Ends using (Kind ; won ; ends ; outcome-of)
open import CA20C.Partition using (Covers)
open import CA20C.Order using (assignments ; by-path ; Ordered)
open import CA20C.Assign using (assigned ; fate)
open import CA20C.Controls using (x ; y ; z ; xyz ; three ; three-unordered ; skipping ; again)
open import CA21F.Paid
open import CA21F.Exact

private variable
  A : Set

said : Dec A → Bool
said (yes _) = true
said (no _)  = false

-- The decision for a request, by the paid splits
in-order : (m : Nat) → Keys m → Nat → Decisions → Tree A → Bool
in-order m ws f δ t = said (literal? m ws f δ t)

------------------------------------------------------------------------
-- 1. The review's three bits. The wrong split is the second on its path.

three-said : (in-order 3 xyz 0 [] (tree three) ≡ true) × (in-order 3 xyz 1 [] (tree three) ≡ true)
           × (in-order 3 xyz 2 [] (tree three) ≡ false) × (in-order 3 xyz 3 [] (tree three) ≡ false)
three-said = refl , refl , refl , refl

-- The lists themselves say the same.
three-listed : (by-path 3 xyz [] (ends 0 [] (tree three)) ≡ assignments 3 xyz []) × (by-path 3 xyz [] (ends 1 [] (tree three)) ≡ assignments 3 xyz [])
             × (by-path 3 xyz [] (ends 2 [] (tree three)) ≡ assignments 3 xyz [] → ⊥)
three-listed = refl , refl , λ ()

-- Wrong: at zero fuel the whole tree must be `Ordered`.
Ordered-needed : Set
Ordered-needed = (f : Nat) (t : Tree Nat) → by-path 3 xyz [] (ends f [] t) ≡ assignments 3 xyz [] → Ordered 3 xyz [] t
not-ordered-needed : Ordered-needed → ⊥
not-ordered-needed h = three-unordered (h 0 (tree three) refl)

------------------------------------------------------------------------
-- 2. A skipped key, and what mends it

skipped : (in-order 3 xyz 1 [] (tree skipping) ≡ true) × (in-order 3 xyz 2 [] (tree skipping) ≡ false)
skipped = refl , refl

-- The key goes to the end of the request, or it was decided before.
mended : (in-order 3 (x , z , y , tt) 2 [] (tree skipping) ≡ true) × (in-order 3 xyz 2 ((y , true) ∷ []) (tree skipping) ≡ true)
mended = refl , refl

-- A preset that leaves only one branch: with x true the wrong split comes first.
preset : (in-order 3 xyz 1 ((x , false) ∷ []) (tree three) ≡ true) × (in-order 3 xyz 1 ((x , true) ∷ []) (tree three) ≡ false)
       × (in-order 3 xyz 0 ((x , true) ∷ []) (tree three) ≡ true)
preset = refl , refl , refl

-- `again` draws x twice, and the request names it twice. The second time costs nothing.
repeated : (in-order 2 (x , x , tt) 1 [] (tree again) ≡ true) × (in-order 3 (x , x , y , tt) 2 [] (tree again) ≡ true) × (in-order 2 (y , x , tt) 1 [] (tree again) ≡ false)
repeated = refl , refl , refl

------------------------------------------------------------------------
-- 3. Failures, and a branch that never opens

-- Nothing succeeds, and the lists still differ.
barren : Tree Nat
barren = choice y fail fail
failures : (in-order 2 (x , y , tt) 1 [] barren ≡ false) × (in-order 2 (y , x , tt) 1 [] barren ≡ true)
failures = refl , refl

-- The split on z before y stands where x would have to be true and false.
dead : Tree Nat → Tree Nat
dead t = choice x (choice x (ret 1) t) (ret 2)
never-opened : (t : Tree Nat) → Ordered 3 xyz [] (dead t)
never-opened t = refl , tt , tt

------------------------------------------------------------------------
-- 4. The request need not cover the tree. Where a key is missing, the equality fails by
-- itself as soon as its split is paid for.

uncovered : (in-order 1 (x , tt) 1 [] (tree three) ≡ true) × (in-order 1 (x , tt) 2 [] (tree three) ≡ false)
uncovered = refl , refl

not-covered : Covers 1 (x , tt) [] (tree three) → ⊥
not-covered (_ , ((inl _ , ()) , _) , _)
not-covered (_ , ((inr () , _) , _) , _)

------------------------------------------------------------------------
-- 5. What a caller of the successes sees. One split on y, while x comes first.

wins : Kind A → Bool
wins (won _) = true
wins _       = false

xy : Keys 2
xy = x , y , tt

kind-of : Nat → Tree Nat → Bits 2 → Kind Nat
kind-of f t ρ = snd (fate (assigned 2 xy [] ρ) f [] t)

winners : Nat → Tree Nat → List (Bits 2) → List (Bits 2)
winners f t = select λ ρ → wins (kind-of f t ρ)

results : Nat → Tree Nat → List (Bits 2) → List (Maybe Nat)
results f t = map λ ρ → outcome-of (kind-of f t ρ)

path-order table : Nat → Tree Nat → List (Bits 2)
path-order f t = by-path 2 xy [] (ends f [] t)
table f t = assignments 2 xy []

-- The failures hide it: `10` and `01` are exchanged, and `01` failed.
one-side : Tree Nat
one-side = choice y (ret 7) fail
rows-hidden : (winners 1 one-side (path-order 1 one-side) ≡ (false , false , tt) ∷ (true , false , tt) ∷ [])
            × (winners 1 one-side (table 1 one-side) ≡ (false , false , tt) ∷ (true , false , tt) ∷ [])
            × (in-order 2 xy 1 [] one-side ≡ false)
rows-hidden = refl , refl , refl

-- Without a failure the rows show it, and equal values hide it again.
both-sides : Tree Nat
both-sides = choice y (ret 7) (ret 7)
values-hidden : (results 1 both-sides (path-order 1 both-sides) ≡ results 1 both-sides (table 1 both-sides))
              × (winners 1 both-sides (path-order 1 both-sides) ≡ winners 1 both-sides (table 1 both-sides) → ⊥)
values-hidden = refl , λ ()

-- Different values show it.
apart : Tree Nat
apart = choice y (ret 1) (ret 2)
values-differ : (results 1 apart (path-order 1 apart) ≡ just 1 ∷ just 1 ∷ just 2 ∷ just 2 ∷ []) × (results 1 apart (table 1 apart) ≡ just 1 ∷ just 2 ∷ just 1 ∷ just 2 ∷ [])
values-differ = refl , refl

Winners-suffice Values-suffice : Set
Winners-suffice = (f : Nat) (t : Tree Nat) → winners f t (path-order f t) ≡ winners f t (table f t) → Paid 2 xy f [] t
Values-suffice  = (f : Nat) (t : Tree Nat) → results f t (path-order f t) ≡ results f t (table f t) → Paid 2 xy f [] t
not-winners : Winners-suffice → ⊥
not-winners h with h 1 one-side refl
... | () , _
not-values : Values-suffice → ⊥
not-values h with h 1 both-sides refl
... | () , _

------------------------------------------------------------------------
-- 6. A request of 64 keys is decided without its 2^64 rows.

private
  next : ID → ID
  next []          = false ∷ []
  next (false ∷ i) = true ∷ i
  next (true ∷ i)  = false ∷ next i

binary : Nat → ID
binary zero    = []
binary (suc n) = next (binary n)

wide : (n : Nat) → Nat → Keys n
wide zero    k = tt
wide (suc n) k = binary k , wide n (suc k)

first-two first-third : Tree Nat
first-two   = choice (binary 0) (ret 1) (choice (binary 1) (ret 2) (ret 3))
first-third = choice (binary 0) (ret 1) (choice (binary 2) (ret 2) (ret 3))

wide-said : (in-order 64 (wide 64 0) 2 [] first-two ≡ true) × (in-order 64 (wide 64 0) 2 [] first-third ≡ false) × (in-order 64 (wide 64 0) 1 [] first-third ≡ true)
wide-said = refl , refl , refl
