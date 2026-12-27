{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA28H, closed cases with results written by hand, for all four selections, and two
-- wrong shortcuts refuted.
module CA28H.Controls where

open import Kics.Base
open import Kics.Runtime using (ID ; Tree ; Decisions ; ret ; choice)
open import CA14C.Program using (Keys ; Bits ; map)
open import CA19B.Plan using (Route ; tree)
open import CA20C.Controls using (x ; y ; z ; row ; xyz ; again)
open import CA20C.Ends using (ends)
open import CA21G.Controls using (first ; wide)
open import CA22G.Exact using (mapped)
open import CA22G.Success using (rest)
open import CA22H.Index using (Index ; start)
open import CA22H.Exact using (member)
open import CA24L.Controls using (second-first)
open import CA25F.Controls using (gaps ; crossed-wide)
open import CA25F.Select using (Won ; Path ; paths ; pick)
open import CA28H.Factors

private variable
  A B : Set

-- Neither replaced, the counts, the marks, both
four : (Way → Way → B) → List B
four g = g scanned scanned ∷ g indexed scanned ∷ g scanned indexed ∷ g indexed indexed ∷ []

fourfold : B → List B
fourfold b = b ∷ b ∷ b ∷ b ∷ []

results : (m : Nat) → Keys m → Nat → Decisions → Tree A → Nat → List (List (Maybe A))
results m ws f δ t n = four λ c p → map (λ k → mapped (λ s → snd (snd s)) (chosen c p m ws f δ t k)) (first n)

------------------------------------------------------------------------
-- 1. After x the two sides draw y and z in opposite orders. One path skips z.

in-order : results 3 xyz 3 [] gaps 7 ≡ fourfold (just 0 ∷ just 2 ∷ just 2 ∷ just 5 ∷ just 6 ∷ just 7 ∷ nothing ∷ [])
in-order = refl

-- The second row of the path that skips z, whole
skipped : four (λ c p → chosen c p 3 xyz 3 [] gaps 2) ≡ fourfold (just (row false true true , (x , false) ∷ (y , true) ∷ [] , 2))
skipped = refl

-- A miss: the number just past the end, and one far past it
missed : four (λ c p → chosen c p 3 xyz 3 [] gaps 6 , chosen c p 3 xyz 3 [] gaps 1000) ≡ fourfold (nothing , nothing)
missed = refl

-- x was decided before. Its bit is there, and its position is marked as not open.
preset : (four (λ c p → chosen c p 3 xyz 2 ((x , true) ∷ []) gaps 0) ≡ fourfold (just (row true false true , (z , true) ∷ (y , false) ∷ [] , 5)))
       × (marks 3 xyz (start 3 xyz ((x , true) ∷ [])) ≡ (false , true , true , tt))
preset = refl , refl

-- y is requested twice, and the tree draws x twice. Only the first y is open.
repeated : (four (λ c p → chosen c p 3 (y , x , y , tt) 1 [] (tree again) 2) ≡ fourfold (just ((true , false , true , tt) , (x , false) ∷ [] , (false , false))))
         × (marks 3 (y , x , y , tt) (start 3 (y , x , y , tt) []) ≡ (true , true , false , tt))
repeated = refl , refl

-- The request leaves y out, which the tree draws. The four still agree.
uncovered : results 1 (x , tt) 1 [] second-first 5 ≡ fourfold (just 1 ∷ just 2 ∷ just 1 ∷ just 2 ∷ nothing ∷ [])
uncovered = refl

-- 64 keys, and the tree draws the last one first
wide-ends : four (λ c p → map (λ k → mapped (λ s → snd (snd s)) (chosen c p 64 (wide 64 0) 2 [] crossed-wide k)) (4611686018427387903 ∷ 4611686018427387904 ∷ 13835058055282163711 ∷ 13835058055282163712 ∷ []))
          ≡ fourfold (just 0 ∷ just 1 ∷ just 3 ∷ nothing ∷ [])
wide-ends = refl

------------------------------------------------------------------------
-- 2. Wrong: a path drops one power for each key on its route. A drawn key that wasn't requested
-- then takes rows away. If the request covers the tree, this is right.

each-draw : List Nat → Route → List Nat
each-draw ss []      = ss
each-draw ss (_ ∷ r) = each-draw (rest ss) r

recounted : (List Nat → Route → List Nat) → List Nat → List (Path A) → List (Path A)
recounted g ss []                  = []
recounted g ss ((r , v , _) ∷ cs) = (r , v , g ss r) ∷ recounted g ss cs

by-draws : (m : Nat) → Keys m → Nat → Decisions → List Nat → Tree A → Nat → Maybe (Won m A)
by-draws m ws f δ ss t k = pick m δ ws (recounted each-draw ss (paths m ws δ (ends f δ t))) k

not-by-draws : by-draws 1 (x , tt) 1 [] (2 ∷ 1 ∷ []) second-first 0 ≡ chosen indexed scanned 1 (x , tt) 1 [] second-first 0 → ⊥
not-by-draws ()

by-draws-neighbour : by-draws 2 (x , y , tt) 1 [] (4 ∷ 2 ∷ 1 ∷ []) second-first 1 ≡ chosen indexed scanned 2 (x , y , tt) 1 [] second-first 1
by-draws-neighbour = refl

-- Wrong: a mark says only that the key wasn't decided before the search. A key that is requested
-- twice is then open twice. Without repeated names, this is right.
undecided : (m : Nat) → Keys m → Index → Bits m
undecided zero    _        t = tt
undecided (suc m) (i , is) t = member i t , undecided m is t

by-undecided : (m : Nat) → Keys m → Nat → Decisions → Tree A → Nat → Maybe (Won m A)
by-undecided m ws f δ t k = picked m δ ws (undecided m ws (start m ws δ)) (paths m ws δ (ends f δ t)) k

not-by-undecided : by-undecided 3 (y , x , y , tt) 1 [] (tree again) 0 ≡ chosen scanned indexed 3 (y , x , y , tt) 1 [] (tree again) 0 → ⊥
not-by-undecided ()

by-undecided-neighbour : by-undecided 2 (y , x , tt) 1 [] (tree again) 1 ≡ chosen scanned indexed 2 (y , x , tt) 1 [] (tree again) 1
by-undecided-neighbour = refl
