{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA28D, closed cases with results written by hand, and wrong accounts refuted.
module CA28D.Controls where

open import Kics.Base
open import Kics.Runtime using (ID ; Tree ; Decisions ; ret ; fail ; choice)
open import CA14C.Program using (Keys ; map)
open import CA19B.Plan using (tree)
open import CA20C.Controls using (x ; y ; z ; xyz ; again)
open import CA20C.Ends using (End ; Kind ; won ; lost ; halted)
open import CA24L.Controls using (opposed)
open import CA24L.Slice using (table)
open import CA26G.Controls using (late ; results ; key-of ; span ; all-true ; second-draw)
open import CA26G.Update using (Stop ; stops ; route ; Change ; new-ends ; patched)
open import CA28D.Fused
open import CA28D.Exact using (put-in)

private variable
  A : Set

-- What a caller sees of each increase: the new ends, and the routes of the paths that are kept
seen : List (News A) → List (List (End A) × List (List (ID × Bool)))
seen = map λ n → new n , map route (kept n)

------------------------------------------------------------------------
-- 1. A late winner, with one increase after the other. The unit that changes nothing is a real
-- member of the sequence.

late-steps : seen (sequence (0 ∷ 1 ∷ 1 ∷ 5 ∷ []) (stops 1 [] late))
  ≡ ([]                                                                                                       , ((x , true) ∷ []) ∷ [])
  ∷ (((x , true) ∷ (y , false) ∷ [] , lost) ∷ []                                                              , ((x , true) ∷ (y , true) ∷ []) ∷ [])
  ∷ (((x , true) ∷ (y , true) ∷ (z , false) ∷ [] , lost) ∷ ((x , true) ∷ (y , true) ∷ (z , true) ∷ [] , won 9) ∷ [] , [])
  ∷ ([] , [])
  ∷ []
late-steps = refl

-- A longer halt: two increases give no result, and only the routes grow. The third settles all rows.
-- The rows with a result and the rows with a longer route are never in one list.
long-halt : map (λ n → results (new-rows 3 xyz [] n) , map fst (route-only 3 xyz [] n)) (sequence (1 ∷ 1 ∷ 1 ∷ []) (stops 0 [] opposed))
  ≡ ([] , 0 ∷ 1 ∷ 2 ∷ 3 ∷ 4 ∷ 5 ∷ 6 ∷ 7 ∷ [])
  ∷ ([] , 0 ∷ 1 ∷ 2 ∷ 3 ∷ 4 ∷ 6 ∷ 5 ∷ 7 ∷ [])
  ∷ ((0 , won 0) ∷ (1 , won 1) ∷ (2 , won 2) ∷ (3 , won 3) ∷ (4 , won 4) ∷ (6 , won 6) ∷ (5 , won 5) ∷ (7 , won 7) ∷ [] , [])
  ∷ []
long-halt = refl

-- The old table with the changes of each increase
late-table : map (λ p → snd (snd p)) (put-in 3 xyz [] (sequence (1 ∷ 0 ∷ 1 ∷ []) (stops 1 [] late)) (table 3 xyz 1 [] late))
           ≡ won 1 ∷ won 1 ∷ won 1 ∷ won 1 ∷ lost ∷ lost ∷ lost ∷ won 9 ∷ []
late-table = refl

------------------------------------------------------------------------
-- 2. Repeated and decided keys, and a request without coverage. No theorem about the lists needs coverage.

repeated : map (λ n → new-rows 3 (y , x , y , tt) [] n) (sequence (1 ∷ []) (stops 0 [] (tree again)))
  ≡ ((0 , (x , false) ∷ [] , won (false , false)) ∷ (2 , (x , false) ∷ [] , won (false , false)) ∷ (1 , (x , true) ∷ [] , won (true , true)) ∷ (3 , (x , true) ∷ [] , won (true , true)) ∷ []) ∷ []
repeated = refl

preset : seen (sequence (1 ∷ 1 ∷ []) (stops 0 ((x , true) ∷ []) late))
  ≡ (((y , false) ∷ [] , lost) ∷ [] , ((y , true) ∷ []) ∷ []) ∷ (((y , true) ∷ (z , false) ∷ [] , lost) ∷ ((y , true) ∷ (z , true) ∷ [] , won 9) ∷ [] , []) ∷ []
preset = refl

uncovered : map (λ n → results (new-rows 1 (x , tt) [] n)) (sequence (1 ∷ []) (stops 0 [] second-draw)) ≡ ((0 , won 1) ∷ (1 , won 1) ∷ (0 , won 2) ∷ (1 , won 2) ∷ []) ∷ []
uncovered = refl

------------------------------------------------------------------------
-- 3. A wide request. The first unit settles half of the 2^64 rows. The new end is one entry, and no row is made.

wide : Tree Nat
wide = choice (key-of 0) (ret 7) (all-true 63 1)

one-entry : seen (sequence (1 ∷ 1 ∷ []) (stops 0 [] wide))
  ≡ (((key-of 0 , false) ∷ [] , won 7) ∷ [] , ((key-of 0 , true) ∷ []) ∷ [])
  ∷ (((key-of 0 , true) ∷ (key-of 1 , false) ∷ [] , lost) ∷ [] , ((key-of 0 , true) ∷ (key-of 1 , true) ∷ []) ∷ []) ∷ []
one-entry = refl

last-rows : map (λ n → results (new-rows 64 (span 64 0) [] n)) (sequence (1 ∷ []) (stops 63 [] wide)) ≡ ((18446744073709551614 , lost) ∷ (18446744073709551615 , won 5) ∷ []) ∷ []
last-rows = refl

------------------------------------------------------------------------
-- 4. Wrong on purpose

-- Nothing new, so the old list of stopped paths is kept. That forgets the units that were paid.
if-none : List (End A) → List (Stop A) → List (Stop A) → List (Stop A)
if-none []      old now = old
if-none (_ ∷ _) old now = now

keeps-old : List Nat → List (Stop A) → List (News A)
keeps-old []       ss = []
keeps-old (g ∷ gs) ss = go (news g ss)
  where
  go : News _ → List (News _)
  go n = n ∷ keeps-old gs (if-none (new n) ss (kept n))

last-new : List (News A) → List (End A)
last-new []            = []
last-new (n ∷ [])      = new n
last-new (_ ∷ n ∷ ns)  = last-new (n ∷ ns)

not-keeps-old : last-new (keeps-old (1 ∷ 1 ∷ []) (stops 1 [] opposed)) ≡ last-new (sequence (1 ∷ 1 ∷ []) (stops 1 [] opposed)) → ⊥
not-keeps-old ()

-- It is right if there was no new unit either.
keeps-old-neighbour : last-new (keeps-old (0 ∷ 2 ∷ []) (stops 1 [] opposed)) ≡ last-new (sequence (0 ∷ 2 ∷ []) (stops 1 [] opposed))
keeps-old-neighbour = refl

-- The two lists, one after the other, for all paths in their order. The lists alone don't say
-- where a kept path stood between the finished ones. The single list of events does.
one-after-other : News A → List (End A)
one-after-other n = new n ++ map rerouted (kept n)

stops-first : Tree Nat
stops-first = choice x (choice y (ret 1) (ret 2)) (ret 9)

not-one-after-other : one-after-other (news 1 (stops 0 [] stops-first)) ≡ new-ends (λ _ → true) 1 (stops 0 [] stops-first) → ⊥
not-one-after-other ()

one-after-other-neighbour : one-after-other (news 1 (stops 1 [] late)) ≡ new-ends (λ _ → true) 1 (stops 1 [] late)
one-after-other-neighbour = refl
