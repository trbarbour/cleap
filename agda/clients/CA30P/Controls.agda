{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA30P, closed cases with results written by hand, for all twelve selections of both
-- copies, and two wrong ways to divide, refuted.
module CA30P.Controls where

open import Kics.Base
open import Agda.Builtin.Nat using (_-_ ; _<_)
open import Kics.Runtime using (ID ; Tree ; Decisions ; ret ; choice ; decided)
open import CA14C.Program using (Keys ; map)
open import CA19B.Plan using (tree)
open import CA20C.Controls using (x ; y ; z ; row ; xyz ; again)
open import CA20C.Ends using (ends)
open import CA21G.Controls using (first ; wide)
open import CA22G.Exact using (mapped)
open import CA24L.Controls using (second-first)
open import CA25F.Controls using (gaps ; crossed-wide)
open import CA25F.Select using (Path ; Won ; paths ; total ; kept ; ahead ; nth ; selected)
open import CA29H.Bounded using (Way ; exact ; bounded ; verdict-in)
open import CA30P.Shared hiding (row)

private variable
  A B : Set

-- Once or twice, the three ways of adding up, exact or capped numbers
twelve : (Sharing → Adding → Way → B) → List B
twelve g = six twice ++ six once
  where
  six : Sharing → List _
  six s = g s whole exact ∷ g s whole bounded ∷ g s walked exact ∷ g s walked bounded ∷ g s stopped exact ∷ g s stopped bounded ∷ []

all-same : Nat → B → List B
all-same zero    b = []
all-same (suc n) b = b ∷ all-same n b

results : (m : Nat) → Keys m → Nat → Decisions → Tree A → List Nat → List (List (Maybe A))
results m ws f δ t ks = twelve (λ s a n → map (λ k → value (by-lookup s a n m ws f δ t k)) ks) ++ twelve (λ s a n → map (λ k → value (by-marks s a n m ws f δ t k)) ks)
  where
  value : Maybe (Won m _) → Maybe _
  value = mapped λ s → snd (snd s)

------------------------------------------------------------------------
-- 1. By hand. Two sides that draw in opposite orders, and one path that skips z. Each side of x has
-- three rows, so number 2 is the last one of the first side and number 3 the first of the other.
-- Then the two numbers just past the end, and one far past it.

all-ranks : results 3 xyz 3 [] gaps (first 7 ++ (1000 ∷ [])) ≡ all-same 24 (just 0 ∷ just 2 ∷ just 2 ∷ just 5 ∷ just 6 ∷ just 7 ∷ nothing ∷ nothing ∷ [])
all-ranks = refl

boundary : map (λ a → map (λ k → judge a k (kept x false (paths 3 xyz [] (ends 3 [] gaps)))) (first 4 ++ (10 ∷ []))) (whole ∷ walked ∷ stopped ∷ [])
         ≡ all-same 3 (nothing ∷ nothing ∷ nothing ∷ just 0 ∷ just 7 ∷ [])
boundary = refl

-- One key decided before; a key requested twice; and a drawn key that isn't requested
others : (twelve (λ s a n → by-lookup s a n 3 xyz 2 ((x , true) ∷ []) gaps 0) ≡ all-same 12 (just (row true false true , (z , true) ∷ (y , false) ∷ [] , 5)))
       × (twelve (λ s a n → by-lookup s a n 3 (y , x , y , tt) 1 [] (tree again) 2) ≡ all-same 12 (just ((true , false , true , tt) , (x , false) ∷ [] , (false , false))))
       × (twelve (λ s a n → by-marks s a n 3 (y , x , y , tt) 1 [] (tree again) 2) ≡ all-same 12 (just ((true , false , true , tt) , (x , false) ∷ [] , (false , false))))
       × (results 1 (x , tt) 1 [] second-first (first 5) ≡ all-same 24 (just 1 ∷ just 2 ∷ just 1 ∷ just 2 ∷ nothing ∷ []))
others = refl , refl , refl , refl

-- 64 keys, and the tree draws the last one first: the first row, the rows on each side of the
-- boundary at the first key, the last one, and the first number past the end
wide-ends : results 64 (wide 64 0) 2 [] crossed-wide (0 ∷ 4611686018427387903 ∷ 4611686018427387904 ∷ 13835058055282163711 ∷ 13835058055282163712 ∷ [])
          ≡ all-same 24 (just 0 ∷ just 0 ∷ just 1 ∷ just 3 ∷ nothing ∷ [])
wide-ends = refl

------------------------------------------------------------------------
-- 2. Wrong on purpose

-- Sharing too much: the paths are parted once, and the second side is what isn't on the first.
-- But a path that didn't draw the key belongs to both.
rest-of    : ID → List (Path A) → List (Path A)
rest-if    : Maybe Bool → Path A → List (Path A) → List (Path A)
rest-of i []             = []
rest-of i ((r , p) ∷ cs) = rest-if (decided i r) (r , p) (rest-of i cs)
rest-if (just true) p cs = p ∷ cs
rest-if _           p cs = cs

module Divided (other : {A : Set} → ID → List (Path A) → List (Path A)) (below : Nat → Nat → Bool) where

  divided    : (m : Nat) → Decisions → Keys m → List (Path A) → Nat → Maybe (Won m A)
  divided-at : Maybe Bool → (m : Nat) → Decisions → ID → Keys m → List (Path A) → Nat → Maybe (Won (suc m) A)
  divided-on : (m : Nat) → Decisions → ID → Keys m → (all left : List (Path A)) → (size k : Nat) → Maybe (Won (suc m) A)
  divided-in : Maybe Nat → (m : Nat) → Decisions → ID → Keys m → (all left : List (Path A)) → Nat → Maybe (Won (suc m) A)
  divided zero    ε _        cs k = nth cs k
  divided (suc m) ε (i , is) cs k = divided-at (decided i ε) m ε i is cs k
  divided-at (just b) m ε i is cs k = ahead b (divided m ε is cs k)
  divided-at nothing  m ε i is cs k = divided-on m ε i is cs (kept i false cs) (total (kept i false cs)) k
  divided-on m ε i is cs ls s k = divided-in (verdict-in (below k s) (k - s)) m ε i is cs ls k
  divided-in nothing  m ε i is cs ls k = ahead false (divided m ((i , false) ∷ ε) is ls k)
  divided-in (just r) m ε i is cs ls k = ahead true (divided m ((i , true) ∷ ε) is (other i cs) r)

  from-search : (m : Nat) → Keys m → Nat → Decisions → Tree A → Nat → Maybe (Won m A)
  from-search m ws f δ t k = divided m δ ws (paths m ws δ (ends f δ t)) k

parted : (m : Nat) → Keys m → Nat → Decisions → Tree A → Nat → Maybe (Won m A)
parted = Divided.from-search rest-of _<_

two : Tree Nat
two = choice x (ret 1) (ret 2)

parted-fails : parted 2 (x , y , tt) 1 [] two 1 ≡ selected 2 (x , y , tt) 1 [] two 1 → ⊥
parted-fails ()

-- Right when every path draws every key
parted-neighbour : map (parted 1 (x , tt) 1 [] two) (first 2) ≡ map (selected 1 (x , tt) 1 [] two) (first 2)
parted-neighbour = refl

-- The boundary on the wrong side: number k is taken to be on the first side if it has k rows.
tied : (m : Nat) → Keys m → Nat → Decisions → Tree A → Nat → Maybe (Won m A)
tied = Divided.from-search (λ i → kept i true) (λ k s → k < suc s)

tied-fails : tied 2 (x , y , tt) 1 [] two 2 ≡ selected 2 (x , y , tt) 1 [] two 2 → ⊥
tied-fails ()

-- Right where every first side that is judged has more rows than the number
tied-neighbour : tied 2 (x , y , tt) 1 [] two 0 ≡ selected 2 (x , y , tt) 1 [] two 0
tied-neighbour = refl
