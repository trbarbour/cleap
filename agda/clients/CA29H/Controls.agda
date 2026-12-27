{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA29H, closed cases with results written by hand, for all four selections, and two
-- wrong bounds refuted.
module CA29H.Controls where

open import Kics.Base
open import Agda.Builtin.Nat using (_-_ ; _<_)
open import Kics.Runtime using (ID ; Tree ; Decisions ; ret ; choice ; decided)
open import CA14C.Program using (Keys ; Bits ; map)
open import CA18D.Keyed using (bit-of)
open import CA19B.Plan using (tree)
open import CA20C.Controls using (x ; y ; z ; row ; xyz ; again)
open import CA20C.Ends using (ends)
open import CA21G.Controls using (first ; wide)
open import CA22G.Exact using (mapped)
open import CA22H.Index using (count ; start)
open import CA24L.Controls using (second-first)
open import CA25F.Controls using (gaps ; crossed-wide)
open import CA25F.Select using (Won ; Path ; total ; kept ; ahead ; nth)
open import CA28H.Factors using (marks ; paths-by)
open import CA29H.Bounded

private variable
  A B : Set

-- No bound, the additions bounded, the numbers bounded, both
four : (Way → Way → B) → List B
four g = g exact exact ∷ g exact bounded ∷ g bounded exact ∷ g bounded bounded ∷ []

fourfold : B → List B
fourfold b = b ∷ b ∷ b ∷ b ∷ []

results : (m : Nat) → Keys m → Nat → Decisions → Tree A → List Nat → List (List (Maybe A))
results m ws f δ t ks = four λ n w → map (λ k → mapped (λ s → snd (snd s)) (one-shot n w m ws f δ t k)) ks

------------------------------------------------------------------------
-- 1. By hand. Two sides that draw in opposite orders, and one path that skips z: six rows, all
-- numbers from zero to the last one, 5, and two past the end.

all-ranks : results 3 xyz 3 [] gaps (first 7 ++ (1000 ∷ [])) ≡ fourfold (just 0 ∷ just 2 ∷ just 2 ∷ just 5 ∷ just 6 ∷ just 7 ∷ nothing ∷ nothing ∷ [])
all-ranks = refl

-- The second row of the path that skips z, whole
skipped : four (λ n w → one-shot n w 3 xyz 3 [] gaps 2) ≡ fourfold (just (row false true true , (x , false) ∷ (y , true) ∷ [] , 2))
skipped = refl

-- One key decided before; a key requested twice; and a drawn key that isn't requested
others : (four (λ n w → one-shot n w 3 xyz 2 ((x , true) ∷ []) gaps 0) ≡ fourfold (just (row true false true , (z , true) ∷ (y , false) ∷ [] , 5)))
       × (four (λ n w → one-shot n w 3 (y , x , y , tt) 1 [] (tree again) 2) ≡ fourfold (just ((true , false , true , tt) , (x , false) ∷ [] , (false , false))))
       × (results 1 (x , tt) 1 [] second-first (first 5) ≡ fourfold (just 1 ∷ just 2 ∷ just 1 ∷ just 2 ∷ nothing ∷ []))
others = refl , refl , refl

-- 64 keys, and the tree draws the last one first: rank zero, the ranks around each change of the result, the last one, and the first past the end
wide-ends : results 64 (wide 64 0) 2 [] crossed-wide (0 ∷ 4611686018427387903 ∷ 4611686018427387904 ∷ 13835058055282163711 ∷ 13835058055282163712 ∷ [])
          ≡ fourfold (just 0 ∷ just 0 ∷ just 1 ∷ just 3 ∷ nothing ∷ [])
wide-ends = refl

-- The powers of two for four open keys, for rank 0, rank 5 and a rank that is large enough
caps : (powers bounded 0 4 ≡ 1 ∷ 1 ∷ 1 ∷ 1 ∷ 1 ∷ []) × (powers bounded 5 4 ≡ 6 ∷ 6 ∷ 4 ∷ 2 ∷ 1 ∷ []) × (powers bounded 16 4 ≡ 16 ∷ 8 ∷ 4 ∷ 2 ∷ 1 ∷ [])
caps = refl , refl , refl

------------------------------------------------------------------------
-- 2. Wrong on purpose

-- Capped at k and not at k + 1. "Exactly k rows" and "more than k rows" are then the same.
capped-at-rank : (m : Nat) → Keys m → Nat → Decisions → Tree A → Nat → Maybe (Won m A)
capped-at-rank m ws f δ t k = found bounded m δ ws (marks m ws T) (paths-by T (low k (count T)) (ends f δ t)) k
  where T = start m ws δ

-- Both sides have a row for x, and z below is requested too: row 1 is on the first side.
not-capped-at-rank : capped-at-rank 2 (x , y , tt) 1 [] (choice x (ret 1) (ret 2)) 1 ≡ one-shot bounded bounded 2 (x , y , tt) 1 [] (choice x (ret 1) (ret 2)) 1 → ⊥
not-capped-at-rank ()

capped-neighbour : capped-at-rank 2 (x , y , tt) 1 [] (choice x (ret 1) (ret 2)) 2 ≡ one-shot bounded bounded 2 (x , y , tt) 1 [] (choice x (ret 1) (ret 2)) 2
capped-neighbour = refl

-- The first side is taken as soon as its rows reach k, and not only when they pass it.
early : (m : Nat) → Decisions → Keys m → Bits m → List (Path A) → Nat → Maybe (Won m A)
early zero    ε _        _        cs k = nth cs k
early (suc m) ε (i , is) (u , us) cs k = at u
  where
  F = kept i false cs
  side : Maybe Nat → Maybe (Won (suc m) _)
  side nothing  = ahead false (early m ((i , false) ∷ ε) is us F k)
  side (just _) = ahead true (early m ((i , true) ∷ ε) is us (kept i true cs) (k - total F))
  at : Bool → Maybe (Won (suc m) _)
  at false = ahead (bit-of (decided i ε)) (early m ε is us cs k)
  at true  = side (verdict k (suc (total F)))

stopped-early : (m : Nat) → Keys m → Nat → Decisions → Tree A → Nat → Maybe (Won m A)
stopped-early m ws f δ t k = early m δ ws (marks m ws T) (paths-by T (powers exact k (count T)) (ends f δ t)) k
  where T = start m ws δ

not-stopped-early : stopped-early 1 (x , tt) 1 [] (choice x (ret 1) (ret 2)) 1 ≡ one-shot bounded bounded 1 (x , tt) 1 [] (choice x (ret 1) (ret 2)) 1 → ⊥
not-stopped-early ()

stopped-neighbour : stopped-early 1 (x , tt) 1 [] (choice x (ret 1) (ret 2)) 0 ≡ one-shot bounded bounded 1 (x , tt) 1 [] (choice x (ret 1) (ret 2)) 0
stopped-neighbour = refl
