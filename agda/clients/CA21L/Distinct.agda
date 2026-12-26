{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA21L: CA19F's list of keys, each once, with an index instead of walks along the
-- list. `distinct` goes from the right, and keeps a key at the place where it comes last.
-- So does this. The two lists are equal, and with them everything that is computed from
-- them, by position too.
module CA21L.Distinct where

open import Kics.Base
open import Kics.Bag using (trans; sym; cong)
open import Kics.Runtime using (ID; sameID)
open import CA13H.Language using () renaming (Var to Unknown)
open import CA15E.Prune using (add)
open import CA18B.Hints using (size; unknown-of; among)
open import CA19F.Program using (Point; keysᴱ; keys-of; distinct; with-key; unless-there)
open import CA19G.Index

------------------------------------------------------------------------
-- What runs. The kept keys, and an index that says which they are

data Kept : Set where
  kept : List ID → Index ⊤ → Kept

keys-kept : Kept → List ID
keys-kept (kept ks _) = ks

unless-found : List ⊤ → ID → List ID → Index ⊤ → Kept
unless-found []      i ks t = kept (i ∷ ks) (insert i tt t)
unless-found (_ ∷ _) i ks t = kept ks t

keep : ID → Kept → Kept
keep i (kept ks t) = unless-found (find i t) i ks t

gather : List ID → Kept
gather []       = kept [] none
gather (i ∷ is) = keep i (gather is)

distinct-indexed : List ID → List ID
distinct-indexed is = keys-kept (gather is)

keys-indexed : Point → List ID
keys-indexed P = distinct-indexed (keysᴱ (Point.scope P) (Point.numbers P))

------------------------------------------------------------------------
-- The index knows the keys of the list and no others.

private
  some : {A : Set} → List A → Bool
  some []      = false
  some (_ ∷ _) = true

  there-is : {A : Set} → Maybe A → Bool
  there-is nothing  = false
  there-is (just _) = true

Knows : List ID → Index ⊤ → Set
Knows ks t = (j : ID) → some (find j t) ≡ there-is (unknown-of ks j)

knows-more : (i : ID) (ks : List ID) (t : Index ⊤) → Knows ks t → Knows (i ∷ ks) (insert i tt t)
knows-more i ks t h j = trans (cong some (find-insert i j tt t)) (by (sameID i j) (unknown-of ks j) (h j))
  where
  by : (b : Bool) (m : Maybe (Unknown (size ks))) {xs : List ⊤} → some xs ≡ there-is m → some (add b tt xs) ≡ there-is (among i ks b m)
  by true  m        e = refl
  by false nothing  e = e
  by false (just _) e = e

data Good (ks : List ID) : Kept → Set where
  good : (t : Index ⊤) → Knows ks t → Good ks (kept ks t)

gathered : (is : List ID) → Good (distinct is) (gather is)
gathered []       = good none λ _ → refl
gathered (i ∷ is) = next (gathered is)
  where
  ks = distinct is
  next : {a : Kept} → Good ks a → Good (with-key i ks) (keep i a)
  next (good t h) = by (find i t) (unknown-of ks i) (h i)
    where
    by : (xs : List ⊤) (m : Maybe (Unknown (size ks))) → some xs ≡ there-is m → Good (unless-there m i ks) (unless-found xs i ks t)
    by []      nothing  e = good (insert i tt t) (knows-more i ks t h)
    by (_ ∷ _) (just _) e = good t h
    by []      (just _) ()
    by (_ ∷ _) nothing  ()

-- The same list, in the same order
same-distinct : (is : List ID) → distinct-indexed is ≡ distinct is
same-distinct is = by (gathered is)
  where
  by : {ks : List ID} {a : Kept} → Good ks a → keys-kept a ≡ ks
  by (good t h) = refl

same-keys : (P : Point) → keys-indexed P ≡ keys-of P
same-keys P = same-distinct (keysᴱ (Point.scope P) (Point.numbers P))
