{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA19G, the first change: an index from keys to the solver's unknowns. A key is a
-- list of bits, so the index is a binary tree that a key is a path in. At the end of the
-- path are the unknowns with that key, in their order. A key that isn't there leads to
-- none. Both ways in which CA15E and CA18B go through the list of unknowns are proved to
-- find the same.
module CA19G.Index where

open import Kics.Base
open import Kics.Bag using (trans; sym; cong)
open import Kics.Runtime using (ID; sameID)
open import CA13H.Language renaming (Var to Unknown)
open import CA15E.Prune using (add; vars; bindings)
open import CA18B.Hints using (size; key; unknown-of; among)

data Index (A : Set) : Set where
  none : Index A
  node : List A → Index A → Index A → Index A

private variable
  A B : Set

insert : ID → A → Index A → Index A
insert []          x none          = node (x ∷ []) none none
insert []          x (node xs l r) = node (x ∷ xs) l r
insert (false ∷ i) x none          = node [] (insert i x none) none
insert (false ∷ i) x (node xs l r) = node xs (insert i x l) r
insert (true ∷ i)  x none          = node [] none (insert i x none)
insert (true ∷ i)  x (node xs l r) = node xs l (insert i x r)

find : ID → Index A → List A
find i           none          = []
find []          (node xs l r) = xs
find (false ∷ i) (node xs l r) = find i l
find (true ∷ i)  (node xs l r) = find i r

-- An inserted key is found first, and every other key as before.
find-insert : (i j : ID) (x : A) (t : Index A) → find j (insert i x t) ≡ add (sameID i j) x (find j t)
find-insert []          []          x none          = refl
find-insert []          []          x (node xs l r) = refl
find-insert []          (false ∷ j) x none          = refl
find-insert []          (false ∷ j) x (node xs l r) = refl
find-insert []          (true ∷ j)  x none          = refl
find-insert []          (true ∷ j)  x (node xs l r) = refl
find-insert (false ∷ i) []          x none          = refl
find-insert (false ∷ i) []          x (node xs l r) = refl
find-insert (false ∷ i) (false ∷ j) x none          = find-insert i j x none
find-insert (false ∷ i) (false ∷ j) x (node xs l r) = find-insert i j x l
find-insert (false ∷ i) (true ∷ j)  x none          = refl
find-insert (false ∷ i) (true ∷ j)  x (node xs l r) = refl
find-insert (true ∷ i)  []          x none          = refl
find-insert (true ∷ i)  []          x (node xs l r) = refl
find-insert (true ∷ i)  (false ∷ j) x none          = refl
find-insert (true ∷ i)  (false ∷ j) x (node xs l r) = refl
find-insert (true ∷ i)  (true ∷ j)  x none          = find-insert i j x none
find-insert (true ∷ i)  (true ∷ j)  x (node xs l r) = find-insert i j x r

-- The index of a list of keys. `f` says what is kept for an unknown.
index : (us : List ID) → (Unknown (size us) → A) → Index A
index []       f = none
index (i ∷ us) f = insert i (f (inl tt)) (index us λ x → f (inr x))

------------------------------------------------------------------------
-- 1. The first unknown with a key, which a hint asks for. This includes the misses.

first : List A → Maybe A
first []      = nothing
first (x ∷ _) = just x

private
  through : (A → B) → Maybe A → Maybe B
  through f nothing  = nothing
  through f (just x) = just (f x)

  first-found : (us : List ID) (f : Unknown (size us) → A) (j : ID) → first (find j (index us f)) ≡ through f (unknown-of us j)
  first-found []       f j = refl
  first-found (i ∷ us) f j = trans (cong first (find-insert i j (f (inl tt)) (index us λ x → f (inr x)))) (by (sameID i j) (unknown-of us j) (first-found us (λ x → f (inr x)) j))
    where
    by : (b : Bool) (m : Maybe (Unknown (size us))) {xs : List _} → first xs ≡ through (λ x → f (inr x)) m → first (add b (f (inl tt)) xs) ≡ through f (among i us b m)
    by true  m        e = refl
    by false nothing  e = e
    by false (just x) e = e

  same : (m : Maybe A) → through (λ x → x) m ≡ m
  same nothing  = refl
  same (just x) = refl

lookup : (us : List ID) → Index (Unknown (size us)) → ID → Maybe (Unknown (size us))
lookup us t j = first (find j t)

lookup-right : (us : List ID) (j : ID) → lookup us (index us λ x → x) j ≡ unknown-of us j
lookup-right us j = trans (first-found us (λ x → x) j) (same (unknown-of us j))

------------------------------------------------------------------------
-- 2. All unknowns with a key, which a decision tells the solver of

binds : {n : Nat} → Bool → List (Unknown n) → Problem n
binds b []       = []
binds b (x ∷ xs) = x is b ∷ binds b xs

private
  each : (A → B) → List A → List B
  each f []       = []
  each f (x ∷ xs) = f x ∷ each f xs

  rest : List A → List A
  rest []       = []
  rest (_ ∷ xs) = xs

  -- `vars` has a local function without a name. `with` brings it to where it can be read
  -- off, so that it needs none.
  mutual
    olders : (n : Nat) (xs : List (Unknown n)) → _ ≡ each inr xs
    olders n []       = refl
    olders n (x ∷ xs) = cong (inr x ∷_) (olders n xs)

    vars-rest : (n : Nat) → rest (vars (suc n)) ≡ each inr (vars n)
    vars-rest n with vars n
    ... | xs = olders n xs

  chosen : {N : Nat} (us : List ID) (f : Unknown (size us) → Unknown N) (i : ID) (b : Bool) → List (Unknown (size us)) → Problem N
  chosen us f i b []       = []
  chosen us f i b (x ∷ xs) = add (sameID (key us x) i) (f x is b) (chosen us f i b xs)

  chosen-older : {N : Nat} (j : ID) (us : List ID) (f : Unknown (size (j ∷ us)) → Unknown N) (i : ID) (b : Bool) (xs : List (Unknown (size us)))
               → chosen (j ∷ us) f i b (each inr xs) ≡ chosen us (λ x → f (inr x)) i b xs
  chosen-older j us f i b []       = refl
  chosen-older j us f i b (x ∷ xs) = cong (add (sameID (key us x) i) (f (inr x) is b)) (chosen-older j us f i b xs)

  binds-add : {N : Nat} (a b : Bool) (x : Unknown N) (xs : List (Unknown N)) → binds b (add a x xs) ≡ add a (x is b) (binds b xs)
  binds-add true  b x xs = refl
  binds-add false b x xs = refl

  all-found : {N : Nat} (us : List ID) (f : Unknown (size us) → Unknown N) (i : ID) (b : Bool) → binds b (find i (index us f)) ≡ chosen us f i b (vars (size us))
  all-found []       f i b = refl
  all-found (j ∷ us) f i b =
    trans (cong (binds b) (find-insert j i (f (inl tt)) (index us λ x → f (inr x))))
    (trans (binds-add (sameID j i) b (f (inl tt)) (find i (index us λ x → f (inr x))))
           (cong (add (sameID j i) (f (inl tt) is b))
                 (trans (all-found us (λ x → f (inr x)) i b)
                 (trans (sym (chosen-older j us f i b (vars (size us))))
                        (cong (chosen (j ∷ us) f i b) (sym (vars-rest (size us))))))))

  chosen-is : (us : List ID) (i : ID) (b : Bool) (xs : List (Unknown (size us))) → chosen us (λ x → x) i b xs ≡ bindings (key us) i b xs
  chosen-is us i b []       = refl
  chosen-is us i b (x ∷ xs) = cong (add (sameID (key us x) i) (x is b)) (chosen-is us i b xs)

tells-of : (us : List ID) → Index (Unknown (size us)) → ID → Bool → Problem (size us)
tells-of us t i b = binds b (find i t)

tells-right : (us : List ID) (i : ID) (b : Bool) → tells-of us (index us λ x → x) i b ≡ bindings (key us) i b (vars (size us))
tells-right us i b = trans (all-found us (λ x → x) i b) (chosen-is us i b (vars (size us)))
