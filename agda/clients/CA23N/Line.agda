{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA23N, the involution, and lists along a line. The pairs with a given sum lie on one
-- line: x goes down while y goes up. Exchanging the two draws walks the same line from its
-- other end. No search and no generated program is mentioned here.
module CA23N.Line where

open import Kics.Base
open import Kics.Bag using (sym; trans; cong)
open import CA13D.Arithmetic using (+-zero; +-suc; +-cancel)

------------------------------------------------------------------------
-- The involution on the returned tuple, and on lists of them

swap : Nat × Nat → Nat × Nat
swap (x , y) = y , x

swap-twice : (v : Nat × Nat) → swap (swap v) ≡ v
swap-twice v = refl

mapped : {A B : Set} → (A → B) → List A → List B
mapped f []       = []
mapped f (v ∷ vs) = f v ∷ mapped f vs

-- The action on positions: the first one becomes the last one.
backwards : {A : Set} → List A → List A
backwards []       = []
backwards (v ∷ vs) = backwards vs ++ (v ∷ [])

exchanged : List (Nat × Nat) → List (Nat × Nat)
exchanged vs = backwards (mapped swap vs)

module _ {A : Set} where

  ++-[] : (xs : List A) → (xs ++ []) ≡ xs
  ++-[] []       = refl
  ++-[] (x ∷ xs) = cong (x ∷_) (++-[] xs)

  ++-assoc : (xs ys zs : List A) → ((xs ++ ys) ++ zs) ≡ (xs ++ (ys ++ zs))
  ++-assoc []       ys zs = refl
  ++-assoc (x ∷ xs) ys zs = cong (x ∷_) (++-assoc xs ys zs)

  backwards-++ : (xs ys : List A) → backwards (xs ++ ys) ≡ (backwards ys ++ backwards xs)
  backwards-++ []       ys = sym (++-[] (backwards ys))
  backwards-++ (x ∷ xs) ys = trans (cong (_++ (x ∷ [])) (backwards-++ xs ys)) (++-assoc (backwards ys) (backwards xs) (x ∷ []))

  backwards-twice : (xs : List A) → backwards (backwards xs) ≡ xs
  backwards-twice []       = refl
  backwards-twice (x ∷ xs) = trans (backwards-++ (backwards xs) (x ∷ [])) (cong (x ∷_) (backwards-twice xs))

mapped-++ : {A B : Set} (f : A → B) (xs ys : List A) → mapped f (xs ++ ys) ≡ (mapped f xs ++ mapped f ys)
mapped-++ f []       ys = refl
mapped-++ f (x ∷ xs) ys = cong (f x ∷_) (mapped-++ f xs ys)

mapped-backwards : {A B : Set} (f : A → B) (xs : List A) → mapped f (backwards xs) ≡ backwards (mapped f xs)
mapped-backwards f []       = refl
mapped-backwards f (x ∷ xs) = trans (mapped-++ f (backwards xs) (x ∷ [])) (cong (_++ (f x ∷ [])) (mapped-backwards f xs))

mapped-swap-twice : (xs : List (Nat × Nat)) → mapped swap (mapped swap xs) ≡ xs
mapped-swap-twice []       = refl
mapped-swap-twice (x ∷ xs) = cong (x ∷_) (mapped-swap-twice xs)

-- Exchanging is an involution on lists too.
exchanged-twice : (vs : List (Nat × Nat)) → exchanged (exchanged vs) ≡ vs
exchanged-twice vs = trans (cong backwards (mapped-backwards swap (mapped swap vs))) (trans (backwards-twice _) (mapped-swap-twice vs))

exchanged-++ : (xs ys : List (Nat × Nat)) → exchanged (xs ++ ys) ≡ (exchanged ys ++ exchanged xs)
exchanged-++ xs ys = trans (cong backwards (mapped-++ swap xs ys)) (backwards-++ (mapped swap xs) (mapped swap ys))

------------------------------------------------------------------------
-- Positions, as numbers from 0

nth : {A : Set} → List A → Nat → Maybe A
nth []       i       = nothing
nth (v ∷ vs) zero    = just v
nth (v ∷ vs) (suc i) = nth vs i

size : {A : Set} → List A → Nat
size []       = 0
size (v ∷ vs) = suc (size vs)

private
  size-end : {A : Set} (xs : List A) (v : A) → size (xs ++ (v ∷ [])) ≡ suc (size xs)
  size-end []       v = refl
  size-end (x ∷ xs) v = cong suc (size-end xs v)

  size-backwards : {A : Set} (xs : List A) → size (backwards xs) ≡ size xs
  size-backwards []       = refl
  size-backwards (x ∷ xs) = trans (size-end (backwards xs) x) (cong suc (size-backwards xs))

  at-end : {A : Set} (xs : List A) (v : A) → nth (xs ++ (v ∷ [])) (size xs) ≡ just v
  at-end []       v = refl
  at-end (x ∷ xs) v = at-end xs v

  before-end : {A : Set} (xs : List A) (v : A) (i k : Nat) → size xs ≡ suc (i + k) → nth (xs ++ (v ∷ [])) i ≡ nth xs i
  before-end (x ∷ xs) v zero    k e = refl
  before-end (x ∷ xs) v (suc i) k e = before-end xs v i k (+-cancel 1 e)

  size-mapped : (xs : List (Nat × Nat)) → size (mapped swap xs) ≡ size xs
  size-mapped []       = refl
  size-mapped (x ∷ xs) = cong suc (size-mapped xs)

size-exchanged : (vs : List (Nat × Nat)) → size (exchanged vs) ≡ size vs
size-exchanged vs = trans (size-backwards (mapped swap vs)) (size-mapped vs)

-- The i-th pair of the exchanged list is the one with i pairs behind it, exchanged.
at-position : (vs : List (Nat × Nat)) (i j : Nat) → size vs ≡ suc (i + j) → nth (exchanged vs) i ≡ nth (mapped swap vs) j
at-position (v ∷ vs) i zero    e = trans (cong (nth (exchanged (v ∷ vs))) (sym (trans (size-exchanged vs) (trans (+-cancel 1 e) (+-zero i))))) (at-end (exchanged vs) (swap v))
at-position (v ∷ vs) i (suc j) e = trans (before-end (exchanged vs) (swap v) i j (trans (size-exchanged vs) here)) (at-position vs i j here)
  where
  here : size vs ≡ suc (i + j)
  here = trans (+-cancel 1 e) (+-suc i j)

------------------------------------------------------------------------
-- The line

Cell : Set
Cell = Nat → Nat → List (Nat × Nat)

-- From (x , y) with x going down to 0 and y going up
line : Cell → Nat → Nat → List (Nat × Nat)
line g zero    y = g 0 y
line g (suc x) y = g (suc x) y ++ line g x (suc y)

-- The same in steps: from (n + x , y) to (x , n + y)
steps : Cell → (n x y : Nat) → List (Nat × Nat)
steps g zero    x y = g x y
steps g (suc n) x y = g (suc n + x) y ++ steps g n x (suc y)

-- The last cell can be split off as well as the first one.
from-the-end : (g : Cell) (n x y : Nat) → steps g (suc n) x y ≡ (steps g n (suc x) y ++ g x (suc n + y))
from-the-end g zero    x y = refl
from-the-end g (suc n) x y = trans (cong (g (suc (suc n) + x) y ++_) (from-the-end g n x (suc y)))
  (trans (sym (++-assoc (g (suc (suc n) + x) y) (steps g n (suc x) (suc y)) (g x (suc n + suc y))))
  (trans (cong (λ k → (g (suc k) y ++ steps g n (suc x) (suc y)) ++ g x (suc n + suc y)) (sym (+-suc n x)))
         (cong (λ k → (g (suc n + suc x) y ++ steps g n (suc x) (suc y)) ++ g x (suc k)) (+-suc n y))))

steps-line : (g : Cell) (n y : Nat) → steps g n 0 y ≡ line g n y
steps-line g zero    y = refl
steps-line g (suc n) y = trans (cong (λ k → g (suc k) y ++ steps g n 0 (suc y)) (+-zero n)) (cong (g (suc n) y ++_) (steps-line g n (suc y)))

-- If exchanging a cell gives the opposite cell of h, then exchanging the line of g gives
-- the line of h.
module _ (g h : Cell) (opposite : (x y : Nat) → exchanged (g x y) ≡ h y x) where

  line-steps : (n y : Nat) → exchanged (line g n y) ≡ steps h n y 0
  line-steps zero    y = opposite 0 y
  line-steps (suc n) y = trans (exchanged-++ (g (suc n) y) (line g n (suc y)))
    (trans (cong (_++ exchanged (g (suc n) y)) (line-steps n (suc y)))
    (trans (cong (steps h n (suc y) 0 ++_) (trans (opposite (suc n) y) (cong (h y) (sym (+-zero (suc n))))))
           (sym (from-the-end h n y 0))))

  line-exchanged : (n : Nat) → exchanged (line g n 0) ≡ line h n 0
  line-exchanged n = trans (line-steps n 0) (steps-line h n 0)
