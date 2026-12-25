{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA14C, the fragment and its two meanings. A program draws a fixed row of bits,
-- each under its own key, then tests a conjunction, then returns something made from
-- the row. `program` is its tree for the search. `models` lists the rows that satisfy
-- the conjunction, and knows no tree, key, decision or fuel.
module CA14C.Program where

open import Kics.Base
open import Kics.Runtime

------------------------------------------------------------------------
-- Rows, by recursion on the length. The first one is drawn first.

Row : Set → Nat → Set
Row A zero    = ⊤
Row A (suc n) = A × Row A n

Bits Keys : Nat → Set
Bits = Row Bool
Keys = Row ID

Var : Nat → Set
Var zero    = ⊥
Var (suc n) = ⊤ ⊎ Var n

look : (n : Nat) → Bits n → Var n → Bool
look (suc n) (b , ρ) (inl _) = b
look (suc n) (b , ρ) (inr x) = look n ρ x

------------------------------------------------------------------------
-- Conjunctions of equalities and disequalities

data Term (n : Nat) : Set where
  bit : Bool → Term n
  var : Var n → Term n

infix 7 _≐_ _≠_
data Atom (n : Nat) : Set where
  _≐_ _≠_ : Term n → Term n → Atom n

Guards : Nat → Set
Guards n = List (Atom n)

value : (n : Nat) → Bits n → Term n → Bool
value n ρ (bit b) = b
value n ρ (var x) = look n ρ x

flip : Bool → Bool
flip false = true
flip true  = false

-- What a conjunction says of a row
Holds : (n : Nat) → Bits n → Atom n → Set
Holds n ρ (s ≐ t) = value n ρ s ≡ value n ρ t
Holds n ρ (s ≠ t) = value n ρ s ≡ flip (value n ρ t)

Sat : (n : Nat) → Bits n → Guards n → Set
Sat n ρ []       = ⊤
Sat n ρ (g ∷ gs) = Holds n ρ g × Sat n ρ gs

-- The test that both meanings use. `Paths.reflect` proves it against `Sat`.
same-bit : Bool → Bool → Bool
same-bit false false = true
same-bit false true  = false
same-bit true  false = false
same-bit true  true  = true

check : (n : Nat) → Bits n → Atom n → Bool
check n ρ (s ≐ t) = same-bit (value n ρ s) (value n ρ t)
check n ρ (s ≠ t) = same-bit (value n ρ s) (flip (value n ρ t))

satisfies : (n : Nat) → Guards n → Bits n → Bool
satisfies n []       ρ = true
satisfies n (g ∷ gs) ρ = check n ρ g && satisfies n gs ρ

------------------------------------------------------------------------
-- The tree

draw : {A : Set} (n : Nat) → Keys n → (Bits n → Tree A) → Tree A
draw zero    _        k = k tt
draw (suc n) (i , is) k = choice i (draw n is λ ρ → k (false , ρ)) (draw n is λ ρ → k (true , ρ))

when : {A : Set} → Bool → Tree A → Tree A
when true  t = t
when false t = fail

-- One atom after the other, and a failure at the first that is false
test : {A : Set} (n : Nat) → Guards n → Bits n → Tree A → Tree A
test n []       ρ t = t
test n (g ∷ gs) ρ t = when (check n ρ g) (test n gs ρ t)

program : {A : Set} (n : Nat) → Keys n → Guards n → (Bits n → A) → Tree A
program n ks gs f = draw n ks λ ρ → test n gs ρ (ret (f ρ))

-- The hypothesis on the keys: no two are the same.
Apart : (n : Nat) → ID → Keys n → Set
Apart zero    i _        = ⊤
Apart (suc n) i (j , js) = (sameID j i ≡ false) × Apart n i js

Distinct : (n : Nat) → Keys n → Set
Distinct zero    _        = ⊤
Distinct (suc n) (i , is) = Apart n i is × Distinct n is

------------------------------------------------------------------------
-- The models

map : {A B : Set} → (A → B) → List A → List B
map f []       = []
map f (x ∷ xs) = f x ∷ map f xs

-- All rows, `false` first
rows : (n : Nat) → List (Bits n)
rows zero    = tt ∷ []
rows (suc n) = map (false ,_) (rows n) ++ map (true ,_) (rows n)

keep-if : {A : Set} → Bool → A → List A → List A
keep-if true  x xs = x ∷ xs
keep-if false x xs = xs

select : {A : Set} → (A → Bool) → List A → List A
select p []       = []
select p (x ∷ xs) = keep-if (p x) x (select p xs)

models : (n : Nat) → Guards n → List (Bits n)
models n gs = select (satisfies n gs) (rows n)
