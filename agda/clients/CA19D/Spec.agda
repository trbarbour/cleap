{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA19D, the specification: alternatives that share visible bits and have local bits
-- of their own, each one a different number of them. All is said by total rows, before
-- there is any store. The names of the local bits exist only inside their alternative.
module CA19D.Spec where

open import Kics.Base
open import Kics.Bag using (each)
open import CA13H.Language using (Var; Val; Atom; _is_; _≐_; _≢_; Problem)
open import CA13H.Brute using (sift; passes-all)
open import CA15B.Program using (Bits; Lazy; Partial; none)
open import CA15B.Regions using (Path; answer; failure; waiting; paths)
open import CA15B.Count using (fill)
open import CA15D.Rows using (map; above)
open import CA15D.Exact using (rest)
open import CA18C.Spec using (Shown; seen-under)
open import CA18C.Regions using (on-top)
open import CA18C.Exact using (valuation; beside; top-part)

-- An alternative over j visible bits: how many bits it has for itself, and what it says of
-- all of them. Its own bits are the newest unknowns, and the visible ones are the oldest.
record Branch (j : Nat) : Set where
  constructor branch
  field
    locals : Nat
    says   : Problem (locals + j)
open Branch public

-- All ways to give the local bits values above given visible ones. `rest` forgets them.
completions : {j : Nat} (b : Branch j) → Val j → List (Val (locals b + j))
completions {j} (branch m cs) v = sift (passes-all (m + j) cs) (above m v)

------------------------------------------------------------------------
-- Explicit reindexing: a visible bit in the larger context, past the local ones

skip : (m : Nat) {j : Nat} → Var j → Var (m + j)
skip zero    x = x
skip (suc m) x = inr (skip m x)

rename : {i j : Nat} → (Var i → Var j) → Atom i → Atom j
rename f (x is b) = f x is b
rename f (x ≐ y)  = f x ≐ f y
rename f (x ≢ y)  = f x ≢ f y

lifted : (m : Nat) {j : Nat} → Problem j → Problem (m + j)
lifted m = map (rename (skip m))

------------------------------------------------------------------------
-- A whole search. As in CA18C there are `n` bits that all paths have in common, and the
-- caller sees `k` bits. Each success brings an alternative of its own over the k + n bits.
-- So two paths can have different numbers of local bits.

Leaf : Nat → Nat → Set
Leaf n k = Shown n k × Branch (k + n)

Search : Nat → Nat → Set
Search n k = Lazy n (Leaf n k)

-- One completion of one derivation: the tag of the path, how many local bits it has, and
-- all bits. The type says that the bits fit the number.
Whole : Nat → Set
Whole j = Σ Nat λ m → Val (m + j)

Tagged : Nat → Nat → Set
Tagged n k = Partial n × Whole (k + n)

-- What is left when the local bits are hidden, and what the caller sees of it
outer : {j : Nat} → Whole j → Val j
outer {j} (m , θ) = rest m j θ

hidden-row : {n k : Nat} → Tagged n k → Partial n × Val (k + n)
hidden-row (σ , w) = σ , outer w

visible : (n k : Nat) → Tagged n k → Val k
visible n k (σ , w) = top-part n k (outer w)

expand : (n k : Nat) → Path n (Leaf n k) → List (Tagged n k)
expand n k (σ , answer (s , b)) = each (fill n σ) λ ρ →
  map (λ θ → σ , (locals b , θ)) (completions b (beside n k (seen-under n k s ρ) (valuation n ρ)))
expand n k (σ , failure)        = []
expand n k (σ , waiting u)      = []

expanded : (n k f : Nat) → Search n k → List (Tagged n k)
expanded n k f t = each (paths n f (none n) t) (expand n k)

-- A caller's conditions speak of the k bits that it sees.
filtered : (n k : Nat) → Problem k → List (Tagged n k) → List (Tagged n k)
filtered n k cs = sift (λ e → passes-all k cs (visible n k e))
