{-# OPTIONS --safe --cubical-compatible #-}

-- Identities allocated by independent computations are different.
--
-- What is needed is not that every identity in a tree occurs once. Pushing a
-- choice out of an argument gives both branches the same supply, and that is
-- harmless, since a path takes only one of them. Needed are two things: choices
-- that can be demanded TOGETHER have different identities unless they are the
-- same shared choice, and the choices that come in with the arguments are apart
-- from the supply of the callee. The first rests on `siblings`. The second is
-- the premise `Apart`, which each caller owes; Kics.Counting shows what happens
-- without it. That the translation keeps it is a question for CA4.
module Kics.Supplies where

open import Kics.Base
open import Kics.Bag
open import Kics.Runtime

-- The identities that a computation with supply `s` may allocate.
Below : Supply → ID → Set
Below s i = Σ (List Bool) λ p → i ≡ (p ++ s)

own : (s : Supply) → Below s (ident s)
own s = [] , refl

below-left : (s : Supply) {i : ID} → Below (left s) i → Below s i
below-left s (p , e) = (p ++ (false ∷ [])) , trans e (shift p)
  where
  shift : (p : List Bool) → (p ++ (false ∷ s)) ≡ ((p ++ (false ∷ [])) ++ s)
  shift []      = refl
  shift (b ∷ p) = cong (b ∷_) (shift p)

below-right : (s : Supply) {i : ID} → Below (right s) i → Below s i
below-right s (p , e) = (p ++ (true ∷ [])) , trans e (shift p)
  where
  shift : (p : List Bool) → (p ++ (true ∷ s)) ≡ ((p ++ (true ∷ [])) ++ s)
  shift []      = refl
  shift (b ∷ p) = cong (b ∷_) (shift p)

private
  size : List Bool → Nat
  size []      = zero
  size (_ ∷ l) = suc (size l)

  before : Nat → Nat
  before zero    = zero
  before (suc n) = n

  Zero : Nat → Set
  Zero zero    = ⊤
  Zero (suc _) = ⊥

  +-suc : (m n : Nat) → (m + suc n) ≡ suc (m + n)
  +-suc zero    n = refl
  +-suc (suc m) n = cong suc (+-suc m n)

  size-++ : (p s : List Bool) → size (p ++ s) ≡ (size p + size s)
  size-++ []      s = refl
  size-++ (_ ∷ p) s = cong suc (size-++ p s)

  larger : (m n : Nat) → n ≡ suc (m + n) → ⊥
  larger m zero    e = subst Zero e tt
  larger m (suc n) e = larger m n (trans (cong before e) (+-suc m n))

  -- A list is not a proper extension of itself.
  proper : (p : List Bool) (b : Bool) (s : List Bool) → s ≡ (p ++ (b ∷ s)) → ⊥
  proper p b s e = larger (size p) (size s)
    (trans (cong size e) (trans (size-++ p (b ∷ s)) (+-suc (size p) (size s))))

  tail : List Bool → List Bool
  tail []      = []
  tail (_ ∷ l) = l

  head : List Bool → Bool
  head []      = false
  head (b ∷ _) = b

  turn : (p q : List Bool) (s : List Bool) → (p ++ (false ∷ s)) ≡ (q ++ (true ∷ s)) → false ≡ true
  turn []      []      s e = cong head e
  turn []      (_ ∷ q) s e = ⊥-elim (proper q true s (cong tail e))
  turn (_ ∷ p) []      s e = ⊥-elim (proper p false s (sym (cong tail e)))
  turn (_ ∷ p) (_ ∷ q) s e = turn p q s (cong tail e)

  Is-false : Bool → Set
  Is-false false = ⊤
  Is-false true  = ⊥

-- Two computations with sibling supplies never allocate the same identity.
siblings : (s : Supply) {i : ID} → Below (left s) i → Below (right s) i → ⊥
siblings s (p , e) (q , f) = subst Is-false (turn p q s (trans (sym e) f)) tt

-- Nor does either allocate the one of the choice made at `s` itself.
own-left : (s : Supply) → Below (left s) (ident s) → ⊥
own-left s (p , e) = proper p false s e

own-right : (s : Supply) → Below (right s) (ident s) → ⊥
own-right s (p , e) = proper p true s e

------------------------------------------------------------------------
-- Places further inside a supply

within : (p : List Bool) (s : Supply) (i : ID) → Below (p ++ s) i → Below s i
within []          s i b = b
within (false ∷ p) s i b = within p s i (below-left (p ++ s) b)
within (true ∷ p)  s i b = within p s i (below-right (p ++ s) b)

-- Places on two sides of `s` share no identity.
sides : (p q : List Bool) (s : Supply) (i : ID) → Below (p ++ left s) i → Below (q ++ right s) i → ⊥
sides p q s i a b = siblings s (within p (left s) i a) (within q (right s) i b)

------------------------------------------------------------------------
-- The premise on what comes in with the arguments

infix 4 _occurs-in_
_occurs-in_ : {A : Set} → ID → Tree A → Set
i occurs-in ret _        = ⊥
i occurs-in choice j l r = (i ≡ j) ⊎ ((i occurs-in l) ⊎ (i occurs-in r))
i occurs-in fail         = ⊥

Apart : {A : Set} → Supply → Tree A → Set
Apart s t = {i : ID} → i occurs-in t → Below s i → ⊥

-- An argument built at one side of a supply is apart from a callee at the other.
Within : {A : Set} → Supply → Tree A → Set
Within s t = {i : ID} → i occurs-in t → Below s i

apart : {A : Set} (s : Supply) (t : Tree A) → Within (right s) t → Apart (left s) t
apart s t w o b = siblings s b (w o)
