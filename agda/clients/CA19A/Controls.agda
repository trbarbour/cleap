{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA19A, closed cases with results written by hand, and two wrong clients refuted.
module CA19A.Controls where

open import Kics.Base
open import Kics.Bag using (_≅_; to; from; cong)
open import Kics.Runtime
open import CA14C.Program
open import CA14C.Contract using (≤-or-more; at-fuel)
open import CA14C.Project using (size)
open import CA15A.Solve using (by-store)
open import CA18D.Word using (need)
open import CA19A.Compile
open import CA19A.Client

a b : ID
a = false ∷ []
b = true ∷ []

whole : {n : Nat} → Bits n → Bits n
whole ρ = ρ

⟨_,_⟩ : Bool → Bool → Bits 2
⟨ p , q ⟩ = p , q , tt
⟦_,_,_⟧ : Bool → Bool → Bool → Bits 3
⟦ p , q , r ⟧ = p , q , r , tt

x y : Var 2
x = inl tt
y = inr (inl tt)
p₁ p₂ p₃ : Var 3
p₁ = inl tt
p₂ = inr (inl tt)
p₃ = inr (inr (inl tt))

------------------------------------------------------------------------
-- 1. The smallest case that CA15A's solver doesn't cover: one key drawn twice

twice : Keys 2
twice = a , a , tt

twice-added : added 2 [] twice ≡ var x ≐ var y ∷ []
twice-added = refl
twice-solved : (solved 2 [] twice [] ≡ ⟨ false , false ⟩ ∷ ⟨ true , true ⟩ ∷ []) × (size (by-store 2 []) ≡ 4)
twice-solved = refl , refl

-- A path and its position, both ways
on-the-right : Derivation [] (program 2 twice [] whole) ⟨ true , true ⟩
on-the-right = inr refl
its-position : to (path≅position 2 [] twice [] ⟨ true , true ⟩) on-the-right ≡ inr (inl refl)
its-position = refl
and-back : from (path≅position 2 [] twice [] ⟨ true , true ⟩) (inr (inl refl)) ≡ on-the-right
and-back = refl

------------------------------------------------------------------------
-- 2. The empty word, and a word that is decided altogether. No fuel is needed.

empty : (added 0 ((a , true) ∷ []) tt ≡ []) × (outcome-at 0 0 ((a , true) ∷ []) tt [] whole ≡ outcome (tt ∷ []) exhausted)
empty = refl , refl

before : Decisions
before = (b , false) ∷ (a , true) ∷ []

-- One constant for each decided key, at its first position. The repeat is an equality.
all-preset : (added 3 before (a , b , a , tt) ≡ var p₁ ≐ bit true ∷ var p₂ ≐ bit false ∷ var p₁ ≐ var p₃ ∷ [])
           × (outcome-at 0 3 before (a , b , a , tt) [] whole ≡ outcome (⟦ true , false , true ⟧ ∷ []) exhausted)
all-preset = refl , refl

-- Three positions with one key: both repeats refer to the first.
thrice : added 3 [] (a , a , a , tt) ≡ var p₁ ≐ var p₂ ∷ var p₁ ≐ var p₃ ∷ []
thrice = refl

------------------------------------------------------------------------
-- 3. A decision that a later one shadows doesn't count.

shadowed : (added 2 ((a , true) ∷ (a , false) ∷ []) twice ≡ var x ≐ bit true ∷ var x ≐ var y ∷ [])
         × (outcome-at 0 2 ((a , true) ∷ (a , false) ∷ []) twice [] whole ≡ outcome (⟨ true , true ⟩ ∷ []) exhausted)
shadowed = refl , refl

------------------------------------------------------------------------
-- 4. The keys in the other order. The positions decide the order of the rows.

four-rows : List (Bits 3)
four-rows = ⟦ false , false , false ⟧ ∷ ⟦ false , true , false ⟧ ∷ ⟦ true , false , true ⟧ ∷ ⟦ true , true , true ⟧ ∷ []

other-order : (solved 3 [] (a , b , a , tt) [] ≡ four-rows) × (solved 3 [] (b , a , b , tt) [] ≡ four-rows)
other-order = refl , refl

------------------------------------------------------------------------
-- 5. Guards that contradict the keys. The search still pays for its draw.

differ : Guards 2
differ = var x ≠ var y ∷ []

-- The guards alone have two rows.
incompatible : (by-store 2 differ ≡ ⟨ false , true ⟩ ∷ ⟨ true , false ⟩ ∷ [])
             × (outcome-at 1 2 [] twice differ whole ≡ outcome [] exhausted)
             × (outcome-at 0 2 [] twice differ whole ≡ outcome [] cut)
             × (search 0 [] (program 2 twice differ whole) ≡ outcome [] cut)
incompatible = refl , refl , refl , refl

against-decision : (outcome-at 1 2 ((a , false) ∷ []) (a , b , tt) (var x ≐ bit true ∷ []) whole ≡ outcome [] exhausted)
                 × (outcome-at 0 2 ((a , false) ∷ []) (a , b , tt) (var x ≐ bit true ∷ []) whole ≡ outcome [] cut)
against-decision = refl , refl

------------------------------------------------------------------------
-- 6. The client returns the first position only. Each value stands twice, for the two
-- values of `b`, and the search gives the same.

first-only : Bits 3 → Bool
first-only (p , _) = p

visible-twice : (outcome-at 2 3 [] (a , b , a , tt) [] first-only ≡ outcome (false ∷ false ∷ true ∷ true ∷ []) exhausted)
              × (search 2 [] (program 3 (a , b , a , tt) [] first-only) ≡ outcome (false ∷ false ∷ true ∷ true ∷ []) exhausted)
visible-twice = refl , refl

------------------------------------------------------------------------
-- 7. One unit short, with rows

one-short : (need 3 [] (b , a , b , tt) ≡ 2)
          × (outcome-at 1 3 [] (b , a , b , tt) [] whole ≡ outcome [] cut)
          × (search 1 [] (program 3 (b , a , b , tt) [] whole) ≡ outcome [] cut)
one-short = refl , refl , refl

------------------------------------------------------------------------
-- 8. Two wrong clients, each wrong in one respect

-- It compares the fuel with the length of the word.
by-length : (f n : Nat) → Decisions → Keys n → Guards n → Outcome (Bits n)
by-length f n δ ks gs = at-fuel {n = n} {f} (≤-or-more n f) (map whole (solved n δ ks gs))

length-wrong : ((f n : Nat) (δ : Decisions) (ks : Keys n) (gs : Guards n) → search f δ (program n ks gs whole) ≡ by-length f n δ ks gs) → ⊥
length-wrong h with h 1 2 [] twice []
... | ()

-- It has the decided bit at the first position of a key and forgets the repeats.
without-repeats : (n : Nat) → Decisions → Keys n → Guards n
without-repeats n δ ks = constants (added n δ ks)
  where
  constants : Guards n → Guards n
  constants []                        = []
  constants ((var i ≐ var j) ∷ gs)    = constants gs
  constants (g ∷ gs)                  = g ∷ constants gs

forgetful : (n : Nat) → Decisions → Keys n → Guards n → List (Bits n)
forgetful n δ ks gs = by-store n (without-repeats n δ ks ++ gs)

repeats-needed : ((n : Nat) (δ : Decisions) (ks : Keys n) (gs : Guards n) → answers (search n δ (program n ks gs whole)) ≡ forgetful n δ ks gs) → ⊥
repeats-needed h with h 2 [] twice []
... | ()

-- Unlike CA18D's row predicate, a decided key shows this fault too: its repeat has no
-- constant of its own.
decided-shows-it : (forgetful 2 ((a , true) ∷ []) twice [] ≡ ⟨ true , false ⟩ ∷ ⟨ true , true ⟩ ∷ [])
                 × (solved 2 ((a , true) ∷ []) twice [] ≡ ⟨ true , true ⟩ ∷ [])
decided-shows-it = refl , refl
