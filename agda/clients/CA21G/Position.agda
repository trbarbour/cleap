{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA21G, the part that runs: the completion at a position of CA20C's path order, and
-- the position of a completion. Both follow one path of the tree and one row. At an open
-- key the false side is a block whose size the open requested keys give, so it is stepped
-- over in one comparison. No list of rows is made. No proof is here.
module CA21G.Position where

open import Kics.Base
open import Agda.Builtin.Nat using (_*_ ; _-_ ; _<_)
open import Kics.Runtime using (ID ; Tree ; Decisions ; ret ; fail ; choice ; decided)
open import CA14C.Program using (Keys ; Bits)
open import CA18D.Word using (need ; consistent)
open import CA20C.Ends using (End ; won ; lost ; halted ; step)
open import CA20C.Assign using (assigned)

private variable
  A : Set

two^ : Nat → Nat
two^ zero    = 1
two^ (suc k) = two^ k * 2

-- The number of rows for a word after some decisions
block : (m : Nat) → Decisions → Keys m → Nat
block m δ ws = two^ (need m δ ws)

------------------------------------------------------------------------
-- 1. Within one path: the rows that are left, `false` first and the first key slowest

row-at  : (m : Nat) → Decisions → Keys m → Nat → Bits m
row-atC : Maybe Bool → (m : Nat) → Decisions → ID → Keys m → Nat → Bits (suc m)
row-in  : Bool → (m : Nat) → Decisions → ID → Keys m → (size k : Nat) → Bits (suc m)
row-at zero    δ _        k = tt
row-at (suc m) δ (i , is) k = row-atC (decided i δ) m δ i is k
row-atC (just b) m δ i is k = b , row-at m δ is k
row-atC nothing  m δ i is k = row-in (k < block m ((i , false) ∷ δ) is) m δ i is (block m ((i , false) ∷ δ) is) k
row-in true  m δ i is s k = false , row-at m ((i , false) ∷ δ) is k
row-in false m δ i is s k = true , row-at m ((i , true) ∷ δ) is (k - s)

index  : (m : Nat) → Decisions → Keys m → Bits m → Nat
indexC : Maybe Bool → (m : Nat) → Decisions → ID → Keys m → Bool → Bits m → Nat
index zero    δ _        _       = 0
index (suc m) δ (i , is) (b , ρ) = indexC (decided i δ) m δ i is b ρ
indexC (just _) m δ i is b     ρ = index m δ is ρ
indexC nothing  m δ i is false ρ = index m ((i , false) ∷ δ) is ρ
indexC nothing  m δ i is true  ρ = block m ((i , false) ∷ δ) is + index m ((i , true) ∷ δ) is ρ

------------------------------------------------------------------------
-- 2. Down the tree. An answer carries its row, its route and how the path ends.

Place : (m : Nat) → Set → Set
Place m A = Bits m × End A

onto : {m : Nat} → ID → Bool → Place m A → Place m A
onto i b (ρ , e) = ρ , step i b e

place-at  : (m : Nat) → Keys m → Nat → Decisions → Tree A → Nat → Place m A
place-atC : Maybe Bool → (m : Nat) → Keys m → Nat → Decisions → ID → Tree A → Tree A → Nat → Place m A
place-in  : Bool → (m : Nat) → Keys m → Nat → Decisions → ID → Tree A → Tree A → (size k : Nat) → Place m A
place-at m ws f δ (ret v)        k = row-at m δ ws k , [] , won v
place-at m ws f δ fail           k = row-at m δ ws k , [] , lost
place-at m ws f δ (choice i l r) k = place-atC (decided i δ) m ws f δ i l r k
place-atC (just false) m ws f       δ i l r k = place-at m ws f δ l k
place-atC (just true)  m ws f       δ i l r k = place-at m ws f δ r k
place-atC nothing      m ws zero    δ i l r k = row-at m δ ws k , [] , halted
place-atC nothing      m ws (suc f) δ i l r k = place-in (k < block m ((i , false) ∷ δ) ws) m ws f δ i l r (block m ((i , false) ∷ δ) ws) k
place-in true  m ws f δ i l r s k = onto i false (place-at m ws f ((i , false) ∷ δ) l k)
place-in false m ws f δ i l r s k = onto i true (place-at m ws f ((i , true) ∷ δ) r (k - s))

-- The same way down, by the row's own bits
rank-of  : (α : ID → Bool) (m : Nat) → Keys m → Nat → Decisions → Tree A → Bits m → Nat
rank-ofC : (α : ID → Bool) → Maybe Bool → (m : Nat) → Keys m → Nat → Decisions → ID → Tree A → Tree A → Bits m → Nat
rank-in  : (α : ID → Bool) → Bool → (m : Nat) → Keys m → Nat → Decisions → ID → Tree A → Tree A → Bits m → Nat
rank-of α m ws f δ (ret _)        ρ = index m δ ws ρ
rank-of α m ws f δ fail           ρ = index m δ ws ρ
rank-of α m ws f δ (choice i l r) ρ = rank-ofC α (decided i δ) m ws f δ i l r ρ
rank-ofC α (just false) m ws f       δ i l r ρ = rank-of α m ws f δ l ρ
rank-ofC α (just true)  m ws f       δ i l r ρ = rank-of α m ws f δ r ρ
rank-ofC α nothing      m ws zero    δ i l r ρ = index m δ ws ρ
rank-ofC α nothing      m ws (suc f) δ i l r ρ = rank-in α (α i) m ws f δ i l r ρ
rank-in α false m ws f δ i l r ρ = rank-of α m ws f ((i , false) ∷ δ) l ρ
rank-in α true  m ws f δ i l r ρ = block m ((i , false) ∷ δ) ws + rank-of α m ws f ((i , true) ∷ δ) r ρ

------------------------------------------------------------------------
-- 3. The two operations, with their refusals

only-if : {X : Set} → Bool → X → Maybe X
only-if true  x = just x
only-if false x = nothing

selected : (m : Nat) → Keys m → Nat → Decisions → Tree A → Nat → Maybe (Place m A)
selected m ws f δ t k = only-if (k < block m δ ws) (place-at m ws f δ t k)

ranked : (m : Nat) → Keys m → Nat → Decisions → Tree A → Bits m → Maybe Nat
ranked m ws f δ t ρ = only-if (consistent m δ ws ρ) (rank-of (assigned m ws δ ρ) m ws f δ t ρ)
