{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA23E, the part that runs: where the assignment at a position of CA20C's path order
-- goes when the search gets `g` more units of fuel, and where it came from. Both go down the
-- old path once. Only below a halted end is the row renumbered. No list of rows is made, and
-- no proof is here.
module CA23E.Carry where

open import Kics.Base
open import Agda.Builtin.Nat using (_-_ ; _<_)
open import Kics.Runtime using (ID ; Tree ; Decisions ; ret ; fail ; choice ; decided)
open import CA14C.Program using (Keys ; Bits)
open import CA20C.Assign using (assigned)
open import CA21G.Position

private variable
  A : Set

------------------------------------------------------------------------
-- 1. From fuel `f` to fuel `f + g`

carry   : (m : Nat) → Keys m → (f g : Nat) → Decisions → Tree A → Nat → Nat
carryC  : Maybe Bool → (m : Nat) → Keys m → (f g : Nat) → Decisions → ID → Tree A → Tree A → Nat → Nat
carry-in : Bool → (m : Nat) → Keys m → (f g : Nat) → Decisions → ID → Tree A → Tree A → (size k : Nat) → Nat
renumber : (m : Nat) → Keys m → Nat → Decisions → ID → Tree A → Tree A → Bits m → Nat
carry m ws f g δ (ret _)        k = k
carry m ws f g δ fail           k = k
carry m ws f g δ (choice i l r) k = carryC (decided i δ) m ws f g δ i l r k
carryC (just false) m ws f       g δ i l r k = carry m ws f g δ l k
carryC (just true)  m ws f       g δ i l r k = carry m ws f g δ r k
carryC nothing      m ws zero    g δ i l r k = renumber m ws g δ i l r (row-at m δ ws k)
carryC nothing      m ws (suc f) g δ i l r k = carry-in (k < block m ((i , false) ∷ δ) ws) m ws f g δ i l r (block m ((i , false) ∷ δ) ws) k
carry-in true  m ws f g δ i l r s k = carry m ws f g ((i , false) ∷ δ) l k
carry-in false m ws f g δ i l r s k = s + carry m ws f g ((i , true) ∷ δ) r (k - s)
renumber m ws g δ i l r ρ = rank-ofC (assigned m ws δ ρ) nothing m ws g δ i l r ρ

------------------------------------------------------------------------
-- 2. From fuel `f + g` back to fuel `f`

carry-back : (m : Nat) → Keys m → (f g : Nat) → Decisions → Tree A → Nat → Nat
backC      : Maybe Bool → (m : Nat) → Keys m → (f g : Nat) → Decisions → ID → Tree A → Tree A → Nat → Nat
back-in    : Bool → (m : Nat) → Keys m → (f g : Nat) → Decisions → ID → Tree A → Tree A → (size k : Nat) → Nat
carry-back m ws f g δ (ret _)        k = k
carry-back m ws f g δ fail           k = k
carry-back m ws f g δ (choice i l r) k = backC (decided i δ) m ws f g δ i l r k
backC (just false) m ws f       g δ i l r k = carry-back m ws f g δ l k
backC (just true)  m ws f       g δ i l r k = carry-back m ws f g δ r k
backC nothing      m ws zero    g δ i l r k = index m δ ws (fst (place-atC nothing m ws g δ i l r k))
backC nothing      m ws (suc f) g δ i l r k = back-in (k < block m ((i , false) ∷ δ) ws) m ws f g δ i l r (block m ((i , false) ∷ δ) ws) k
back-in true  m ws f g δ i l r s k = carry-back m ws f g ((i , false) ∷ δ) l k
back-in false m ws f g δ i l r s k = s + carry-back m ws f g ((i , true) ∷ δ) r (k - s)

------------------------------------------------------------------------
-- 3. What a caller has: a position past the end is refused.

carried : (m : Nat) → Keys m → (f g : Nat) → Decisions → Tree A → Nat → Maybe Nat
carried m ws f g δ t k = only-if (k < block m δ ws) (carry m ws f g δ t k)

carried-back : (m : Nat) → Keys m → (f g : Nat) → Decisions → Tree A → Nat → Maybe Nat
carried-back m ws f g δ t k = only-if (k < block m δ ws) (carry-back m ws f g δ t k)

------------------------------------------------------------------------
-- 4. The block of the old end at a position: where it begins, and how many rows it has

start   : (m : Nat) → Keys m → Nat → Decisions → Tree A → Nat → Nat
startC  : Maybe Bool → (m : Nat) → Keys m → Nat → Decisions → ID → Tree A → Tree A → Nat → Nat
start-in : Bool → (m : Nat) → Keys m → Nat → Decisions → ID → Tree A → Tree A → (size k : Nat) → Nat
start m ws f δ (ret _)        k = 0
start m ws f δ fail           k = 0
start m ws f δ (choice i l r) k = startC (decided i δ) m ws f δ i l r k
startC (just false) m ws f       δ i l r k = start m ws f δ l k
startC (just true)  m ws f       δ i l r k = start m ws f δ r k
startC nothing      m ws zero    δ i l r k = 0
startC nothing      m ws (suc f) δ i l r k = start-in (k < block m ((i , false) ∷ δ) ws) m ws f δ i l r (block m ((i , false) ∷ δ) ws) k
start-in true  m ws f δ i l r s k = start m ws f ((i , false) ∷ δ) l k
start-in false m ws f δ i l r s k = s + start m ws f ((i , true) ∷ δ) r (k - s)

------------------------------------------------------------------------
-- 5. The nodes of the tree that each function looks at. The clauses follow those of
-- `place-at`, `rank-of` and `carry`, with one for each node.

looks-select  : (m : Nat) → Keys m → Nat → Decisions → Tree A → Nat → Nat
looks-selectC : Maybe Bool → (m : Nat) → Keys m → Nat → Decisions → ID → Tree A → Tree A → Nat → Nat
looks-select-in : Bool → (m : Nat) → Keys m → Nat → Decisions → ID → Tree A → Tree A → (size k : Nat) → Nat
looks-select m ws f δ (ret _)        k = 1
looks-select m ws f δ fail           k = 1
looks-select m ws f δ (choice i l r) k = suc (looks-selectC (decided i δ) m ws f δ i l r k)
looks-selectC (just false) m ws f       δ i l r k = looks-select m ws f δ l k
looks-selectC (just true)  m ws f       δ i l r k = looks-select m ws f δ r k
looks-selectC nothing      m ws zero    δ i l r k = 0
looks-selectC nothing      m ws (suc f) δ i l r k = looks-select-in (k < block m ((i , false) ∷ δ) ws) m ws f δ i l r (block m ((i , false) ∷ δ) ws) k
looks-select-in true  m ws f δ i l r s k = looks-select m ws f ((i , false) ∷ δ) l k
looks-select-in false m ws f δ i l r s k = looks-select m ws f ((i , true) ∷ δ) r (k - s)

looks-rank  : (ID → Bool) → Nat → Decisions → Tree A → Nat
looks-rankC : (ID → Bool) → Maybe Bool → Nat → Decisions → ID → Tree A → Tree A → Nat
looks-rank-in : (ID → Bool) → Bool → Nat → Decisions → ID → Tree A → Tree A → Nat
looks-rank α f δ (ret _)        = 1
looks-rank α f δ fail           = 1
looks-rank α f δ (choice i l r) = suc (looks-rankC α (decided i δ) f δ i l r)
looks-rankC α (just false) f       δ i l r = looks-rank α f δ l
looks-rankC α (just true)  f       δ i l r = looks-rank α f δ r
looks-rankC α nothing      zero    δ i l r = 0
looks-rankC α nothing      (suc f) δ i l r = looks-rank-in α (α i) f δ i l r
looks-rank-in α false f δ i l r = looks-rank α f ((i , false) ∷ δ) l
looks-rank-in α true  f δ i l r = looks-rank α f ((i , true) ∷ δ) r

looks-carry  : (m : Nat) → Keys m → (f g : Nat) → Decisions → Tree A → Nat → Nat
looks-carryC : Maybe Bool → (m : Nat) → Keys m → (f g : Nat) → Decisions → ID → Tree A → Tree A → Nat → Nat
looks-carry-in : Bool → (m : Nat) → Keys m → (f g : Nat) → Decisions → ID → Tree A → Tree A → (size k : Nat) → Nat
looks-renumber : (m : Nat) → Keys m → Nat → Decisions → ID → Tree A → Tree A → Bits m → Nat
looks-carry m ws f g δ (ret _)        k = 1
looks-carry m ws f g δ fail           k = 1
looks-carry m ws f g δ (choice i l r) k = suc (looks-carryC (decided i δ) m ws f g δ i l r k)
looks-carryC (just false) m ws f       g δ i l r k = looks-carry m ws f g δ l k
looks-carryC (just true)  m ws f       g δ i l r k = looks-carry m ws f g δ r k
looks-carryC nothing      m ws zero    g δ i l r k = looks-renumber m ws g δ i l r (row-at m δ ws k)
looks-carryC nothing      m ws (suc f) g δ i l r k = looks-carry-in (k < block m ((i , false) ∷ δ) ws) m ws f g δ i l r (block m ((i , false) ∷ δ) ws) k
looks-carry-in true  m ws f g δ i l r s k = looks-carry m ws f g ((i , false) ∷ δ) l k
looks-carry-in false m ws f g δ i l r s k = looks-carry m ws f g ((i , true) ∷ δ) r (k - s)
looks-renumber m ws g δ i l r ρ = looks-rankC (assigned m ws δ ρ) nothing g δ i l r
