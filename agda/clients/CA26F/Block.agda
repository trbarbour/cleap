{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA26F, the part that runs, for one block of a plan and a request. The block's conditions
-- are said of the POSITIONS OF THE REQUEST: a key that is requested becomes its first position
-- there, and any other key the bit that was decided for it. CA19B's conditions for the request
-- are put in front. CA15A solves them once, with the first requested key as the oldest unknown.
-- A requested key outside the block is in no condition, so it stays open. No proof is here.
module CA26F.Block where

open import Kics.Base
open import Kics.Runtime using (ID ; Decisions ; sameID ; decided)
open import CA14C.Program using (Keys ; Bits ; Term ; bit ; var ; Atom ; _≐_ ; _≠_ ; Guards ; map)
open import CA13H.Language using (Val)
open import CA13H.Store using (Store)
open import CA15A.Translate using (row ; aged)
open import CA15A.Solve using (store)
open import CA18D.Word using (key-at)
open import CA19B.Told using (later-term ; told)
open import CA20C.Assign using (or-false)
open import CA26F.Digits

------------------------------------------------------------------------
-- 1. The block's conditions, said of the request

here-or : {m : Nat} → Bool → Term m → Term (suc m)
here-or true  t = var (inl tt)
here-or false t = later-term t

-- The first requested position with the key, or else a constant
place : (m : Nat) → Keys m → Bool → ID → Term m
place zero    _        c i = bit c
place (suc m) (j , js) c i = here-or (sameID i j) (place m js c i)

module _ (m : Nat) (ws : Keys m) (δ : Decisions) (n : Nat) (ks : Keys n) where

  carried-term : Term n → Term m
  carried-term (bit b) = bit b
  carried-term (var x) = place m ws (or-false (decided (key-at n ks x) δ)) (key-at n ks x)

  carried-atom : Atom n → Atom m
  carried-atom (s ≐ t) = carried-term s ≐ carried-term t
  carried-atom (s ≠ t) = carried-term s ≠ carried-term t

  carried : Guards n → Guards m
  carried = map carried-atom

  conditions : Guards n → Guards m
  conditions gs = told m δ ws ++ carried gs

  -- To be made once and used for every number and row. `nothing`: no assignment wins.
  Solutions : Set
  Solutions = Maybe (Store m)

  solutions : Guards n → Solutions
  solutions gs = store m (conditions gs)

------------------------------------------------------------------------
-- 2. What a caller uses

-- The number of winners is two to this power. `nothing`: there are none.
digits : (m : Nat) → Maybe (Store m) → Maybe Nat
digits m nothing  = nothing
digits m (just σ) = just (opens m σ)

row-shown : (m : Nat) → Maybe (Val m) → Maybe (Bits m)
row-shown m nothing  = nothing
row-shown m (just θ) = just (row m θ)

row-of : (m : Nat) → Maybe (Store m) → Nat → Maybe (Bits m)
row-of m nothing  k = nothing
row-of m (just σ) k = row-shown m (unrank m σ k)

number-of : (m : Nat) → Maybe (Store m) → Bits m → Maybe Nat
number-of m nothing  ρ = nothing
number-of m (just σ) ρ = rank m σ (aged m ρ)

-- `n` winners from the number `k` on, or as many as there are
page      : (m : Nat) → Maybe (Store m) → (k n : Nat) → List (Bits m)
page-from : (m : Nat) → Maybe (Store m) → (k n : Nat) → Maybe (Bits m) → List (Bits m)
page m s k zero    = []
page m s k (suc n) = page-from m s k n (row-of m s k)
page-from m s k n nothing  = []
page-from m s k n (just ρ) = ρ ∷ page m s (suc k) n
