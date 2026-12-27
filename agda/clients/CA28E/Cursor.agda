{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA28E, the part that runs: a cursor for CA26F's pages. It holds the solution that comes
-- next. To advance it adds one to the solution's free digits, the last requested one first. A digit
-- that goes from 1 to 0 carries, and the first 0 ends the walk, so all that is older stays as it
-- is. A requested key that copies an older one gets its bit anew if something older has changed. A
-- row is only made when it is served. No proof is here.
module CA28E.Cursor where

open import Kics.Base
open import CA13H.Language using (Val)
open import CA13H.Store using (Form ; Store ; val)
open import CA14C.Program using (Bits)
open import CA15A.Translate using (row)
open import CA26F.Digits using (with-bit ; unrank)

private variable
  A : Set

------------------------------------------------------------------------
-- 1. The next solution. `nothing`: there was none after this one.

next : (n : Nat) → Store n → Val n → Maybe (Val n)
turn : Bool → (n : Nat) → Store n → Val n → Maybe (Val (suc n))
copy : (n : Nat) → Form n → Maybe (Val n) → Maybe (Val (suc n))
next zero    σ             ρ       = nothing
next (suc n) (σ , nothing) (ρ , b) = turn b n σ ρ
next (suc n) (σ , just h)  (ρ , _) = copy n h (next n σ ρ)
turn false n σ ρ = just (ρ , true)
turn true  n σ ρ = with-bit false (next n σ ρ)
copy n h nothing  = nothing
copy n h (just ρ) = just (ρ , val n ρ h)

------------------------------------------------------------------------
-- 2. A cursor, and what a caller uses. The store is made once, by `CA26F.Block.solutions`.

Cursor : Nat → Set
Cursor m = Maybe (Val m)

open-at : (m : Nat) → Maybe (Store m) → Nat → Cursor m
open-at m nothing  k = nothing
open-at m (just σ) k = unrank m σ k

advance : (m : Nat) → Store m → Cursor m → Cursor m
advance m σ nothing  = nothing
advance m σ (just ρ) = next m σ ρ

record Page (m : Nat) : Set where
  constructor page-of
  field
    rows : List (Bits m)
    rest : Cursor m
open Page public

-- `p` is an argument, so that both fields read the same page.
front : {m : Nat} → Bits m → Page m → Page m
front ρ p = page-of (ρ ∷ rows p) (rest p)

-- The next `n` rows, or as many as there are, and the cursor behind them
serve-from : (m : Nat) → Store m → Nat → Cursor m → Page m
serve-from m σ zero    c        = page-of [] c
serve-from m σ (suc n) nothing  = page-of [] nothing
serve-from m σ (suc n) (just ρ) = front (row m ρ) (serve-from m σ n (next m σ ρ))

serve : (m : Nat) → Maybe (Store m) → Nat → Cursor m → Page m
serve m nothing  n c = page-of [] nothing
serve m (just σ) n c = serve-from m σ n c

-- One page after the other
pages : (m : Nat) → Maybe (Store m) → List Nat → Cursor m → List (List (Bits m))
pages m s []       c = []
pages m s (n ∷ ns) c = go (serve m s n c)
  where
  go : Page m → List (List (Bits m))
  go p = rows p ∷ pages m s ns (rest p)
