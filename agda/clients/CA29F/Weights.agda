{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA29F, the part that runs: the weight of a tuple. Each free class of CA13H's store has a
-- weight for `false` and one for `true`, and a row weighs the product over the classes. CA27E takes
-- a tuple back to its rows, with one bit for each hidden class. So the rows of a tuple together
-- weigh a product as well: for a class that is seen the weight of its bit, and for a hidden one the
-- sum of its two weights. The names are gone through once. No row is made. There is no proof here.
module CA29F.Weights where

open import Kics.Base
open import Agda.Builtin.Nat using (_*_)
open import CA13H.Language using (Val ; Problem)
open import CA13H.Store using (Form ; Store ; solve)
open import CA15D.Rows using (Row)
open import CA21J.Tuples using (Selection)
open import CA24K.Classes using (as-row ; older ; mentions)
open import CA24K.Image using (nought)
open import CA27E.Extend using (shown-bit ; turn-if)

------------------------------------------------------------------------
-- 1. Weights

-- For `false`, and for `true`
Pair : Set
Pair = Nat × Nat

chosen : Pair → Bool → Nat
chosen (p , q) false = p
chosen (p , q) true  = q

both : Pair → Nat
both (p , q) = p + q

-- One pair for each free class. The class is that of the free name, and the pair is about its bit.
Weights : (w : Nat) → Store w → Set
Weights zero    σ             = ⊤
Weights (suc w) (σ , just _)  = Weights w σ
Weights (suc w) (σ , nothing) = Weights w σ × Pair

row-weight : (w : Nat) (σ : Store w) → Weights w σ → Val w → Nat
row-weight zero    σ             W       θ       = 1
row-weight (suc w) (σ , just _)  W       (ω , b) = row-weight w σ W ω
row-weight (suc w) (σ , nothing) (W , p) (ω , b) = row-weight w σ W ω * chosen p b

-- A pair for every name. The store keeps those of its free names, and the others count for nothing.
Table : Nat → Set
Table zero    = ⊤
Table (suc w) = Table w × Pair

taken : (w : Nat) (σ : Store w) → Table w → Weights w σ
taken zero    σ             T       = tt
taken (suc w) (σ , just _)  (T , p) = taken w σ T
taken (suc w) (σ , nothing) (T , p) = taken w σ T , p

------------------------------------------------------------------------
-- 2. The weight of a tuple, name by name

fibre  : (w j : Nat) (σ : Store w) → Row w j → Weights w σ → Val j → Nat
fibre′ : (m : Bool) (w j : Nat) (σ : Store w) → Row (suc w) j → Weights w σ → Pair → Val j → Nat
seen   : (b : Bool) (w j : Nat) (σ : Store w) → Row (suc w) j → Weights w σ → Pair → Val j → Nat
fibre zero    j σ             r W       v = 1
fibre (suc w) j (σ , just h)  r W       v = fibre w j σ (older w j h r) W v
fibre (suc w) j (σ , nothing) r (W , p) v = fibre′ (mentions w j r) w j σ r W p v
fibre′ true  w j σ r W p v = seen (shown-bit w j r v) w j σ r W p v
fibre′ false w j σ r W p v = fibre w j σ (older w j nought r) W v * both p
seen b w j σ r W p v = fibre w j σ (older w j nought r) W (turn-if b w j r v) * chosen p b

------------------------------------------------------------------------
-- 3. The two factors apart. The hidden one doesn't depend on the tuple.

fixed  : (w j : Nat) (σ : Store w) → Row w j → Weights w σ → Val j → Nat
fixed′ : (m : Bool) (w j : Nat) (σ : Store w) → Row (suc w) j → Weights w σ → Pair → Val j → Nat
bit-of : (b : Bool) (w j : Nat) (σ : Store w) → Row (suc w) j → Weights w σ → Pair → Val j → Nat
fixed zero    j σ             r W       v = 1
fixed (suc w) j (σ , just h)  r W       v = fixed w j σ (older w j h r) W v
fixed (suc w) j (σ , nothing) r (W , p) v = fixed′ (mentions w j r) w j σ r W p v
fixed′ true  w j σ r W p v = bit-of (shown-bit w j r v) w j σ r W p v
fixed′ false w j σ r W p v = fixed w j σ (older w j nought r) W v
bit-of b w j σ r W p v = fixed w j σ (older w j nought r) W (turn-if b w j r v) * chosen p b

if-hidden : Bool → Pair → Nat → Nat
if-hidden true  p n = n
if-hidden false p n = n * both p

hidden-sum : (w j : Nat) (σ : Store w) → Row w j → Weights w σ → Nat
hidden-sum zero    j σ             r W       = 1
hidden-sum (suc w) j (σ , just h)  r W       = hidden-sum w j σ (older w j h r) W
hidden-sum (suc w) j (σ , nothing) r (W , p) = if-hidden (mentions w j r) p (hidden-sum w j σ (older w j nought r) W)

-- All rows of the store together
whole : (w : Nat) (σ : Store w) → Weights w σ → Nat
whole zero    σ             W       = 1
whole (suc w) (σ , just _)  W       = whole w σ W
whole (suc w) (σ , nothing) (W , p) = whole w σ W * both p

------------------------------------------------------------------------
-- 4. For the caller's conditions. `nothing`: they contradict each other.

in-store : (w j : Nat) → Selection w j → Table w → Val j → Maybe (Store w) → Maybe Nat
in-store w j s T v nothing  = nothing
in-store w j s T v (just σ) = just (fibre w j σ (as-row w j s) (taken w σ T) v)

tuple-weight : (w j : Nat) → Selection w j → Problem w → Table w → Val j → Maybe Nat
tuple-weight w j s ds T v = in-store w j s T v (solve w ds)
