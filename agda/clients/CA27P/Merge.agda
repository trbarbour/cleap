{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA27P, the part that runs, on CA13H's stores: numbers for the rows of several blocks
-- together, in the order of the rows. All blocks are solved over the same unknowns, the first
-- requested key oldest. An unknown is read for all blocks at once: an open one halves a block's
-- rows, and a defined one keeps them all or none. So the number of rows with `false` there, given
-- the bits chosen before, is a sum over the blocks that are left. No row before the wanted one
-- is made. There is no proof here.
module CA27P.Merge where

open import Kics.Base
open import Agda.Builtin.Nat using (_-_ ; _<_)
open import CA13H.Brute using (same)
open import CA13H.Language using (Val)
open import CA13H.Store using (Form ; Store ; val)
open import CA14C.Program using (map)

private variable
  X : Set
  n : Nat

------------------------------------------------------------------------
-- 1. Blocks that carry a label and a weight. The weight is the number of whole rows for each
-- way to choose the unknowns read so far.

Solved : Nat → Set → Set
Solved n X = Store n × X

Weighed : Set → Set
Weighed X = Nat × X

weight : List (Weighed X) → Nat
weight []             = 0
weight ((w , _) ∷ xs) = w + weight xs

heavier : Maybe (Form n) → Nat → Nat
heavier nothing  w = w + w
heavier (just _) w = w

-- The newest unknown goes into the label, until the older ones are chosen.
Later : Nat → Set → Set
Later n X = Maybe (Form n) × Weighed X

aside : Solved (suc n) (Weighed X) → Solved n (Weighed (Later n X))
aside ((σ , h) , (w , x)) = σ , heavier h w , h , w , x

-- With the older unknowns chosen: may the next one have this bit?
allows : (n : Nat) → Maybe (Form n) → Val n → Bool → Bool
allows n nothing  θ b = true
allows n (just h) θ b = same b (val n θ h)

put-if : {A : Set} → Bool → A → List A → List A
put-if true  x xs = x ∷ xs
put-if false x xs = xs

going : (n : Nat) → Val n → Bool → List (Weighed (Later n X)) → List (Weighed X)
going n θ b []                 = []
going n θ b ((_ , h , x) ∷ xs) = put-if (allows n h θ b) x (going n θ b xs)

------------------------------------------------------------------------
-- 2. From a number to the row, and from a row to its number

-- A row, the labels of the blocks that have it, and which of them is meant
record Spot (n : Nat) (X : Set) : Set where
  constructor spot
  field
    bits  : Val n
    there : List (Weighed X)
    left  : Nat
open Spot public

if-below : {A : Set} → Bool → A → Maybe A
if-below true  x = just x
if-below false x = nothing

labels : List (Solved n X) → List X
labels = map snd

pick   : (n : Nat) → List (Solved n (Weighed X)) → Nat → Maybe (Spot n X)
narrow : (n : Nat) → Maybe (Spot n (Later n X)) → Maybe (Spot (suc n) X)
halves : (n : Nat) → Val n → List (Weighed (Later n X)) → (low : List (Weighed X)) → (size k : Nat) → Spot (suc n) X
half   : Bool → (n : Nat) → Val n → List (Weighed (Later n X)) → (low : List (Weighed X)) → (size k : Nat) → Spot (suc n) X
pick zero    bs k = if-below (k < weight (labels bs)) (spot tt (labels bs) k)
pick (suc n) bs k = narrow n (pick n (map aside bs) k)
narrow n nothing              = nothing
narrow n (just (spot θ xs k)) = just (halves n θ xs (going n θ false xs) (weight (going n θ false xs)) k)
halves n θ xs low s k = half (k < s) n θ xs low s k
half true  n θ xs low s k = spot (θ , false) low k
half false n θ xs low s k = spot (θ , true) (going n θ true xs) (k - s)

-- How many come before the row, and the labels of the blocks that have it
before  : (n : Nat) → List (Solved n (Weighed X)) → Val n → Nat × List (Weighed X)
further : (n : Nat) → Val n → Bool → Nat × List (Weighed (Later n X)) → Nat × List (Weighed X)
before zero    bs _       = 0 , labels bs
before (suc n) bs (θ , b) = further n θ b (before n (map aside bs) θ)
further n θ false (r , xs) = r , going n θ false xs
further n θ true  (r , xs) = r + weight (going n θ false xs) , going n θ true xs

------------------------------------------------------------------------
-- 3. At the start every weight is one: all unknowns are read.

one-each : Solved n X → Solved n (Weighed X)
one-each (σ , x) = σ , 1 , x

-- All rows together, a row of two blocks counted twice. The unknowns are read as in `pick`.
total : (n : Nat) → List (Solved n (Weighed X)) → Nat
total zero    bs = weight (labels bs)
total (suc n) bs = total n (map aside bs)
