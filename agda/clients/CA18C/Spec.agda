{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA18C, the specification: what the successes of a lazy search stand for, written
-- out row by row and then filtered. It uses CA15B's programs, paths and regions. It knows
-- no store and no answer with open unknowns.
module CA18C.Spec where

open import Kics.Base
open import Kics.Bag using (each)
open import CA13H.Language using (Val; Problem)
open import CA13H.Brute using (sift; passes-all)
open import CA15B.Program using (Bits; Var; at; Lazy; Partial; none)
open import CA15B.Regions using (Path; answer; failure; waiting; paths)
open import CA15B.Count using (fill)
open import CA15D.Rows using (map)

-- What a leaf returns: k visible bits. Each one is a bit, or a bit of the common context,
-- perhaps negated. It may well be one that the path hasn't read.
Shows : Nat → Set
Shows n = Bool × Maybe (Var n)

Shown : Nat → Nat → Set
Shown n zero    = ⊤
Shown n (suc k) = Shown n k × Shows n

flipped : Bool → Bool → Bool
flipped true  true  = false
flipped true  false = true
flipped false b     = b

shows : (n : Nat) → Shows n → Bits n → Bool
shows n (p , nothing) ρ = p
shows n (p , just i)  ρ = flipped p (at n i ρ)

seen-under : (n k : Nat) → Shown n k → Bits n → Val k
seen-under n zero    s       ρ = tt
seen-under n (suc k) (s , f) ρ = seen-under n k s ρ , shows n f ρ

-- The programs: `n` bits that all alternatives have in common, and leaves with `k` visible
-- bits. A choice between two alternatives is one of the `n` bits (`CA15B.Later.either`).
Search : Nat → Nat → Set
Search n k = Lazy n (Shown n k)

-- One completion of one derivation. The tag is what the path has read. The row gives all
-- bits, also those that nobody has read. The last part is all that the caller sees.
Tagged : Nat → Nat → Set
Tagged n k = Partial n × (Bits n × Val k)

visible : {n k : Nat} → Tagged n k → Val k
visible (_ , _ , v) = v

-- Expand first. Failures and stopped paths have no rows here.
expand : (n k : Nat) → Path n (Shown n k) → List (Tagged n k)
expand n k (σ , answer s)  = map (λ ρ → σ , ρ , seen-under n k s ρ) (fill n σ)
expand n k (σ , failure)   = []
expand n k (σ , waiting u) = []

expanded : (n k f : Nat) → Search n k → List (Tagged n k)
expanded n k f t = each (paths n f (none n) t) (expand n k)

-- Then filter, by conditions on what is seen.
filtered : (n k : Nat) → Problem k → List (Tagged n k) → List (Tagged n k)
filtered n k cs = sift (λ e → passes-all k cs (visible {n} e))
