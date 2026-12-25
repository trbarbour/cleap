{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA16C, the program: a bounded search that also reports what it asked of the
-- decisions made BEFORE it. It holds its own decisions apart from those, so a key
-- that it decided itself is answered at home and makes no demand on the incoming
-- state. A key that was open is reported too, also where the fuel is used up.
module CA16C.Footprint where

open import Kics.Base
open import Kics.Runtime
open import CA13I.Replay using (Trace; trace)

-- A key, and what the incoming state answered
Need : Set
Need = ID × Maybe Bool

record Run (A : Set) : Set where
  constructor run-of
  field
    traces    : Outcome (Trace A)
    footprint : List Need
open Run public

asked : {A : Set} → Need → Run A → Run A
asked x r = run-of (traces r) (x ∷ footprint r)

beside : {A : Set} → Run A → Run A → Run A
beside r s = run-of (join (traces r) (traces s)) (footprint r ++ footprint s)

-- `walk n Δ δ t`: Δ was decided by this run, the newest first, and δ before it.
walk     : {A : Set} → Nat → Decisions → Decisions → Tree A → Run A
at-home  : {A : Set} → Maybe Bool → Nat → Decisions → Decisions → ID → Tree A → Tree A → Run A
incoming : {A : Set} → Maybe Bool → Nat → Decisions → Decisions → ID → Tree A → Tree A → Run A
walk n Δ δ (ret v)        = run-of (outcome (trace v Δ n ∷ []) exhausted) []
walk n Δ δ (choice i l r) = at-home (decided i Δ) n Δ δ i l r
walk n Δ δ fail           = run-of (outcome [] exhausted) []
at-home (just false) n Δ δ i l r = walk n Δ δ l
at-home (just true)  n Δ δ i l r = walk n Δ δ r
at-home nothing      n Δ δ i l r = shareᴸ (decided i δ) λ d → asked (i , d) (incoming d n Δ δ i l r)
incoming (just false) n       Δ δ i l r = walk n Δ δ l
incoming (just true)  n       Δ δ i l r = walk n Δ δ r
incoming nothing      zero    Δ δ i l r = run-of (outcome [] cut) []
incoming nothing      (suc n) Δ δ i l r = beside (walk n ((i , false) ∷ Δ) δ l) (walk n ((i , true) ∷ Δ) δ r)

recorded : {A : Set} → Nat → Decisions → Tree A → Run A
recorded n δ t = walk n [] δ t

------------------------------------------------------------------------
-- The test of another state. It looks at the footprint and at that state only.

Matches : List Need → Decisions → Set
Matches []             ε = ⊤
Matches ((i , d) ∷ xs) ε = (decided i ε ≡ d) × Matches xs ε

same-answer : Maybe Bool → Maybe Bool → Bool
same-answer nothing      nothing      = true
same-answer nothing      (just _)     = false
same-answer (just _)     nothing      = false
same-answer (just false) (just false) = true
same-answer (just false) (just true)  = false
same-answer (just true)  (just false) = false
same-answer (just true)  (just true)  = true

matches : List Need → Decisions → Bool
matches []             ε = true
matches ((i , d) ∷ xs) ε = same-answer (decided i ε) d && matches xs ε

------------------------------------------------------------------------
-- Two branches can ask the same of the incoming state. Once is enough.

listed : Need → List Need → Bool
listed x             []             = false
listed (i , d) ((j , e) ∷ xs) = (sameID i j && same-answer d e) || listed (i , d) xs

add  : Need → List Need → List Need
addB : Bool → Need → List Need → List Need
add x xs = addB (listed x xs) x xs
addB true  x xs = xs
addB false x xs = x ∷ xs

once : List Need → List Need
once []       = []
once (x ∷ xs) = shareᴸ (once xs) (add x)
