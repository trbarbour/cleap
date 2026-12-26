{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA22E, plans beside those of CA20B: wide blocks, and blocks without an answer.
module CA22E.Plans where

open import Kics.Base
open import Kics.Runtime
open import CA14C.Program
open import CA19B.Plan
open import CA20B.Plans

-- d bits, each under a key of its own. Their value is that of the binary number, the first bit last.
own-keys : (d : Nat) → ID → Keys d
own-keys zero    i = tt
own-keys (suc d) i = i , own-keys d (false ∷ i)

binary : (d : Nat) → Bits d → Nat
binary zero    ρ       = 0
binary (suc d) (b , ρ) = digit b + twice (binary d ρ)
  where
  digit : Bool → Nat
  digit true  = 1
  digit false = 0
  -- A function, so that the compiled program takes its argument once
  twice : Nat → Nat
  twice n = n + n

wide : Nat → ID → Plan Nat
wide d i = block d (own-keys d i) [] (binary d)

-- One bit that has to differ from itself
no-answer : ID → Plan Nat
no-answer i = block 1 (i , tt) (var (inl tt) ≠ var (inl tt) ∷ []) λ _ → 9

-- 2^d blocks, and no answer in any of them
barren : Nat → ID → Plan Nat
barren zero    i = no-answer i
barren (suc d) i = split i (barren d (false ∷ i)) (barren d (true ∷ i))

-- One answer, and then nothing: the right side has to be gone through to know that.
lonely : Nat → Plan Nat
lonely d = split [] (always 7) (barren d (true ∷ []))

-- The answer comes last. With one unit of fuel all before it is cut, if d isn't zero.
answer-last : Nat → Plan Nat
answer-last d = split [] (full d (false ∷ [])) (always 7)
