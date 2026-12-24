{-# OPTIONS --safe --cubical-compatible #-}

-- Trees in which each left branch ends and each right branch goes on. The query
-- `upTo n` has such a tree (CA10C.Query). The other families differ from it in
-- their identifiers alone: those at one depth have one length in all families.
module CA10C.Chains where

open import Kics.Base
open import Kics.Runtime
open import Kics.Lift using (length)

-- The answers are those of `upTo`: the number of choices still to come.
chain : List ID → Tree Nat
chain []       = ret zero
chain (i ∷ is) = choice i (ret (suc (length is))) (chain is)

-- `n` choices, the first one at depth `d`.
along : (Nat → ID) → Nat → Nat → List ID
along w d zero    = []
along w d (suc n) = w d ∷ along w (suc d) n

odd : Nat → Nat
odd zero    = 1
odd (suc d) = suc (suc (odd d))

-- The words of `upTo`: `01` repeated `d` times, then `0`. All bits of an earlier word
-- agree with a later one.
prefix : Nat → ID
prefix zero    = false ∷ []
prefix (suc d) = false ∷ true ∷ prefix d

-- Half of them: `0` repeated `d` times, `1`, and `0` again `d` times.
zeros : Nat → ID
zeros zero    = []
zeros (suc d) = false ∷ zeros d

before : Nat → ID → ID
before zero    i = i
before (suc d) i = false ∷ before d i

half : Nat → ID
half d = before d (true ∷ zeros d)

-- Few of them: the binary digits of the depth, the last one first, filled up with
-- `0` or cut off at the length wanted.
halve : Nat → Nat × Bool
halve zero          = zero , false
halve (suc zero)    = zero , true
halve (suc (suc n)) = suc (fst (halve n)) , snd (halve n)

digits : Nat → Nat → ID
digits zero    n = []
digits (suc l) n = snd (halve n) ∷ digits l (fst (halve n))

scattered : Nat → ID
scattered d = digits (odd d) d

-- What a chain gives if none of its identifiers is met twice: they don't matter then
-- (CA10C.Fresh). This is also the direct enumeration that serves as a control.
countdown : Nat → Nat → Outcome Nat
countdown f       zero    = outcome (zero ∷ []) exhausted
countdown zero    (suc n) = outcome [] cut
countdown (suc f) (suc n) = join (outcome (suc n ∷ []) exhausted) (countdown f n)

-- The search without its lookup, which takes every choice for an open one. A control
-- for the measurements and no replacement: with a repeated identifier it is wrong.
unlooked : {A : Set} → Nat → Tree A → Outcome A
unlooked n       (ret v)        = outcome (v ∷ []) exhausted
unlooked zero    (choice i l r) = outcome [] cut
unlooked (suc n) (choice i l r) = join (unlooked n l) (unlooked n r)
unlooked n       fail           = outcome [] exhausted
