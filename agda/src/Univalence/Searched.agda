{-# OPTIONS --safe --erased-cubical --erasure --guardedness #-}

-- Step CA8, the interface that carries both: the result of ONE search, which is
-- there at run time, and what is known about it, which isn't. The operation is
-- that of Search.Programs, with explicit code. Every use of univalence is erased.
module Univalence.Searched where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv using (equivFun)

import Kics.Bag as K
open import Kics.Base using (Nat)
open import Kics.Runtime using (Outcome; Exhausted; status)
open import Meaning.Demand using (Val)
open import Search.Certificate using (Certificate; copies; enumerateS)
open import Search.Positions using (Fin)
open import Search.Programs using (Query; type; tree; result)
open import Search.Sources using (source-of)
open import Search.UpTo using (certified)
open import Univalence.Enumeration using (transported; agreement)

record Searched (q : Query) (fuel : Nat) : Set where
  constructor searched
  field
    found          : Outcome (Val (type q))
    @0 certificate : Certificate {type q} (source-of q) (tree q) fuel found
    @0 agrees      : (x : Exhausted (status found)) (v : Val (type q)) (j : Fin (copies certificate v))
                   → equivFun (transported certificate x v) j ≡ K.to (enumerateS certificate x v) j
open Searched public

run : (q : Query) (fuel : Nat) → Searched q fuel
run q fuel = searched (result q fuel) (certified q fuel) (agreement (certified q fuel))
