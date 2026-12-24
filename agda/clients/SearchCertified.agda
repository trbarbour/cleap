{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA8, a comparison: a client in the core's own mode that asks for the
-- certificate by its types, with no Cubical module and no erasure. The evidence is
-- an ordinary field, which nothing that runs looks at. The client's obligation is
-- that of SearchWithEvidence with the explicit listing in place of the transported.
module SearchCertified where

open import Kics.Base
open import Kics.Bag
open import Kics.Runtime using (Outcome; Exhausted; status; answers)
open import Meaning.Demand using (Val; _yields_)
open import Search.Certificate
open import Search.Positions using (Fin)
open import Search.Programs using (Query; type; tree; result)
open import Search.Sources using (source-of)
open import Search.UpTo using (certified)
open import Asking
open import Agda.Builtin.String using (String)

record Answer (q : Query) (fuel : Nat) : Set where
  constructor answer
  field
    outcome  : Outcome (Val (type q))
    evidence : Certificate {type q} (source-of q) (tree q) fuel outcome
    founded  : {v : Val (type q)} → v ∈ answers outcome → _yields_ {type q} (source-of q) v
    numbered : (x : Exhausted (status outcome)) (v : Val (type q)) (j : Fin (copies evidence v))
             → from (enumerateS evidence x v) (to (enumerateS evidence x v) j) ≡ j
open Answer public

ask : (q : Query) (fuel : Nat) → Answer q fuel
ask q fuel = answer (result q fuel) c (source c) λ x v → from-to (enumerateS c x v)
  where c = certified q fuel

program : String → String
program = answerWith λ q fuel → outcome (ask q fuel)
