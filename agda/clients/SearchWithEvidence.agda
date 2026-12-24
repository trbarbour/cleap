{-# OPTIONS --safe --erased-cubical --erasure --guardedness #-}

-- Step CA8, the client that asks for the evidence by its types. `Answer` can't be
-- made without it, and it takes both from one imported interface. The obligations
-- are the client's own; they are erased, and so is every use of univalence.
module SearchWithEvidence where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv using (equivFun)
open import Cubical.Data.Equality using (eqToPath)

import Kics.Bag as K
open import Kics.Base using (Nat; _∈_)
open import Kics.Runtime using (Outcome; Exhausted; status; answers)
open import Meaning.Demand using (Val; _yields_)
open import Search.Certificate using (Certificate; copies; enumerateS; source)
open import Search.Positions using (Fin)
open import Search.Programs using (Query; type; tree)
open import Search.Sources using (source-of)
open import Univalence.Enumeration using (transported)
open import Univalence.Searched
open import Asking
open import Agda.Builtin.String using (String)

record Answer (q : Query) (fuel : Nat) : Set where
  constructor answer
  field
    outcome     : Outcome (Val (type q))
    @0 evidence : Certificate {type q} (source-of q) (tree q) fuel outcome
    -- After any run, also one that was cut: no answer without a source derivation.
    @0 founded  : {v : Val (type q)} → v ∈ answers outcome → _yields_ {type q} (source-of q) v
    -- After an exhausted run: the explicit inverse finds the number of an entry of
    -- the transported listing again.
    @0 numbered : (x : Exhausted (status outcome)) (v : Val (type q)) (j : Fin (copies evidence v))
                → K.from (enumerateS evidence x v) (equivFun (transported evidence x v) j) ≡ j
open Answer public

ask : (q : Query) (fuel : Nat) → Answer q fuel
ask q fuel = answer (found r) (certificate r) (source (certificate r)) back
  where
  r : Searched q fuel
  r = run q fuel
  @0 back : (x : Exhausted (status (found r))) (v : Val (type q)) (j : Fin (copies (certificate r) v))
          → K.from (enumerateS (certificate r) x v) (equivFun (transported (certificate r) x v) j) ≡ j
  back x v j = cong (K.from (enumerateS (certificate r) x v)) (agrees r x v j) ∙ eqToPath (K.from-to (enumerateS (certificate r) x v) j)

program : String → String
program = answerWith λ q fuel → outcome (ask q fuel)
