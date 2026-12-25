{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA13D, the compiled comparison as a function from requests to lines. It is executable
-- support. It imports the proofs about the interval and none about a generated program. A request is `<what> <worth less 2> <t> <b> <c> <fuel>`:
--
--   i   the span `first last count`, or `none`, and the operations it took
--   a   what the span says that a search returns: status and pairs
--   m   what the two draws of CA13D.Draws return, by looking
--   g   what the generated `change` of CA11H returns (only for a worth less 2 of 0)
module CA13D.Program where

open import Kics.Base
open import Kics.Runtime hiding (sound)
open import Meaning.Demand using (nat; _⊗_)
open import Asking using (number; last; showOutcome; _&_)
open import CA11H.Workload using (tied; result)
open import CA13D.Draws using (request)
open import CA13D.Threshold using (Span; none; span)
open import CA13D.General using (answer)
open import CA13D.Cost using (Ticked; ticks; affordableᵗ)
open import Agda.Builtin.Char using (Char)
open import Agda.Builtin.String using (String; primStringToList; primShowNat)

showSpan : Span → String
showSpan none           = "none"
showSpan (span a l n) = primShowNat a & " " & primShowNat l & " " & primShowNat n

refused : String
refused = "not a request\n"

perform : Char → (p t b c fuel : Nat) → String
perform 'i' p t b c fuel = let r = affordableᵗ p t b c fuel in showSpan (Ticked.result r) & " in " & primShowNat (ticks r) & "\n"
perform 'a' p t b c fuel = showOutcome (nat ⊗ nat) (answer p t b c fuel)
perform 'm' p t b c fuel = showOutcome (nat ⊗ nat) (request (suc p) t b c fuel)
perform 'g' zero t b c fuel = showOutcome (nat ⊗ nat) (result tied t b c fuel)
perform _   _ _ _ _ _ = refused

numbers : Nat → List Char → Maybe (List Nat)
numbers zero       cs = nothing
numbers (suc zero) cs with last cs
... | just n  = just (n ∷ [])
... | nothing = nothing
numbers (suc k) cs with number cs
... | just (n , ' ' ∷ ds) with numbers k ds
...   | just ns = just (n ∷ ns)
...   | nothing = nothing
numbers (suc k) cs | _ = nothing

line : List Char → String
line (w ∷ ' ' ∷ cs) with numbers 5 cs
... | just (p ∷ t ∷ b ∷ c ∷ fuel ∷ []) = perform w p t b c fuel
... | _ = refused
line _ = refused

program : String → String
program input = primStringToList input into []
  where
  -- One line at a time; the line so far is kept backwards.
  _into_ : List Char → List Char → String
  turned : List Char → List Char → List Char
  turned []       ds = ds
  turned (c ∷ cs) ds = turned cs (c ∷ ds)
  []          into [] = ""
  []          into ds = line (turned ds [])
  ('\n' ∷ cs) into ds = line (turned ds []) & (cs into [])
  (c ∷ cs)    into ds = cs into (c ∷ ds)
