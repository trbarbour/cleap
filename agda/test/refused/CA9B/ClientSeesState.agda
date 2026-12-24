{-# OPTIONS --safe --cubical-compatible #-}

-- A client is given the answer of a lookup, and can't take the state's length. A
-- client that counts an answer is accepted.
-- expect: UnequalTerms
-- because: (Maybe Nat) !=< (List
module CA9B.ClientSeesState where

open import Kics.Base
open import CA9B.Keys
open import CA9B.Clients
open import CA9B.Enumerations using (length)

counts : Client Key Nat Nat
counts = ask x λ { nothing → done 0 ; (just _) → done 1 }

measures : Client Key Nat Nat
measures = ask x λ s → done (length s)
