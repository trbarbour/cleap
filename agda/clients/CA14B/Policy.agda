{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA14B, what a client writes and what it gets. A policy sees the answers that
-- are new, the phase, and data of its own. Neither type mentions a state of CA11F's
-- machine, so a policy is never given one.
module CA14B.Policy where

open import Kics.Base
open import Kics.Runtime
open import CA11F.Machine using (Phase)

-- A quota is positive because of its form: `more q` allows q + 1 transitions.
data Request : Set where
  stop : Request
  more : Nat → Request

record Policy (A P : Set) : Set where
  constructor policy
  field
    initial : P
    react   : P → List A → Phase → P × Request
open Policy public

data Ending : Set where
  stopped   : Ending              -- by the policy, with work still pending
  completed : Status → Ending     -- nothing is pending; the status is the search's

-- What a run returns: one chunk for each time that the policy was asked, the ending
-- and the policy's last data. The first chunk is there before the rest is worked out.
data Run (A P : Set) : Set where
  last : List A → Ending → P → Run A P
  _,,_ : List A → Run A P → Run A P
infixr 5 _,,_

module _ {A P : Set} where

  chunks : Run A P → List (List A)
  chunks (last vs _ _) = vs ∷ []
  chunks (vs ,, r)     = vs ∷ chunks r

  given : Run A P → List A
  given (last vs _ _) = vs
  given (vs ,, r)     = vs ++ given r

  ending : Run A P → Ending
  ending (last _ e _) = e
  ending (_ ,, r)     = ending r

  final : Run A P → P
  final (last _ _ p) = p
  final (_ ,, r)     = final r

  -- How often the policy asked for more.
  asked : Run A P → Nat
  asked (last _ _ _) = zero
  asked (_ ,, r)     = suc (asked r)
