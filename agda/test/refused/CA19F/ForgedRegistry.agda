{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA19F: the producer takes the names of a draw's two functions from a registry. In a
-- forged one, `upTo` has the lifted program of `never`. The producer believes it, and the
-- tree equation refuses what it makes.
-- expect: UnequalTerms
-- because: draw upToᴱ neverᴸ
module CA19F.ForgedRegistry where

open import Kics.Base
open import Kics.Lift using (refuse-copies)
open import Kics.Examples using (upTo; upToᴱ; upToᴸ)
open import Link.Certify hiding (index; bound)
open import CA11H.Workload using (change; changeᴱ; changeᴸ)
open import CA19F.HandOver
open import CA19F.Queries using (neverᴸ)
open import Agda.Builtin.Reflection using (Name)

with-upTo : Name → Registry
with-upTo f = registry [] (fun-link (quote change) (quote changeᴸ) (quote changeᴱ) refuse-copies ∷ fun-link (quote upTo) f (quote upToᴱ) refuse-copies ∷ [])

unquoteDecl accepted = hand-over (with-upTo (quote upToᴸ)) (quote change) accepted
unquoteDecl wrong = hand-over (with-upTo (quote neverᴸ)) (quote change) wrong
