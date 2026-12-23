{-# OPTIONS --safe --cubical-compatible #-}

-- The host checks termination of what is generated.
-- refused: TerminationIssue
module NotTerminating where

open import Kics.Base
open import Kics.Source
open import Kics.Lift
open import Kics.Examples

open import Agda.Builtin.Reflection
open import Kics.Runtime using (Supply)

unquoteDecl loop =
  declareDef (vArg loop) (arrows (def (quote Nat) [] ∷ []) (def (quote Nat) [])) >>
  defineFun loop (clause (("n" , vArg (def (quote Nat) [])) ∷ []) (vArg (var 0) ∷ []) (def loop (vArg (var 0 []) ∷ [])) ∷ [])
