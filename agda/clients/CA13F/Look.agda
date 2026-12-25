{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA13F: how the comparisons get at what they compare. `definitionOf` gives a
-- declaration's clauses as the host elaborated them, before any reader of this study sees
-- them. `termFor` and `programFor` give what a registry has for a declaration, found by the
-- declaration's name, after the registry's own check.
module CA13F.Look where

open import Kics.Base
open import Kics.Lift using (_>>=_; _>>_)
open import Link.Certify
open import Link.Statement using (entryOf)
open import Agda.Builtin.Reflection using (Name; Term; TC; def; unify; getDefinition; quoteTC)

macro
  definitionOf : Name → Term → TC ⊤
  definitionOf f hole = getDefinition f >>= λ d → quoteTC d >>= unify hole

  termFor programFor : Registry → Name → Term → TC ⊤
  termFor R f hole    = check R >> (entryOf f (Registry.functions R) >>= λ l → unify hole (def (FunLink.meaning l) []))
  programFor R f hole = check R >> (entryOf f (Registry.functions R) >>= λ l → unify hole (def (FunLink.target l) []))
