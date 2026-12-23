{-# OPTIONS --safe --cubical-compatible #-}

-- The source vocabulary. These are ordinary total definitions, so that source
-- programs type-check in the host. The transformation recognises their names and
-- never reads their bodies. `opaque` stops the host from using, for example,
-- `(a ⁇ b) ≡ a`, which is false of the programs they stand for (L11).
module Kics.Source where

open import Kics.Base

infixr 1 _⁇_
opaque
  _⁇_ : {A : Set} → A → A → A
  a ⁇ b = a

  failure : Nat
  failure = zero

-- A binding whose uses share one evaluation. Agda's own `let` is substituted
-- away before reflection sees it (Kics.Sharing), so sharing needs a constant.
share : {A B : Set} → A → (A → B) → B
share e body = body e

infix 0 share
syntax share e (λ x → b) = bind x ⇐ e inn b

-- Says that this occurrence of a call is an evaluation of its own. A call that
-- can choose and occurs twice is refused without it, since such a pair may also
-- come from a `let`.
fresh : {A : Set} → A → A
fresh e = e
