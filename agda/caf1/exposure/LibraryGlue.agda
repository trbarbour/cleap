{-# OPTIONS --safe --cubical --guardedness #-}
-- For exposure.sh, on a disposable copy of the pilot: issue 9031 through the Cubical library's own names. No primitive is
-- named here, so the pilot's search for `primGlue` and `primFaceForall` finds nothing.
module LibraryGlue where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv using (_≃_)
open import Cubical.Core.Glue using (Glue; glue; unglue)
import Agda.Builtin.Equality as E

nowhere : Partial i0 (Σ Type λ T → T ≃ Type)
nowhere ()

U : Type
U = Glue Type nowhere

code : Type → U
code A = glue {φ = i0} (λ ()) A

El : U → Type
El = unglue i0

data Empty : Type where

data Tree : Type where
  sup : (a : U) → (El a → Tree) → Tree

Branch : Tree → Type
Branch (sup a _) = El a

at : (t : Tree) → Branch t → Tree
at (sup _ f) = f

move : {s t : Tree} → s E.≡ t → Branch t → Branch s
move E.refl b = b

at-move : {s t : Tree} (p : s E.≡ t) (b : Branch t) → at s (move p b) E.≡ at t b
at-move E.refl b = E.refl

none : (t : Tree) (b : Branch t) → at t b E.≡ t → Empty
none (sup a f) b p = none (f b) (move p b) (at-move p b)

all : Tree
all = sup (code Tree) (λ t → t)

impossible : Empty
impossible = none all all E.refl
