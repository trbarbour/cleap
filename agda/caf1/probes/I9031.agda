{-# OPTIONS --safe --cubical #-}
-- Agda issue 9031: with that small copy of Set, a tree that is its own branch, and so an element of the empty type.
module I9031 where

open import Prelude
open import GlueSmall using (U)
open import Agda.Builtin.Cubical.Glue using (prim^glue; prim^unglue; _≃_)
import Agda.Builtin.Equality as E

code : Set → U
code A = prim^glue {φ = i0} {e = isOneEmpty {A = λ _ → Empty ≃ Set}} (isOneEmpty {A = λ _ → Empty}) A

El : U → Set
El = prim^unglue {φ = i0} {T = λ _ → Empty} {e = isOneEmpty {A = λ _ → Empty ≃ Set}}

-- The copy loses nothing: this is by computation.
decodes : (A : Set) → El (code A) E.≡ A
decodes A = E.refl

data Tree : Set where
  sup : (a : U) → (El a → Tree) → Tree

Branch : Tree → Set
Branch (sup a _) = El a

at : (t : Tree) → Branch t → Tree
at (sup _ f) = f

-- By induction on the tree, no tree is its own branch.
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
