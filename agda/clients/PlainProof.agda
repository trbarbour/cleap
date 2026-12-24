{-# OPTIONS --safe --cubical --guardedness #-}

-- The separate proof module: full Cubical proofs about the very function that the
-- plain client runs. Nothing that runs can import it.
module PlainProof where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Univalence using (ua)
open import Agda.Builtin.List

open import Interface.Choice
open import Univalence.Bridge using (asEquiv)
open import Univalence.Choice using (forward)
open import Reading
open import Plain

transported : (ss : List Side) → transport (λ i → List (ua (asEquiv straight) i)) ss ≡ convertAll by-straight ss
transported []       = refl
transported (s ∷ ss) = cong₂ _∷_ (forward straight s) (transported ss)

-- The whole program reduces on a closed input, also in this mode.
reduces : program "sLR" ≡ " c0:left c1:right\n"
reduces = refl
