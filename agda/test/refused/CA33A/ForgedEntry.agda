{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA33A: a registry in which the entry of `joined` names the term of `heavy`, with two
-- units of connector. The macro computes the term again and doesn't believe the entry.
-- expect: GenericDocError
-- because: heavyᴱ is not what is generated for joined
module CA33A.ForgedEntry where

open import Kics.Base
open import Kics.Lift using (refuse-copies)
open import Link.Certify
open import CA12H.Entries using (sourceOf)
open import CA31A.Stock

accepted : sourceOf R-joined joined ≡ joinedᴱ
accepted = refl

forged : Registry
forged = registry (Registry.types R-fit) (fun-link (quote joined) (quote joinedᴸ) (quote heavyᴱ) refuse-copies ∷ Registry.functions R-fit)

refused : sourceOf forged joined ≡ heavyᴱ
refused = refl
