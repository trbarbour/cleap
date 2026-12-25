{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA13F, for a copy with the fault `inlined` only: agda/ca13f/replay.sh puts it there. The
-- fault puts a bound variable in place of its reads and forgets that the variables behind it
-- move up. Neither of CA11H's queries binds a variable, so both are right on that copy. The
-- declaration `renamed` of CA13F.Binders isn't, in both translations alike.
module CA13F.Inlined where

open import Kics.Base
open import Kics.Source
open import Kics.Runtime using (Supply)
open import Kics.Examples
open import Link.Certify
open import CA11H.Workload using (coin-links; change; redrawn)
open import CA13F.Look
open import CA13F.Requests
import CA13F.Spec as Spec
import CA13F.Wrong as Wrong

_ : termFor coin-links change ≡ Spec.change
_ = refl
_ : termFor coin-links redrawn ≡ Spec.redrawn
_ = refl

renamed : Nat → Nat → Nat → Pair
renamed t b c = bind x ⇐ t inn (bind y ⇐ c inn pair y x)

unquoteDecl renamedᴸ renamedᴱ R-renamed = certify links (quote renamed) renamedᴸ renamedᴱ R-renamed

_ : termFor R-renamed renamed ≡ Wrong.moved
_ = refl
-- (b , b) where (c , t) is meant
_ : first-apart exactly (λ t b c n → (c , t) ∷ [] , true) (account (programFor R-renamed renamed)) 0 10
    ≡ just (ask 0 0 1 0 , ((1 , 0) ∷ [] , true) , ((0 , 0) ∷ [] , true))
_ = refl
