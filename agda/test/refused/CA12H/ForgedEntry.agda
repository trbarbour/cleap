{-# OPTIONS --safe --cubical-compatible #-}

-- The macros don't take a registry at its word: an entry that names another
-- declaration's term is refused before anything is compared.
-- expect: GenericDocError
-- because: freshCoinsᴱ is not what is generated for sharedCoin
module CA12H.ForgedEntry where

open import Kics.Base
open import Kics.Lift using (refuse-copies)
open import Kics.Examples
open import Link.Certify
open import CA12H.Entries using (sourceOf)
import CA12H.Expected as Hand

control : sourceOf R-sharedCoin sharedCoin ≡ Hand.sharedCoin
control = refl

forged : Registry
forged = registry (Registry.types R-double) (fun-link (quote sharedCoin) (quote sharedCoinᴸ) (quote freshCoinsᴱ) refuse-copies ∷ Registry.functions R-double)

wrong : sourceOf forged sharedCoin ≡ Hand.freshCoins
wrong = refl
