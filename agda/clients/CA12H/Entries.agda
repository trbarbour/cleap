{-# OPTIONS --safe --cubical-compatible #-}

-- The handwritten expectations against the entries that the registry has. The macros
-- take a declaration's name to the source term and the program of its entry, after
-- the registry has been checked in its usual way; nobody names the generated terms
-- here. The comparisons are by `refl`, on whole terms and whole trees.
module CA12H.Entries where

open import Kics.Base
open import Kics.Runtime
open import Kics.Lift using (_>>=_; _>>_)
open import Kics.Examples
open import Link.Certify using (Registry; FunLink; fun-link; check)
open import Link.Statement using (entryOf)
open import Meaning.Answers using (results)
open import Agda.Builtin.Reflection using (Name; Term; TC; def; unify)
open import CA12H.Origins using (origins)
import CA12H.Expected as Hand

macro
  sourceOf programOf : Registry → Name → Term → TC ⊤
  sourceOf  R f hole = check R >> (entryOf f (Registry.functions R) >>= λ { (fun-link _ _ fᴱ _) → unify hole (def fᴱ []) })
  programOf R f hole = check R >> (entryOf f (Registry.functions R) >>= λ { (fun-link _ fᴸ _ _) → unify hole (def fᴸ []) })

------------------------------------------------------------------------
-- 1. The source terms, with every binder, every use and every call

shared-source : sourceOf links sharedCoin ≡ Hand.sharedCoin
shared-source = refl
fresh-source : sourceOf links freshCoins ≡ Hand.freshCoins
fresh-source = refl
equal-source : sourceOf links twoWayPair ≡ Hand.twoWayPair
equal-source = refl

------------------------------------------------------------------------
-- 2. The programs: which draw is read at each look, whatever it is called

shared-origins : origins (observeNat (programOf links sharedCoin [])) ≡ Hand.sharedCoin-origins
shared-origins = refl
fresh-origins : origins (observeNat (programOf links freshCoins [])) ≡ Hand.freshCoins-origins
fresh-origins = refl
equal-origins : origins (observePair (programOf links twoWayPair [])) ≡ Hand.twoWayPair-origins
equal-origins = refl

------------------------------------------------------------------------
-- 3. Answers written by hand, as a test of the handwritten terms themselves

_ : results Hand.sharedCoin ≡ 0 ∷ 2 ∷ []
_ = refl
_ : results Hand.freshCoins ≡ 0 ∷ 1 ∷ 1 ∷ 2 ∷ []
_ = refl
_ : results Hand.twoWayPair ≡ (0 , 0) ∷ (0 , 0) ∷ []
_ = refl
