{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA13F, for a copy with the fault `bounds-exchanged` only: agda/ca13f/replay.sh puts it there. It is accepted
-- if BOTH translations of CA11H's queries hold the same mistake and the registry's own check
-- passes: the terms are the handwritten wrong ones, and the programs first differ from the
-- arithmetic where CA13F.Mistaken says.
module CA13F.BoundsExchanged where

open import Kics.Base
open import CA11H.Workload using (coin-links; change; redrawn)
open import CA13F.Look
open import CA13F.Reference using (change-seen; redrawn-seen)
open import CA13F.Requests
import CA13F.Wrong as Wrong

_ : termFor coin-links change ≡ Wrong.bounds-exchanged
_ = refl
_ : termFor coin-links redrawn ≡ Wrong.redrawn-bounds-exchanged
_ = refl

_ : first-apart exactly change-seen (account (programFor coin-links change)) 0 10 ≡ just (ask 1 0 1 1 , ([] , true) , ((1 , 0) ∷ [] , true))
_ = refl
_ : first-apart exactly redrawn-seen (account (programFor coin-links redrawn)) 0 10 ≡ just (ask 0 0 1 1 , ((0 , 0) ∷ [] , true) , ((1 , 0) ∷ (0 , 0) ∷ [] , true))
_ = refl
