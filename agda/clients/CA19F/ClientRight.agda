{-# OPTIONS --safe --cubical-compatible #-}

-- The theorems of CA19F.Right, with the same names and types, for CA19F.Client.
module CA19F.ClientRight where

open import Kics.Base
open import Kics.Bag using (trans; cong)
open import Kics.Runtime hiding (run)
open import Kics.Types using (Pairᴸ)
open import Link.Places using (Curried)
open import Link.Read using (Envᴸ)
open import Meaning.Demand using (Ctx; nat; _⊗_; Exp)
open import CA19F.Client
import CA19F.Package as Package
open import CA19F.Right public using (Right)
import CA19F.Right as F
import CA24P.Package as Copied
import CA24P.Right as Copy

module _ (k m : Nat) {Δ : Ctx} {e : Exp Δ (nat ⊗ nat)} {f : Supply → Curried Δ Pairᴸ} (o : Offer e f) (s : Supply) (γ : Envᴸ Δ) where

  -- Nothing changes for a user.
  same-quick : ask-quick k m o s γ ≡ Package.ask-quick k m o s γ
  same-quick = Copy.ask-quick-same k m o s γ

  same-outcome : ask k m o s γ ≡ Package.ask k m o s γ
  same-outcome = Copy.ask-same k m o s γ

  answers-right : fst (ask-quick k m o s γ) ≡ answers (search m [] (tree o s γ))
  answers-right = trans (cong fst same-quick) (F.answers-right k m o s γ)

  told-right : Right (snd (ask-quick k m o s γ)) (search m [] (tree o s γ))
  told-right = Copy.told-right k m o s γ Copied.same-keys

  outcome-right : ask k m o s γ ≡ search m [] (tree o s γ)
  outcome-right = Copy.ask-right k m o s γ Copied.same-keys
