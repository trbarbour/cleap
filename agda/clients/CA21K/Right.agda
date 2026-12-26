{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA21K: nothing changes but the work. On each route the result is CA19F's, by
-- computation. So for every offer the answers and what is told of the status are the same,
-- and CA19F's theorems hold for them.
module CA21K.Right where

open import Kics.Base
open import Kics.Bag using (trans; cong; subst; sym)
open import Kics.Runtime hiding (run)
open import Kics.Types using (Pairᴸ)
open import Link.Places using (Curried)
open import Link.Read using (Envᴸ)
open import Meaning.Demand using (Ctx; nat; _⊗_; Exp)
open import CA15E.Prune
open import CA19F.Package
open import CA19F.Right
open import CA21K.Once

module _ (k m : Nat) where

  same-quick : (r : Route) (T : Tree (Nat × Nat)) → quick-once k m r T ≡ quick k m r T
  same-quick (hints-for n P) T = refl
  same-quick plain           T = refl

  module _ {Δ : Ctx} {e : Exp Δ (nat ⊗ nat)} {f : Supply → Curried Δ Pairᴸ} (o : Offer e f) (s : Supply) (γ : Envᴸ Δ) where

    -- Both parts at once, for every offer
    same-ask : ask-once k m o s γ ≡ ask-quick k m o s γ
    same-ask = same-quick (route o s γ) (tree o s γ)

    same-told : snd (ask-once k m o s γ) ≡ snd (ask-quick k m o s γ)
    same-told = cong snd same-ask

    answers-once : fst (ask-once k m o s γ) ≡ answers (search m [] (tree o s γ))
    answers-once = trans (cong fst same-ask) (answers-right k m o s γ)

    told-once : Right (snd (ask-once k m o s γ)) (search m [] (tree o s γ))
    told-once = subst (λ t → Right t (search m [] (tree o s γ))) (sym same-told) (told-right k m o s γ)
