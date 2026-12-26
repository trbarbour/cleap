{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA21L: the results are CA19F's, and so the reference's. The list of keys is equal,
-- so no unknown has another number, and the evidence for what is skipped is the same.
module CA21L.Right where

open import Kics.Base
open import Kics.Bag using (trans; cong; subst; sym)
open import Kics.Runtime hiding (run)
open import Kics.Types using (Pairᴸ; observePair)
open import Link.Places using (Curried)
open import Link.Read using (Envᴸ)
open import Meaning.Demand using (Ctx; nat; _⊗_; Exp)
open import CA15E.Prune
open import CA18B.Hints using (size; key)
open import CA19F.Program using (Point; keys-of)
open import CA19F.Package
open import CA19F.Right
open import CA19G.Right using (tools-agree; asked-same)
open import CA21L.Distinct
open import CA21L.Use

module _ (k m : Nat) where

  same-quick : (r : Route) (T : Tree (Nat × Nat)) → quick-indexed k m r T ≡ quick k m r T
  same-quick (hints-for n P) T = cong (λ ks → quick-with k m ks n P) (same-keys P)
  same-quick plain           T = refl

  -- With any list of keys, and with or without the solver's index
  same-whole-with : (indexed : Bool) (ks : List ID) (n : Nat) (P : Point) → whole-with k m indexed ks n P ≡ finish (size ks) (key ks) k (report-with k m ks n P)
  same-whole-with indexed ks n P = asked-same (tools-agree (Point.numbers P) ks indexed false) (Point.sum P) n (Point.after P) k m

  same-whole : (r : Route) (T : Tree (Nat × Nat)) → whole-indexed k m r T ≡ whole k m r T
  same-whole (hints-for n P) T = trans (same-whole-with true (keys-indexed P) n P) (cong (λ ks → finish (size ks) (key ks) k (report-with k m ks n P)) (same-keys P))
  same-whole plain           T = refl

  module _ {Δ : Ctx} {e : Exp Δ (nat ⊗ nat)} {f : Supply → Curried Δ Pairᴸ} (o : Offer e f) (s : Supply) (γ : Envᴸ Δ) where

    private
      r = route o s γ
      T = tree o s γ

    answers-indexed : fst (ask-quick-indexed k m o s γ) ≡ answers (search m [] T)
    answers-indexed = trans (cong fst (same-quick r T)) (answers-right k m o s γ)

    told-same : snd (ask-quick-indexed k m o s γ) ≡ snd (ask-quick k m o s γ)
    told-same = cong snd (same-quick r T)

    told-indexed : Right (snd (ask-quick-indexed k m o s γ)) (search m [] T)
    told-indexed = subst (λ t → Right t (search m [] T)) (sym told-same) (told-right k m o s γ)

    outcome-indexed : ask-indexed k m o s γ ≡ search m [] T
    outcome-indexed = trans (same-whole r T) (outcome-right k m o s γ)
