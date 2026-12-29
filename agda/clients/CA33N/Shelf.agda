{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA33N, a private copy of the part of CA32N's shelf that compares labels. Only the fuel is
-- compared in another way. All that doesn't look at a label is CA32N's own, and so are the
-- types: labels, summaries, shelves, calls and replies.
module CA33N.Shelf where

open import Kics.Base
open import Kics.Bag using (Dec ; yes ; no ; Discrete ; cong)
open import Kics.Runtime
open import CA23R.Serve using (Going)
open import CA31N.Shelf using (same-decisions)
import CA32N.Shelf as Before
open Before using (Limits)
open import CA33N.Equal using (same-number)

module Shelves {L B : Set} (same? : Discrete L) (tree-of : L → Tree B) where
  open Before.Shelves same? tree-of using (Label ; label ; Found ; Shelf ; kept ; promised)

  -- The name goes first, as before.
  same-label : Discrete Label
  same-label (label l n δ) (label l′ n′ δ′) with same? l l′ | same-number n n′ | same-decisions δ δ′
  ... | yes refl | yes refl | yes refl = yes refl
  ... | no f     | _        | _        = no λ e → f (cong Label.name e)
  ... | yes _    | no f     | _        = no λ e → f (cong Label.fuel e)
  ... | yes _    | yes _    | no f     = no λ e → f (cong Label.made e)

  take-out : (x : Label) → Shelf → Maybe (Found x) × Shelf
  this-one : {x y : Label} → Dec (y ≡ x) → Found y → Shelf → Maybe (Found x) × Shelf
  this-promise : {x y : Label} → Dec (y ≡ x) → Nat → Shelf → Maybe (Found x) × Shelf
  take-out x []                 = nothing , []
  take-out x (kept y f ∷ S)     = this-one (same-label y x) f S
  take-out x (promised y w ∷ S) = this-promise (same-label y x) w S
  this-one         (yes refl) f S = just f , S
  this-one {x} {y} (no _)     f S = shareᴸ (take-out x S) λ r → fst r , kept y f ∷ snd r
  this-promise         (yes _) w S = nothing , S
  this-promise {x} {y} (no _)  w S = shareᴸ (take-out x S) λ r → fst r , promised y w ∷ snd r

module Calls {L A B C : Set} (same? : Discrete L) (tree-of : L → Tree B) (go : Going A B C) (m : Limits) where
  open Shelves same? tree-of
  open Before.Calls {A = A} same? tree-of go m using (Shelf ; settle ; Call ; Step ; a-call ; settling ; Reply ; served)

  one-call : Call → Shelf → Reply × Shelf
  one-call c S = served c (take-out (Call.about c) S) S

  one-step : Step → Shelf → (Reply ⊎ Nat) × Shelf
  one-step (a-call c) S = shareᴸ (one-call c S) λ r → inl (fst r) , snd r
  one-step settling   S = shareᴸ (settle S) λ r → inr (snd r) , fst r

  session : List Step → Shelf → List ((Reply ⊎ Nat) × Shelf)
  session []       S = []
  session (p ∷ ps) S = shareᴸ (one-step p S) λ r → r ∷ session ps (snd r)
