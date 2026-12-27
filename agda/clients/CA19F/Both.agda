{-# OPTIONS --safe --cubical-compatible #-}

-- One user's program with its proof, on `Package` and on `Client`, side by side. It is
-- written once, over what a user can import: two functions and three theorems. If one of
-- them changes its type in either module, this file doesn't pass.
module CA19F.Both where

open import Kics.Base
open import Kics.Bag using (trans; sym; cong; subst)
open import Kics.Runtime hiding (run)
open import Kics.Types using (Pairᴸ)
open import Link.Places using (Curried)
open import Link.Read using (Envᴸ)
open import Meaning.Demand using (Ctx; ∅; _▸_; nat; _⊗_; Exp)
open import Search.Programs using (numᴸ)
open import CA15E.Prune using (Told; it-is; not-known)
open import CA19F.Package using (Offer; tree)
import CA19F.Package as Old
import CA19F.Right as Old-right
import CA19F.Client as New
import CA19F.ClientRight as New-right
open import CA19F.Queries using (wider-offer; area-offer)

Pairs : Set
Pairs = List (Nat × Nat)

record Interface : Set₁ where
  field
    ask-quick     : (k m : Nat) {Δ : Ctx} {e : Exp Δ (nat ⊗ nat)} {f : Supply → Curried Δ Pairᴸ} → Offer e f → Supply → Envᴸ Δ → Pairs × Told
    ask           : (k m : Nat) {Δ : Ctx} {e : Exp Δ (nat ⊗ nat)} {f : Supply → Curried Δ Pairᴸ} → Offer e f → Supply → Envᴸ Δ → Outcome (Nat × Nat)
    Right         : Told → Outcome (Nat × Nat) → Set
    a-status      : (w : Status) (o : Outcome (Nat × Nat)) → Right (it-is w) o → w ≡ status o
    answers-right : (k m : Nat) {Δ : Ctx} {e : Exp Δ (nat ⊗ nat)} {f : Supply → Curried Δ Pairᴸ} (o : Offer e f) (s : Supply) (γ : Envᴸ Δ)
                  → fst (ask-quick k m o s γ) ≡ answers (search m [] (tree o s γ))
    told-right    : (k m : Nat) {Δ : Ctx} {e : Exp Δ (nat ⊗ nat)} {f : Supply → Curried Δ Pairᴸ} (o : Offer e f) (s : Supply) (γ : Envᴸ Δ)
                  → Right (snd (ask-quick k m o s γ)) (search m [] (tree o s γ))
    outcome-right : (k m : Nat) {Δ : Ctx} {e : Exp Δ (nat ⊗ nat)} {f : Supply → Curried Δ Pairᴸ} (o : Offer e f) (s : Supply) (γ : Envᴸ Δ)
                  → ask k m o s γ ≡ search m [] (tree o s γ)

old : Interface
old = record { ask-quick = Old.ask-quick ; ask = Old.ask ; Right = Old-right.Right ; a-status = λ w o e → e
             ; answers-right = Old-right.answers-right ; told-right = Old-right.told-right ; outcome-right = Old-right.outcome-right }

new : Interface
new = record { ask-quick = New.ask-quick ; ask = New.ask ; Right = New-right.Right ; a-status = λ w o e → e
             ; answers-right = New-right.answers-right ; told-right = New-right.told-right ; outcome-right = New-right.outcome-right }

-- The user asks quickly, and settles only if the status isn't known.
module User (I : Interface) (k m : Nat) {Δ : Ctx} {e : Exp Δ (nat ⊗ nat)} {f : Supply → Curried Δ Pairᴸ} (o : Offer e f) (s : Supply) (γ : Envᴸ Δ) where
  open Interface I

  settle-if : Pairs → Told → Outcome (Nat × Nat)
  settle-if xs (it-is w) = outcome xs w
  settle-if xs not-known = ask k m o s γ

  whole-answer : Outcome (Nat × Nat)
  whole-answer = settle-if (fst (ask-quick k m o s γ)) (snd (ask-quick k m o s γ))

  private
    rebuilt : (r : Outcome (Nat × Nat)) (xs : Pairs) (w : Status) → xs ≡ answers r → w ≡ status r → outcome xs w ≡ r
    rebuilt (outcome _ _) _ _ refl refl = refl

    by : (t : Told) → Right t (search m [] (tree o s γ)) → settle-if (fst (ask-quick k m o s γ)) t ≡ search m [] (tree o s γ)
    by (it-is w) h = rebuilt (search m [] (tree o s γ)) _ w (answers-right k m o s γ) (a-status w _ h)
    by not-known h = outcome-right k m o s γ

  whole-right : whole-answer ≡ search m [] (tree o s γ)
  whole-right = by (snd (ask-quick k m o s γ)) (told-right k m o s γ)

module _ (k m : Nat) {Δ : Ctx} {e : Exp Δ (nat ⊗ nat)} {f : Supply → Curried Δ Pairᴸ} (o : Offer e f) (s : Supply) (γ : Envᴸ Δ) where

  -- The two results are the same, from the user's own theorem alone.
  same-for-user : User.whole-answer new k m o s γ ≡ User.whole-answer old k m o s γ
  same-for-user = trans (User.whole-right new k m o s γ) (sym (User.whole-right old k m o s γ))

-- Known at once, settled, and without a package. By hand, for both imports.
wide : (t u b c : Nat) → Envᴸ (∅ ▸ nat ▸ nat ▸ nat ▸ nat)
wide t u b c = (((tt , numᴸ t) , numᴸ u) , numᴸ b) , numᴸ c

each-import : {A : Set} → (Interface → A) → A × A
each-import g = g old , g new

known : each-import (λ I → Interface.ask-quick I 99 9 wider-offer [] (wide 4 3 4 2)) ≡ (((4 , 0) ∷ (2 , 1) ∷ (0 , 2) ∷ [] , it-is exhausted) , ((4 , 0) ∷ (2 , 1) ∷ (0 , 2) ∷ [] , it-is exhausted))
known = refl

unknown : each-import (λ I → snd (Interface.ask-quick I 99 6 wider-offer [] (wide 4 3 4 2))) ≡ (not-known , not-known)
unknown = refl

settled : each-import (λ I → User.whole-answer I 99 6 wider-offer [] (wide 4 3 4 2)) ≡ (outcome ((4 , 0) ∷ (2 , 1) ∷ (0 , 2) ∷ []) exhausted , outcome ((4 , 0) ∷ (2 , 1) ∷ (0 , 2) ∷ []) exhausted)
settled = refl

no-package : each-import (λ I → User.whole-answer I 99 5 area-offer [] (((tt , numᴸ 4) , numᴸ 2) , numᴸ 3)) ≡ (outcome ((2 , 2) ∷ []) exhausted , outcome ((2 , 2) ∷ []) exhausted)
no-package = refl
