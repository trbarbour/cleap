{-# OPTIONS --safe --cubical-compatible #-}

-- CA19F.Improved as a user meets it. The user's program and proof of CA19F.Both are used
-- again, so its types must stay those of CA19F.Client. All cases are written by hand.
module CA19F.ImprovedControls where

open import Kics.Base
open import Kics.Bag using (trans; sym)
open import Kics.Runtime using (Supply; outcome; exhausted; cut)
open import Kics.Types using (Pairᴸ)
open import Link.Places using (Curried)
open import Link.Read using (Envᴸ)
open import Meaning.Demand using (Ctx; ∅; _▸_; nat; _⊗_; Exp)
open import Search.Programs using (numᴸ)
open import CA15E.Prune using (Told; it-is; not-known)
open import CA19F.Both using (module User; Interface; Pairs; new; wide)
import CA19F.Improved as Improved
import CA19F.ImprovedRight as Improved-right
open import CA19F.Queries using (wider-offer; area-offer; bundle-offer)
open Improved using (Offer)

improved : Interface
improved = record { ask-quick = Improved.ask-quick ; ask = Improved.ask ; Right = Improved-right.Right ; a-status = λ w o e → e
                  ; answers-right = Improved-right.answers-right ; told-right = Improved-right.told-right ; outcome-right = Improved-right.outcome-right }

-- A user who changes the import gets the same result, whatever the offer is.
same-for-user : (k m : Nat) {Δ : Ctx} {e : Exp Δ (nat ⊗ nat)} {f : Supply → Curried Δ Pairᴸ} (o : Offer e f) (s : Supply) (γ : Envᴸ Δ)
              → User.whole-answer improved k m o s γ ≡ User.whole-answer new k m o s γ
same-for-user k m o s γ = trans (User.whole-right improved k m o s γ) (sym (User.whole-right new k m o s γ))

-- What the installed client replies, and what this one does
beside : {A : Set} → (Interface → A) → A × A
beside g = g new , g improved

three : (t b c : Nat) → Envᴸ (∅ ▸ nat ▸ nat ▸ nat)
three t b c = ((tt , numᴸ t) , numᴸ b) , numᴸ c

splits : Pairs
splits = (4 , 0) ∷ (2 , 1) ∷ (0 , 2) ∷ []

-- `y` is drawn up to a number that the sum doesn't read. The search ends with fuel 6.
gained : beside (λ I → Interface.ask-quick I 99 6 wider-offer [] (wide 4 3 4 2)) ≡ ((splits , not-known) , (splits , it-is exhausted))
gained = refl

-- With fuel 5 it doesn't end. Neither says so without settling.
cut-short : beside (λ I → Interface.ask-quick I 99 5 wider-offer [] (wide 4 2 4 2)) ≡ ((splits , not-known) , (splits , not-known))
cut-short = refl

settled : beside (λ I → Interface.ask I 99 5 wider-offer [] (wide 4 2 4 2)) ≡ (outcome splits cut , outcome splits cut)
settled = refl

-- Both know it, and without a package there is one ordinary search.
known : beside (λ I → Interface.ask-quick I 99 9 wider-offer [] (wide 4 3 4 2)) ≡ ((splits , it-is exhausted) , (splits , it-is exhausted))
known = refl

no-package : beside (λ I → Interface.ask-quick I 99 5 area-offer [] (three 4 2 3)) ≡ (((2 , 2) ∷ [] , it-is exhausted) , ((2 , 2) ∷ [] , it-is exhausted))
no-package = refl

-- It doesn't know every search that ends: one draw goes up to another one.
not-every : beside (λ I → snd (Interface.ask-quick I 99 3 bundle-offer [] (three 2 0 0))) ≡ (not-known , not-known)
not-every = refl
