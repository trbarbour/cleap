{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA16E: the reference turns each handwritten term into the handwritten term for the
-- other order of the parameters. No generator is imported.
module CA16E.Agree where

open import Kics.Base
open import Meaning.Demand
open import Meaning.Answers using (⟦_⟧)
open import CA13F.Spec using (Three)
import CA13F.Spec as Spec
open import CA16E.Rename
open import CA16E.Interpret
open import CA16E.Expected

-- From t, b, c to c, t, b: the newest one, c, becomes the oldest.
private
  forth back : Ren Three Three
  forth = cases (λ {τ} _ → Var Three τ) (there (there here)) (cases (λ {τ} _ → Var Three τ) here (cases (λ {τ} _ → Var Three τ) (there here) λ ()))
  back  = cases (λ {τ} _ → Var Three τ) (there here) (cases (λ {τ} _ → Var Three τ) (there (there here)) (cases (λ {τ} _ → Var Three τ) here λ ()))

turn : Perm Three Three
turn = record
  { to = forth ; from = back
  ; from-to = cases (λ x → back (forth x) ≡ x) refl (cases (λ x → back (forth (there x)) ≡ there x) refl (cases (λ x → back (forth (there (there x))) ≡ there (there x)) refl λ ()))
  ; to-from = cases (λ x → forth (back x) ≡ x) refl (cases (λ x → forth (back (there x)) ≡ there x) refl (cases (λ x → forth (back (there (there x))) ≡ there (there x)) refl λ ())) }

turned : ∀ {τ} → Exp Three τ → Exp Three τ
turned = rename (to turn)

-- The rotation isn't its own inverse.
not-back : to turn (to turn {nat} here) ≡ here → ⊥
not-back ()

ignoring-turned : turned Spec.ignoring ≡ Turned.ignoring
ignoring-turned = refl
asking-turned : turned Spec.asking ≡ Turned.asking
asking-turned = refl
unread-turned : turned Spec.unread ≡ Turned.unread
unread-turned = refl
drawn-turned : turned Spec.drawn ≡ Turned.drawn
drawn-turned = refl
renamed-turned : turned Spec.renamed ≡ Turned.renamed
renamed-turned = refl
inside-turned : turned Spec.inside ≡ Turned.inside
inside-turned = refl
deep-turned : turned Straight.deep ≡ Turned.deep
deep-turned = refl
oneDraw-turned : turned Straight.oneDraw ≡ Turned.oneDraw
oneDraw-turned = refl
twoDraws-turned : turned Straight.twoDraws ≡ Turned.twoDraws
twoDraws-turned = refl
passed-turned : turned Straight.passed ≡ Turned.passed
passed-turned = refl

-- Their meanings, for all values t, b and c. The theorem gives it for any term; the
-- environment that it computes is the one with the values in the other order.
values-turned : (e : Exp Three (nat ⊗ nat)) (t b c : Natᵖ)
              → mapᴸ (moved (to turn)) (⟦ turned e ⟧ (((tt , c) , t) , b)) ≡ ⟦ e ⟧ (((tt , t) , b) , c)
values-turned e t b c = renamed (to turn) (perm-apart turn) e (((tt , c) , t) , b)
