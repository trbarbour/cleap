{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA24D, what a compiler may add. A tree can have branches that no source choice asks
-- for. Three kinds matter to a reader of paths.
--
--   a choice met again     `again` makes each choice twice. The program is still certified,
--                          for the same source, with the same evidence (`repeated`), and
--                          its paths are others (CA24D.Controls.other-paths). So paths of
--                          two compiled forms can't be compared, though their evidence can.
--   a choice of no use     with an answer on each side, for one derivation in the source.
--                          No such tree is certified (`apart-in-source`, `idle-choice`).
--   a side that was ruled out before. It has a path, and no evidence. A search never notes
--                          it, since what it notes is evidence (CA24D.Notes.evidence).
module CA24D.Compiled where

open import Kics.Base
open import Kics.Bag
open import Kics.Runtime
open import Link.States using (decided-here)
open import Meaning.Demand using (Ty; Exp; ∅; Val; _yields_; nat; zeroᵉ; Natᵖ; ⊥ᵖ; zeroᵖ; sucᵖ)
open import Search.Certificate using (Translation)
open import CA10J.Linked

private variable
  A : Set
  v : A

------------------------------------------------------------------------
-- Each choice is made twice

again : Tree A → Tree A
again (ret v)        = ret v
again (choice i l r) = choice i (choice i (again l) fail) (choice i fail (again r))
again fail           = fail

private
  followed : (d : Bool) (δ : Decisions) (i : ID) (l r : Tree A) → decided i δ ≡ just d → DerivationC (just d) δ i l r v ≅ Derivation δ (choice i l r) v
  followed {v = v} d δ i l r e = subst (λ m → DerivationC (just d) δ i l r v ≅ DerivationC m δ i l r v) (sym e) id≅

same-derivations : (δ : Decisions) (t : Tree A) → Derivation δ t v ≅ Derivation δ (again t) v
same-derivations δ (ret _)        = id≅
same-derivations δ fail           = id≅
same-derivations {v = v} δ (choice i l r) = by (decided i δ) refl
  where
  l′ = choice i (again l) fail
  r′ = choice i fail (again r)
  by : (d : Maybe Bool) → decided i δ ≡ d → DerivationC d δ i l r v ≅ DerivationC d δ i l′ r′ v
  by (just false) e = same-derivations δ l ∘≅ followed false δ i (again l) fail e
  by (just true)  e = same-derivations δ r ∘≅ followed true δ i fail (again r) e
  by nothing      e = (same-derivations _ l ∘≅ followed false _ i (again l) fail (decided-here i false δ))
                   ⊎≅ (same-derivations _ r ∘≅ followed true _ i fail (again r) (decided-here i true δ))

-- The same source program, compiled in another way.
repeated : Linked → Linked
repeated p = linked (ty p) (source p) (again (shape p)) (λ v → link p v ∘≅ same-derivations [] (shape p))

------------------------------------------------------------------------
-- A certified tree has no two derivations for one of the source

apart-in-source : {τ : Ty} {e : Exp ∅ τ} {t : Tree (Val τ)} (f : Translation {τ} e t) {v : Val τ} (d d′ : Derivation [] t v) → from (f v) d ≡ from (f v) d′ → d ≡ d′
apart-in-source f {v} d d′ e = trans (sym (to-from (f v) d)) (trans (cong (to (f v)) e) (to-from (f v) d′))

-- The source program is the number 0 and has no choice. The tree chooses between 0 and 0.
idle-choice : Translation {nat} zeroᵉ (choice [] (ret 0) (ret 0)) → ⊥
idle-choice f = sides (apart-in-source {nat} {zeroᵉ} {twice} f {0} left-one right-one (unique discrete (from (f 0) left-one) (from (f 0) right-one)))
  where
  twice : Tree Nat
  twice = choice [] (ret 0) (ret 0)
  left-one right-one : Derivation [] twice 0
  left-one  = inl refl
  right-one = inr refl
  sides : {X : Set} {x y : X} → _≡_ {A = X ⊎ X} (inl x) (inr y) → ⊥
  sides ()
  discrete : Discrete (⊤ × Natᵖ)
  discrete (tt , p) (tt , q) = also (same p q)
    where
    also : {p q : Natᵖ} → Dec (p ≡ q) → Dec (_≡_ {A = ⊤ × Natᵖ} (tt , p) (tt , q))
    also (yes e) = yes (cong (tt ,_) e)
    also (no n)  = no λ e → n (cong snd e)
    same : Discrete Natᵖ
    same ⊥ᵖ       ⊥ᵖ       = yes refl
    same zeroᵖ    zeroᵖ    = yes refl
    same (sucᵖ p) (sucᵖ q) = under (same p q)
      where
      under : Dec (p ≡ q) → Dec (sucᵖ p ≡ sucᵖ q)
      under (yes e) = yes (cong sucᵖ e)
      under (no n)  = no λ e → n (cong (λ { (sucᵖ p) → p ; p → p }) e)
    same ⊥ᵖ       zeroᵖ    = no λ ()
    same ⊥ᵖ       (sucᵖ _) = no λ ()
    same zeroᵖ    ⊥ᵖ       = no λ ()
    same zeroᵖ    (sucᵖ _) = no λ ()
    same (sucᵖ _) ⊥ᵖ       = no λ ()
    same (sucᵖ _) zeroᵖ    = no λ ()
