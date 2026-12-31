{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA37P, the laws of the private route, for every offer, supply, environment and all decisions.
--
-- * If the amount is the number n after the decisions, the tree after them is the guard for n, with the draws after them (`settled-guard`).
--   The amount may have choices anywhere, also under a successor.
-- * The keys that the solver gets are those of all draws after the decisions (CA36P's `list-if`).
-- * So `ask-settled` gives the outcome of the ordinary search with these decisions (`settled-right`): rows, order, repetitions and status.
-- * A number from before is one from after (`from-before`), and then the reply is CA36P's (`as-before`).
module CA37P.Right where

open import Kics.Base
open import Kics.Bag using (sym ; trans ; cong ; subst)
open import Kics.Runtime hiding (run ; both)
open import Kics.Types
open import Link.Places using (Curried ; apply)
open import Link.Read using (Envᴸ ; valueᴸ)
open import Meaning.Demand using (Ctx ; _▸_ ; Var ; there ; nat ; _⊗_ ; Exp)
open import Search.Programs using (numᴸ)
open import CA11H.Workload using (lessᴸ ; minusᴸ ; settledᴸ)
import CA19F.Client as Installed
open import CA19F.Package using (Offer ; checked ; ordinary ; Package ; package ; hints-for ; route ; tree)
open import CA19F.Program using (Program ; draw ; test ; run ; at-test ; Point)
open import CA19F.Right using (at-the-test)
open import CA27B.Right using (guard-at)
open import CA28O.Preset
open import CA28O.PresetRight using (same-search ; after-guard)
open import CA28O.Right using (fits-after)
open import CA18B.Syntax using () renaming (run to run-sum)
import CA35P.Skip as Given
open import CA36P.Caller using (ask-after ; number)
open import CA36P.Right using (list-if ; numeral-stays ; installed-right ; after-right)
open import CA37P.Route

private variable
  Γ : Ctx

------------------------------------------------------------------------
-- 1. What the test makes of an amount depends only on the amount after the decisions.

module _ (δ : Decisions) where
  private
    three : {A : Set} {l l′ r r′ x x′ : A} (c : Maybe Bool) → l ≡ l′ → r ≡ r′ → x ≡ x′ → pick c l r x ≡ pick c l′ r′ x′
    three c refl refl refl = refl

    choices : {i : ID} {l l′ r r′ : Natᴸ} → l ≡ l′ → r ≡ r′ → choiceᴺ i l r ≡ choiceᴺ i l′ r′
    choices refl refl = refl

    choice-pairs : {i : ID} {l l′ r r′ : Pairᴸ} → l ≡ l′ → r ≡ r′ → choiceᴾ i l r ≡ choiceᴾ i l′ r′
    choice-pairs refl refl = refl

    -- A function that goes into a choice, on what is left of it
    left-over : {B : Set} (f : Natᴸ → B) (join : ID → B → B → B) → ((i : ID) (l r : Natᴸ) → f (choiceᴺ i l r) ≡ pick (decided i δ) (f l) (f r) (join i (f l) (f r)))
              → (i : ID) (l r : Natᴸ) → f (pick (decided i δ) l r (choiceᴺ i l r)) ≡ pick (decided i δ) (f l) (f r) (join i (f l) (f r))
    left-over f join h i l r = by (decided i δ) refl
      where
      by : (c : Maybe Bool) → decided i δ ≡ c → f (pick c l r (choiceᴺ i l r)) ≡ pick c (f l) (f r) (join i (f l) (f r))
      by (just false) _ = refl
      by (just true)  _ = refl
      by nothing      e = trans (h i l r) (cong (λ c → pick c (f l) (f r) (join i (f l) (f r))) e)

    -- One less, and the test, look at the amount's outside only.
    less-after : (s : Supply) (a : Natᴸ) → resolve δ (lessᴸ s a) ≡ resolve δ (lessᴸ s (resolve δ a))
    less-after s zeroᴸ           = refl
    less-after s (sucᴸ a)        = sym (twice a)
      where
      twice : (a : Natᴸ) → resolve δ (resolve δ a) ≡ resolve δ a
      twice zeroᴸ           = refl
      twice (sucᴸ a)        = cong sucᴸ (twice a)
      twice failᴺ           = refl
      twice (choiceᴺ i l r) = trans (left-over (resolve δ) choiceᴺ (λ _ _ _ → refl) i (resolve δ l) (resolve δ r)) (three (decided i δ) (twice l) (twice r) (choices (twice l) (twice r)))
    less-after s failᴺ           = refl
    less-after s (choiceᴺ i l r) = trans (three (decided i δ) (less-after s l) (less-after s r) (choices (less-after s l) (less-after s r)))
      (sym (left-over (λ a → resolve δ (lessᴸ s a)) choiceᴺ (λ _ _ _ → refl) i (resolve δ l) (resolve δ r)))

    test-after : (s : Supply) (p : Pairᴸ) (a : Natᴸ) → resolve-pair δ (settledᴸ s a p) ≡ resolve-pair δ (settledᴸ s (resolve δ a) p)
    test-after s p zeroᴸ           = refl
    test-after s p (sucᴸ a)        = refl
    test-after s p failᴺ           = refl
    test-after s p (choiceᴺ i l r) = trans (three (decided i δ) (test-after s p l) (test-after s p r) (choice-pairs (test-after s p l) (test-after s p r)))
      (sym (left-over (λ a → resolve-pair δ (settledᴸ s a p)) choiceᴾ (λ _ _ _ → refl) i (resolve δ l) (resolve δ r)))

    -- `minus` goes along what is taken off.
    minus-same : (s : Supply) (a b : Natᴸ) → resolve δ a ≡ resolve δ b → (g : Natᴸ) → resolve δ (minusᴸ s a g) ≡ resolve δ (minusᴸ s b g)
    minus-same s a b h zeroᴸ           = h
    minus-same s a b h (sucᴸ g)        = trans (less-after (left s) (minusᴸ s′ a g)) (trans (cong (λ x → resolve δ (lessᴸ (left s) x)) (minus-same s′ a b h g)) (sym (less-after (left s) (minusᴸ s′ b g))))
      where s′ = left (left (right s))
    minus-same s a b h failᴺ           = refl
    minus-same s a b h (choiceᴺ i l r) = three (decided i δ) (minus-same s a b h l) (minus-same s a b h r) (choices (minus-same s a b h l) (minus-same s a b h r))

    -- The tree after the decisions is that of the pair after them. CA28O.PresetRight has this too, but keeps it to itself.
    choice-trees : {A : Set} {i : ID} {l l′ r r′ : Tree A} → l ≡ l′ → r ≡ r′ → choice i l r ≡ choice i l′ r′
    choice-trees refl refl = refl

    out-of-pick : {A B : Set} (f : A → B) (c : Maybe Bool) (l r x : A) → pick c (f l) (f r) (f x) ≡ f (pick c l r x)
    out-of-pick f (just false) l r x = refl
    out-of-pick f (just true)  l r x = refl
    out-of-pick f nothing      l r x = refl

    after-bind : {A B : Set} (T : Tree A) (f g : A → Tree B) → ((x : A) → tree-after δ (f x) ≡ g x) → tree-after δ (T >>=ᵀ f) ≡ (tree-after δ T >>=ᵀ g)
    after-bind (ret v)        f g h = h v
    after-bind fail           f g h = refl
    after-bind (choice i l r) f g h = trans (three (decided i δ) (after-bind l f g h) (after-bind r f g h) (choice-trees (after-bind l f g h) (after-bind r f g h)))
      (out-of-pick (_>>=ᵀ g) (decided i δ) (tree-after δ l) (tree-after δ r) (choice i (tree-after δ l) (tree-after δ r)))

    after-nat : (a : Natᴸ) → observeNat (resolve δ a) ≡ tree-after δ (observeNat a)
    after-nat zeroᴸ           = refl
    after-nat failᴺ           = refl
    after-nat (sucᴸ a)        = trans (cong (_>>=ᵀ _) (after-nat a)) (sym (after-bind (observeNat a) _ _ λ _ → refl))
    after-nat (choiceᴺ i l r) = trans (sym (out-of-pick observeNat (decided i δ) (resolve δ l) (resolve δ r) (choiceᴺ i (resolve δ l) (resolve δ r))))
      (three (decided i δ) (after-nat l) (after-nat r) (choice-trees (after-nat l) (after-nat r)))

    after-pair : (p : Pairᴸ) → observePair (resolve-pair δ p) ≡ tree-after δ (observePair p)
    after-pair (pairᴸ a b)     = trans (cong (_>>=ᵀ _) (after-nat a)) (sym (after-bind (observeNat a) _ _ λ x →
      trans (after-bind (observeNat b) _ _ λ _ → refl) (cong (_>>=ᵀ _) (sym (after-nat b)))))
    after-pair failᴾ           = refl
    after-pair (choiceᴾ i l r) = trans (sym (out-of-pick observePair (decided i δ) (resolve-pair δ l) (resolve-pair δ r) (choiceᴾ i (resolve-pair δ l) (resolve-pair δ r))))
      (three (decided i δ) (after-pair l) (after-pair r) (choice-trees (after-pair l) (after-pair r)))

  -- The tree at the test, for any amount
  tested : (P : Program Γ) (t : Var Γ nat) (s : Supply) (γ : Envᴸ Γ) (n : Nat) → resolve δ (valueᴸ t γ) ≡ numᴸ n → tree-after δ (observePair (run P t s γ)) ≡ tree-after δ (guard-at n (at-test P s γ))
  tested (draw _ f as P) t s γ n h = tested P (there t) _ _ n h
  tested (test g a b)    t s γ n h = trans (sym (after-pair (settledᴸ (left s) (M (valueᴸ t γ)) q)))
    (trans (cong observePair (trans (test-after (left s) q (M (valueᴸ t γ))) (trans (cong (λ x → resolve-pair δ (settledᴸ (left s) x q)) (minus-same (left (left (right s))) (valueᴸ t γ) (numᴸ n) (trans h (sym (numeral-stays δ n))) G))
      (sym (test-after (left s) q (M (numᴸ n)))))))
      (after-pair (settledᴸ (left s) (M (numᴸ n)) q)))
    where
    G = run-sum g (left (right (right (left (right s))))) γ
    q = Point.after (at-test (test g a b) s γ)
    M : Natᴸ → Natᴸ
    M v = minusᴸ (left (left (right s))) v G

------------------------------------------------------------------------
-- 2. The route

module _ {Δ : Ctx} {e : Exp Δ (nat ⊗ nat)} {f : Supply → Curried Δ Pairᴸ} where

  settled-guard : (p : Package e f) (s : Supply) (γ : Envᴸ Δ) (δ : Decisions) (n : Nat) → resolve δ (valueᴸ (Package.owed p) γ) ≡ numᴸ n →
                  tree-after δ (tree (checked p) s γ) ≡ guard-at n (resolve-point δ (at-test (Package.program p) s γ))
  settled-guard (package P t _ E) s γ δ n h = trans (cong (λ q → tree-after δ (observePair q)) (E s γ)) (trans (tested δ P t s γ n h) (sym (after-guard δ n (at-test P s γ))))

  settled-right : (k m : Nat) (o : Offer e f) (s : Supply) (γ : Envᴸ Δ) (δ : Decisions) (a : Settled-amount o γ δ) → ask-settled k m o s γ δ a ≡ search m δ (tree o s γ)
  settled-right k m o@(checked p) s γ δ (number-after (n , h)) = trans (cong (Given.whole-on k m n P) (list-if p s γ δ n h))
      (trans (installed-right k m (hints-for n P) (tree-after δ (tree o s γ)) (settled-guard p s γ δ n h)) (sym (same-search δ m (tree o s γ))))
    where P = resolve-point δ (at-test (Package.program p) s γ)
  settled-right k m o@(ordinary _) s γ δ (number-after _) = trans (installed-right k m (route-after δ (route o s γ)) (tree-after δ (tree o s γ)) (fits-after o s γ δ)) (sym (same-search δ m (tree o s γ)))
  settled-right k m o@(ordinary _) s γ δ computed         = trans (installed-right k m (route-after δ (route o s γ)) (tree-after δ (tree o s γ)) (fits-after o s γ δ)) (sym (same-search δ m (tree o s γ)))
  settled-right k m o@(checked _)  s γ δ computed         = trans (installed-right k m (route-after δ (route o s γ)) (tree-after δ (tree o s γ)) (fits-after o s γ δ)) (sym (same-search δ m (tree o s γ)))

  -- What CA36P's caller may give is good here too, with any decisions.
  from-before : (o : Offer e f) (γ : Envᴸ Δ) (δ : Decisions) → Given.Amount o γ → Settled-amount o γ δ
  from-before (checked p)  γ δ (number (n , h)) = number-after (n , trans (cong (resolve δ) h) (numeral-stays δ n))
  from-before (ordinary _) γ δ (number _)       = number-after tt
  from-before o            γ δ Given.computed   = computed

  as-before : (k m : Nat) (o : Offer e f) (s : Supply) (γ : Envᴸ Δ) (δ : Decisions) (a : Given.Amount o γ) → ask-settled k m o s γ δ (from-before o γ δ a) ≡ ask-after k m o s γ a δ
  as-before k m o s γ δ a = trans (settled-right k m o s γ δ (from-before o γ δ a)) (sym (after-right k m o s γ a δ))
