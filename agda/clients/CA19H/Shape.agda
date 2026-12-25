{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA19H, what the rule rests on, in step CA13D's model of one draw. `K u g` is what
-- follows when `u` was drawn and `g` is left of the fuel. `c` is the price of all of it.
module CA19H.Shape where

open import Kics.Base
open import Kics.Bag using (sym; trans; cong; subst)
open import Kics.Runtime
open import CA10E.Budgets using (≤-trans)
open import CA13D.Arithmetic using (_≤ᵇ_; Means; tested; test-true; more; +-zero)
open import CA13D.Draws using (draw; ended; draw-status)
open import CA19H.Rule

private
  complete : (s : Status) → Exhausted s → s ≡ exhausted
  complete exhausted _ = refl

  both-complete : (s r : Status) → Exhausted s → Exhausted r → Exhausted (both s r)
  both-complete exhausted exhausted _ _ = tt

  below : (b c g : Nat) → b + c ≤ g → c ≤ g
  below b c g p = ≤-trans c (b + c) g (more b c) p

module _ {A : Set} (K : Nat → Nat → Outcome A) (c : Nat) where

  -- If nothing that follows is cut once it has `c`, the bounds together are enough.
  enough : ((u g : Nat) → c ≤ g → Exhausted (status (K u g))) → (f b : Nat) → b + c ≤ f → Exhausted (status (draw f b K))
  enough h f       zero    p = h 0 f p
  enough h (suc f) (suc b) p = both-complete (status (K (suc b) f)) _ (h (suc b) f (below b c f p)) (enough h f b p)

  -- A complete run has paid for its own numbers, whatever follows.
  at-least : (f b : Nat) → Exhausted (status (draw f b K)) → b ≤ f
  at-least f       zero    e = tt
  at-least zero    (suc b) ()
  at-least (suc f) (suc b) e = at-least f b (snd (both-exhausted (status (K (suc b) f)) _ e))

  -- The rule needs the full price only after 0. So a test between the draws that rejects
  -- numbers above 0 early changes nothing.
  zero-decides : ((u g : Nat) → c ≤ g → Exhausted (status (K u g))) → ((g : Nat) → status (K 0 g) ≡ ended (c ≤ᵇ g))
               → (f b : Nat) → status (draw f b K) ≡ rule b c f
  zero-decides h z f       zero    = z f
  zero-decides h z zero    (suc b) = refl
  zero-decides h z (suc f) (suc b) = trans (cong (both (status (K (suc b) f))) (zero-decides h z f b)) (by ((b + c) ≤ᵇ f) (tested (b + c) f))
    where
    late : (s : Status) → both s cut ≡ cut
    late exhausted = refl
    late cut       = refl
    by : (d : Bool) → Means (b + c) f d → both (status (K (suc b) f)) (ended d) ≡ ended d
    by true  p = cong (λ s → both s exhausted) (complete _ (h (suc b) f (below b c f p)))
    by false p = late _

-- The rule for any test after both draws, if the test is never cut
after-both : {A : Set} (E : Nat → Nat → Nat → Outcome A) → ((u z g : Nat) → status (E u z g) ≡ exhausted)
           → (b c f : Nat) → status (draw f b λ u g → draw g c (E u)) ≡ rule b c f
after-both E h b c f = zero-decides _ c
  (λ u g p → subst Exhausted (sym (trans (one u g) (cong ended (test-true c g p)))) tt) (one 0) f b
  where
  one : (u g : Nat) → status (draw g c (E u)) ≡ ended (c ≤ᵇ g)
  one u g = trans (draw-status (E u) 0 g c (h u)) (cong (λ n → ended (n ≤ᵇ g)) (+-zero c))

-- If every number is rejected before the second draw, the first bound alone is the price.
rejected : {A : Set} (b f : Nat) → status (draw {A} f b λ _ _ → outcome [] exhausted) ≡ rule b 0 f
rejected b f = draw-status _ 0 f b λ _ _ → refl
