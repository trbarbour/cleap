{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA34N, the theorems. For every request and every text, whoever wrote it, the new way back gives the very
-- reply of CA32I (1) and of CA33I (2): the same refusal, or the same state. There is no premise. So what is
-- done with the reply is the same too, and all that they prove holds here (3).
module CA34N.Right where

open import Agda.Builtin.Nat using (_==_)
open import Kics.Base
open import Kics.Bag using (sym ; trans ; cong ; subst)
open import Kics.Runtime using (Decisions)
open import CA19B.Plan using (Plan)
open import CA22B.Text using (Symbol)
open import CA23G.Cursor using (ask)
open import CA30I.Reader using (shown ; after)
open import CA31I.Exact using (Whenever ; state-at)
open import CA31I.Place using (Slip ; slip ; if-same ; same-given)
import CA31I.Place as Place
import CA32I.Right as One-right
import CA32I.Saved as One
import CA33I.Right as Several-right
import CA33I.Together as Several
open import CA33N.Equal using (same-nat-is)
open import CA34N.Restore
open One using (Code ; Here ; meaning ; same-plan)

module _ (f : Nat) (δ : Decisions) where

  same-run-is : (g : Nat) (ε : Decisions) → same-run f δ g ε ≡ Place.same-nat g f && same-given ε δ
  same-run-is g ε = cong (_&& same-given ε δ) (sym (same-nat-is g f))

  admit-is : {A : Set} (p : Plan A) (z : Slip) → admit f δ p z ≡ Place.admit f δ p z
  admit-is p (slip g ε π bs) = cong (λ b → if-same b π bs) (same-run-is g ε)

module _ (c : Code) (f : Nat) (δ : Decisions) where

  ----------------------------------------------------------------------
  -- 1. ONE PLACE

  compared-is : (a b : Bool) (z : Slip) → compared c f δ a b z ≡ One.compared c f δ a b z
  compared-is false _     z = refl
  compared-is true  false z = refl
  compared-is true  true  z = cong (One.arrived c f δ) (admit-is f δ (meaning c) z)

  known-is : (m : Maybe One.Saved) → known c f δ m ≡ One.known c f δ m
  known-is nothing                  = refl
  known-is (just (One.saved v d z)) = compared-is (v == One.this-version) (same-plan c d) z

  same-restored : (text : List Symbol) → restore c f δ text ≡ One.restore c f δ text
  same-restored text = known-is (One.decode text)

  ----------------------------------------------------------------------
  -- 2. SEVERAL PLACES

  all-known-is : (m : Maybe Several.Bundle) → all-known c f δ m ≡ Several.known c f δ m
  all-known-is nothing                                             = refl
  all-known-is (just (Several.bundle (Several.header v d g ε) zs)) =
    cong (λ b → Several.compared c f δ (v == Several.this-version) (same-plan c d) b zs) (same-run-is f δ g ε)

  same-opened : (text : List Symbol) → opened c f δ text ≡ Several.opened c f δ text
  same-opened text = all-known-is (Several.decode text)

  ----------------------------------------------------------------------
  -- 3. WHAT FOLLOWS

  -- The next k answers from the place, or the refusal
  onward : Nat → One.Refusal ⊎ Here c f δ → One.Refusal ⊎ List (List Bool)
  onward k (inl r) = inl r
  onward k (inr s) = inr (ask (shown f) (after f) k (just s))

  same-onward : (k : Nat) (text : List Symbol) → onward k (restore c f δ text) ≡ onward k (One.restore c f δ text)
  same-onward k text = cong (onward k) (same-restored text)

  -- The reader's own text gives its state back, after any number of answers.
  own : (q : Nat) → Whenever (λ s → restore c f δ (One.store c f δ s) ≡ inr s) (state-at f δ (meaning c) q)
  own q = by (state-at f δ (meaning c) q) (One-right.own c f δ q)
    where
    by : (m : Maybe (Here c f δ)) → Whenever (λ s → One.restore c f δ (One.store c f δ s) ≡ inr s) m → Whenever (λ s → restore c f δ (One.store c f δ s) ≡ inr s) m
    by nothing  _ = tt
    by (just s) h = trans (same-restored (One.store c f δ s)) h

  -- Another fuel, near or far, is refused, and so are other first decisions.
  another-run : (z : Slip) → ((Slip.for-fuel z ≡ f) × (Slip.for-given z ≡ δ) → ⊥) → restore c f δ (One.encode (One.saved One.this-version c z)) ≡ inl One.other-run
  another-run z no = trans (same-restored (One.encode (One.saved One.this-version c z))) (One-right.another-run c f δ z no)

  -- Whatever text is accepted, the state is one where the search comes by.
  reachable : (text : List Symbol) → One-right.If-restored c f δ (One-right.Goes-on c f δ) (restore c f δ text)
  reachable text = subst (One-right.If-restored c f δ (One-right.Goes-on c f δ)) (sym (same-restored text)) (One-right.reachable c f δ text)

  all-reachable : (text : List Symbol) → Several-right.If-opened c f δ (Several-right.Every c f δ (Whenever (One-right.Goes-on c f δ))) (opened c f δ text)
  all-reachable text = subst (Several-right.If-opened c f δ (Several-right.Every c f δ (Whenever (One-right.Goes-on c f δ)))) (sym (same-opened text)) (Several-right.reachable c f δ text)
