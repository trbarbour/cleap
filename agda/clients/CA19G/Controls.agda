{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA19G, closed cases, and two faulty discoveries. The answers were written by hand.
module CA19G.Controls where

open import Kics.Base
open import Kics.Bag using (cong; trans; sym)
open import Kics.Runtime using (ID; cut; exhausted; module Outcome)
open import Kics.Types using (pairᴸ)
open import Meaning.Demand using (Ctx; ∅; _▸_; nat; _⊗_)
open import CA13H.Language renaming (Var to Unknown)
open import CA18B.Hints using (size; key)
open import CA18B.Syntax using (Guard)
open import CA18B.Payment using (payment; ones; twos; numbers; keys-of)
open import CA19G.Index
open import CA19G.Summary
open import CA19G.Tools
open import CA19G.Right
open import CA19G.Payment

------------------------------------------------------------------------
-- 1. All four searches: a payment with three ways, one without any, and one that is cut

four : (t b c k m : Nat) → List Pay
four t b c k m = asked false false t b c k m ∷ asked true false t b c k m ∷ asked false true t b c k m ∷ asked true true t b c k m ∷ []

all-four : Pay → List Pay
all-four r = r ∷ r ∷ r ∷ r ∷ []

pays-four : four 4 4 2 99 6 ≡ all-four (result ((4 , 0) ∷ (2 , 1) ∷ (0 , 2) ∷ []) exhausted)
pays-four = refl

too-much : four 9 4 2 99 6 ≡ all-four (result [] exhausted)
too-much = refl

cut-first : (four 9 4 2 99 3 ≡ all-four (result [] cut)) × (four 4 4 2 99 3 ≡ all-four (result ((4 , 0) ∷ []) cut))
cut-first = refl , refl

------------------------------------------------------------------------
-- 2. Hits and misses. The key of the first `x` choice, and one that no number has

ks : List ID
ks = keys-of 1 1

foreign : ID
foreign = true ∷ []

hit-and-miss : (lookup ks (index ks λ x → x) (key ks (inr (inl tt))) ≡ just (inr (inl tt))) × (lookup ks (index ks λ x → x) foreign ≡ nothing)
             × (tells-of ks (index ks λ x → x) foreign true ≡ [])
hit-and-miss = refl , refl , refl

------------------------------------------------------------------------
-- 3. A stale range. At each choice, the range that was found after the decision for the
-- first branch is kept for the second one too.

stale : Summed → Summed
stale zeroˢ               = zeroˢ
stale (sucˢ a)            = sucˢ (stale a)
stale (choiceˢ i p l _ r) = choiceˢ i p (stale l) p (stale r)
stale failˢ               = failˢ

staleᴱ : (Γ : Ctx) → Envˢ Γ → Envˢ Γ
staleᴱ ∅             σ       = tt
staleᴱ (Γ ▸ nat)     (σ , a) = staleᴱ Γ σ , stale a
staleᴱ (Γ ▸ (_ ⊗ _)) σ       = staleᴱ Γ σ

stale-tools : (t b c : Nat) (ks : List ID) → Tools (Guard.scope payment) ks
stale-tools t b c ks = with-summaries ks (staleᴱ (Guard.scope payment) (summaries (Guard.scope payment) (numbers t b c))) (plain-tools (numbers t b c) ks)

-- Two units with at most two coins of one and one of two. Both ways are lost.
stale-loses : (asked false true 2 2 1 99 3 ≡ result ((2 , 0) ∷ (0 , 1) ∷ []) exhausted)
            × (asked-with 2 2 1 99 3 (keys-of 2 1) (stale-tools 2 2 1 (keys-of 2 1)) ≡ result [] exhausted)
stale-loses = refl , refl

------------------------------------------------------------------------
-- 4. Colliding keys. An index that looks at the first two bits of a key only

shortened : ID → ID
shortened (a ∷ b ∷ _) = a ∷ b ∷ []
shortened i           = i

colliding : (us : List ID) → Index (Unknown (size us))
colliding us = go us λ x → x
  where
  go : {N : Nat} (vs : List ID) → (Unknown (size vs) → Unknown N) → Index (Unknown N)
  go []       f = none
  go (i ∷ vs) f = insert (shortened i) (f (inl tt)) (go vs λ x → f (inr x))

colliding-tools : (t b c : Nat) (us : List ID) → Tools (Guard.scope payment) us
colliding-tools t b c us = record T { find-one = λ i → lookup us (colliding us) (shortened i) ; find-all = λ i b → tells-of us (colliding us) (shortened i) b }
  where T = plain-tools (numbers t b c) us

colliding-loses : (asked true false 4 4 2 99 6 ≡ result ((4 , 0) ∷ (2 , 1) ∷ (0 , 2) ∷ []) exhausted)
                × (asked-with 4 4 2 99 6 (keys-of 4 2) (colliding-tools 4 4 2 (keys-of 4 2)) ≡ result [] exhausted)
colliding-loses = refl , refl

-- So neither of them agrees with the landed discovery. `asked-same` would keep the answers.
private
  number-of : {A : Set} → List A → Nat
  number-of []       = 0
  number-of (_ ∷ xs) = suc (number-of xs)

  none-isn't-some : {n : Nat} → 0 ≡ suc n → ⊥
  none-isn't-some ()

  as-landed : (t b c : Nat) (us : List ID) {T : Tools (Guard.scope payment) us} → Agrees (numbers t b c) us T
            → number-of (Outcome.answers (as-outcome (asked-with t b c 99 (b + c) us T)))
            ≡ number-of (Outcome.answers (as-outcome (asked-with t b c 99 (b + c) us (plain-tools (numbers t b c) us))))
  as-landed t b c us a = cong (λ o → number-of (Outcome.answers o))
    (trans (asked-same a sum t p 99 (b + c)) (sym (asked-same (plain-agrees (numbers t b c) us) sum t p 99 (b + c))))
    where
    sum = Guard.sum payment
    p   = pairᴸ (ones b) (twos c)

stale-disagrees : Agrees (numbers 2 2 1) (keys-of 2 1) (stale-tools 2 2 1 (keys-of 2 1)) → ⊥
stale-disagrees a = none-isn't-some (as-landed 2 2 1 (keys-of 2 1) a)

colliding-disagrees : Agrees (numbers 4 4 2) (keys-of 4 2) (colliding-tools 4 4 2 (keys-of 4 2)) → ⊥
colliding-disagrees a = none-isn't-some (as-landed 4 4 2 (keys-of 4 2) a)
