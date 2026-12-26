{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA21N, closed cases with results written by hand, and wrong checks that these cases refute.
module CA21N.Controls where

open import Kics.Base
open import Kics.Bag using (sym ; trans ; cong)
open import Kics.Runtime
open import Kics.Supplies using (_occurs-in_)
open import Kics.Types
open import Kics.Examples using (upToᴱ ; upToᴸ)
open import Meaning.Demand hiding (join)
open import Search.Programs using (numᴸ)
open import CA10F.Workload using (looseᴱ ; triangleᴱ ; triangleᴸ ; looseᴸ)
open import CA13I.Keys using (keys)
open import CA21N.Origin
open import CA21N.Split
open import CA21N.Programs
open import CA21N.Certified
open import CA21N.Client

one-arg : Known (∅ ▸ nat) 0
one-arg = Still (∅ ▸ nat)

------------------------------------------------------------------------
-- 1. What is accepted, and what is refused. The verdict is about the source alone.

accepts : (split 0 looseᴱ one-arg ≡ true) × (split 0 wideᴱ (Still (∅ ▸ nat ▸ nat)) ≡ true) × (split 0 besideᴱ one-arg ≡ true) × (split 0 ignoringᴱ one-arg ≡ true)
accepts = refl , refl , refl , refl

field₁ field₂ : Pairᴸ → Tree Nat
field₁ (pairᴸ a _) = observeNat a
field₁ _           = fail
field₂ (pairᴸ _ b) = observeNat b
field₂ _           = fail

-- Both numbers of a client: every first number with every second one, each search with plenty of fuel
again-on once-on : Pairᴸ → Outcome (Nat × Nat)
again-on t = again 9 9 [] (field₁ t) (field₂ t)
once-on  t = shared-once 9 9 [] (field₁ t) (field₂ t)

------------------------------------------------------------------------
-- 2. Keys that come back inside one field do no harm. `x + x` has the key of `x` twice.

w : Pairᴸ
w = wideᴸ [] (numᴸ 1) (numᴸ 1)

private
  how-many : {A : Set} → List A → Nat
  how-many []       = 0
  how-many (_ ∷ xs) = suc (how-many xs)

  same-key : List ID → Bool
  same-key (i ∷ j ∷ _) = sameID i j
  same-key _           = false

inside-one-field : (how-many (keys (field₁ w)) ≡ 3) × (same-key (keys (field₁ w)) ≡ true)
inside-one-field = refl , refl
-- The second number is a draw up to 2 or up to 0.
wide-answers : (once-on w ≡ outcome ((2 , 2) ∷ (2 , 1) ∷ (2 , 0) ∷ (2 , 0) ∷ (0 , 2) ∷ (0 , 1) ∷ (0 , 0) ∷ (0 , 0) ∷ []) exhausted) × (again-on w ≡ once-on w)
wide-answers = refl , refl

------------------------------------------------------------------------
-- 3. One source, two callers. With a plain number the fields of `beside` are separate. If the
-- argument is itself a draw, both fields have its key, though their own supplies are siblings.

c : Pairᴸ
c = capturedᴸ [] (numᴸ 1)

shared-key : Σ ID λ i → (i occurs-in field₁ c) × (i occurs-in field₂ c)
shared-key = _ , (inl refl , inl refl)

not-separate : Separate (field₁ c) (field₂ c) → ⊥
not-separate s = s _ (inl refl) (inl refl)

captured-again : again-on c ≡ outcome ((1 , 1) ∷ (1 , 0) ∷ (0 , 1) ∷ (0 , 0) ∷ (0 , 0) ∷ []) exhausted
captured-again = refl
-- Searched once, the second number would forget what the first one decided.
captured-once : how-many (answers (once-on c)) ≡ 9
captured-once = refl
-- With a plain number
plain-beside : (once-on (besideᴸ [] (numᴸ 1)) ≡ outcome ((1 , 1) ∷ (1 , 0) ∷ (0 , 1) ∷ (0 , 0) ∷ []) exhausted) × (again-on (besideᴸ [] (numᴸ 1)) ≡ once-on (besideᴸ [] (numᴸ 1)))
plain-beside = refl , refl

------------------------------------------------------------------------
-- 4. A dependent bound. The client falls back to the ordinary search and is right.

d : Pairᴸ
d = triangleᴸ [] (numᴸ 1)

client : {Γ : Ctx} → Exp Γ (nat ⊗ nat) → Known Γ 0 → Pairᴸ → Outcome (Nat × Nat)
client e ks t = by-source (split 0 e ks) 9 9 [] (field₁ t) (field₂ t)

dependent : (client triangleᴱ one-arg d ≡ outcome ((1 , 1) ∷ (1 , 0) ∷ (0 , 0) ∷ []) exhausted) × (how-many (answers (once-on d)) ≡ 6)
dependent = refl , refl
fallbacks : (client capturedᴱ one-arg c ≡ again-on c) × (client looseᴱ one-arg (looseᴸ [] (numᴸ 1)) ≡ once-on (looseᴸ [] (numᴸ 1)))
fallbacks = refl , refl

------------------------------------------------------------------------
-- 5. No shared key isn't enough: the right tree has to be one tree. Here it depends on the
-- left VALUE. The keys are apart, and still no single tree does for both left answers.

left-tree : Tree Nat
left-tree = choice [] (ret 0) (ret 1)

by-value : Nat → Tree Nat
by-value zero    = ret 5
by-value (suc _) = choice (true ∷ []) (ret 6) (ret 7)

keys-apart : (n : Nat) → Separate left-tree (by-value n)
keys-apart zero    i o             ()
keys-apart (suc n) i (inl e)       (inl g) = two-keys (trans (sym e) g)
  where
  two-keys : _≡_ {A = ID} [] (true ∷ []) → ⊥
  two-keys ()
keys-apart (suc n) i (inl e)       (inr (inl ()))
keys-apart (suc n) i (inl e)       (inr (inr ()))
keys-apart (suc n) i (inr (inl ()))
keys-apart (suc n) i (inr (inr ()))

no-one-tree : (u : Tree Nat) → ((n : Nat) → search 9 [] u ≡ search 9 [] (by-value n)) → ⊥
no-one-tree u same with cong (λ o → how-many (answers o)) (trans (sym (same 0)) (same 1))
... | ()

------------------------------------------------------------------------
-- 6. Wrong checks

-- Only the fields' own draws are compared, and what their variables hold is forgotten. As every
-- draw of its own is a new one, this says yes to every pair.
own-draws-only : ∀ {Γ τ} → Exp Γ τ → Bool
own-draws-only (pairᵉ a b) = true
own-draws-only (bindᵉ a b) = own-draws-only b
own-draws-only (call c as) = own-draws-only c
own-draws-only _           = false

-- The variables are compared by name, and where their values come from is forgotten.
by-name : ∀ {Γ τ} → Exp Γ τ → Bool
by-name {Γ} (pairᵉ a b) = different Γ (uses a) (uses b)
  where
  different : (Γ : Ctx) → Flags Γ → Flags Γ → Bool
  different ∅       _          _          = true
  different (Γ ▸ τ) (fs , true)  (gs , true)  = false
  different (Γ ▸ τ) (fs , true)  (gs , false) = different Γ fs gs
  different (Γ ▸ τ) (fs , false) (gs , g)     = different Γ fs gs
by-name (bindᵉ a b) = by-name b
by-name (call c as) = by-name c
by-name _           = false

Right : ({Γ : Ctx} → Exp Γ (nat ⊗ nat) → Bool) → Set
Right check = check triangleᴱ ≡ true → Separate (field₁ d) (field₂ d)

own-draws-wrong : Right own-draws-only → ⊥
own-draws-wrong r = r refl _ (inl refl) (inl refl)

r₁ : Pairᴸ
r₁ = renamedᴸ [] (numᴸ 1)
by-name-wrong : (by-name renamedᴱ ≡ true → Separate (field₁ r₁) (field₂ r₁)) → ⊥
by-name-wrong r = r refl _ (inl refl) (inl refl)
-- It is too strict as well: `loose` uses `n` in both fields, and a plain number does no harm.
too-strict : by-name looseᴱ ≡ false
too-strict = refl

-- A caller that calls an open argument plain. The theorem asks for `Holds`, and that fails.
open-value : Natᴸ
open-value = choiceᴺ (true ∷ true ∷ []) (sucᴸ zeroᴸ) zeroᴸ
false-claim : Holds (∅ ▸ nat) 0 tt one-arg (tt , open-value) → ⊥
false-claim (_ , h) = h _ (inl refl)
