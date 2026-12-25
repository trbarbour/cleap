{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA12E, the derived translations against ones that weren't derived, on queries whose
-- argument holds a shared choice. `weigh` has the one that the pilot wrote by hand in step
-- CA4, with the rules of Link.Places. Those of `less` and `below` are written here with the
-- constructors of Link.Translate alone, and with other regions. Two translations agree if
-- they send each source derivation to the same way through the program, so equal answers
-- aren't enough.
module CA12E.Compare where

open import Kics.Base
open import Kics.Bag
open import Kics.Runtime
open import Kics.Supplies using (below-left; sides)
open import Kics.Examples hiding (one)
open import Meaning.Demand hiding (join)
open import Meaning.Answers using (results; results≅)
open import Link.Read
open import Link.Translate
open import Link.Places
open import Link.Statement using (Agrees)
open import Link.Correct using (closed-correct)
open import Link.Derive using (derive)
open import Translated using (weighᵗ)
open import CA12E.Quiet
open import CA12E.Programs renaming (below to pred; belowᴸ to predᴸ; belowᴱ to predᴱ)
open import CA12E.Derived renaming (below° to pred°)

------------------------------------------------------------------------
-- By hand. The step of `less` is said to choose below its callee, where it chooses nothing.

pred-by-hand : (s : Supply) → Tr (∅ ▸ nat) nat predᴱ (λ γ → predᴸ s (snd γ)) (below s)
pred-by-hand s = inᵗ (λ { i (inl ()) ; i (inr a) → a })
  (recᵗ {F = λ s n _ → predᴸ s n} {fz = λ _ _ → failᴺ} {fb = λ _ γ → snd (fst γ)} {zeros = λ _ → nowhere} {steps = λ _ → nowhere} {all = below}
    left s (λ _ → refl)
    record { at-zero = λ _ _ → refl ; at-suc = λ _ _ _ → refl ; at-choice = λ _ _ _ _ _ → refl ; at-fail = λ _ _ → refl }
    (varᵗ here λ _ → refl) (λ _ → failᵗ λ _ → refl) (λ _ → varᵗ (there here) λ _ → refl)
    record { zero-in = λ _ _ () ; step-in = λ _ _ () ; next-in = λ s _ → below-left s ; fresh = λ _ _ _ () } λ _ ())

less-by-hand : (s : Supply) → Tr (∅ ▸ nat ▸ nat) nat lessᴱ (λ γ → lessᴸ s (snd (fst γ)) (snd γ)) (below s)
less-by-hand s = inᵗ (λ { i (inl ()) ; i (inr a) → a })
  (recᵗ {F = λ s n γ → lessᴸ s (snd (fst γ)) n} {fz = λ _ γ → snd (fst γ)} {fb = λ s γ → predᴸ (left s) (snd γ)}
        {zeros = λ _ → nowhere} {steps = λ s → below (left s)} {all = below}
    (λ s → left (left (right s))) s (λ _ → refl)
    record { at-zero = λ _ _ → refl ; at-suc = λ _ _ _ → refl ; at-choice = λ _ _ _ _ _ → refl ; at-fail = λ _ _ → refl }
    (varᵗ here λ _ → refl) (λ _ → varᵗ (there here) λ _ → refl)
    (λ s → inᵗ (λ { i (inl (inl ())) ; i (inl (inr ())) ; i (inr b) → b })
      (callᵗ (λ _ → refl) (_▹ᵗ_ {apart = λ _ ()} εᵗ (varᵗ here λ _ → refl)) (pred-by-hand (left s)) λ { i (inl ()) ; i (inr ()) }))
    record { zero-in = λ _ _ () ; step-in = λ s _ → below-left s ; next-in = λ s i a → Kics.Supplies.within (false ∷ false ∷ true ∷ []) s i a
           ; fresh = λ s i a b → sides [] (false ∷ false ∷ []) s i b a } λ _ ())

------------------------------------------------------------------------
-- The queries, each from both. `derive` puts them together, given the callee's certificate.

derived-weigh : TranslatesFor registered weigh
derived-weigh = loosen weigh°
derived-less : TranslatesFor registered less
derived-less = loosen less°
hand-less : TranslatesFor registered less
hand-less = less-by-hand

weigh-derived weigh-hand : TranslatesFor registered sharedWeigh
weigh-derived = derive ((quote coinᴱ , quote coinᵗ) ∷ (quote weighᴱ , quote derived-weigh) ∷ []) registered sharedWeigh
weigh-hand    = derive ((quote coinᴱ , quote coinᵗ) ∷ (quote weighᴱ , quote weighᵗ) ∷ []) registered sharedWeigh

less-derived less-hand : TranslatesFor registered sharedLess
less-derived = derive ((quote coinᴱ , quote coinᵗ) ∷ (quote lessᴱ , quote derived-less) ∷ []) registered sharedLess
less-hand    = derive ((quote coinᴱ , quote coinᵗ) ∷ (quote lessᴱ , quote hand-less) ∷ []) registered sharedLess

------------------------------------------------------------------------
-- Answers written by hand: 1 and 4 for the two sides of the coin, and 1 for both. Were the
-- coin drawn twice, `weigh` would yield 2 and 3 as well, and `less` 0 and 2.

weigh-answers : results sharedWeighᴱ ≡ 1 ∷ 4 ∷ []
weigh-answers = refl
less-answers : results sharedLessᴱ ≡ 1 ∷ 1 ∷ []
less-answers = refl

-- All derivations of an answer are in the list, so it is enough to look at each place.
module _ (e : Exp ∅ nat) (f : Supply → Natᴸ) (t u : Agrees e f observeNat) where

  Alike : Set
  Alike = (v : Nat) (d : _yields_ {nat} e v) → to (t v) d ≡ to (u v) d

  alike-by : ((v : Nat) (m : v ∈ results e) → to (t v) (to (results≅ e v) m) ≡ to (u v) (to (results≅ e v) m)) → Alike
  alike-by each v d = subst (λ d → to (t v) d ≡ to (u v) d) (to-from (results≅ e v) d) (each v (from (results≅ e v) d))

private
  way : (e : Exp ∅ nat) (f : Supply → Natᴸ) → Translates {∅} e f → Agrees e f observeNat
  way e f t = closed-correct {e = e} f (t [])

weigh-alike : Alike sharedWeighᴱ sharedWeighᴸ (way sharedWeighᴱ sharedWeighᴸ weigh-derived) (way sharedWeighᴱ sharedWeighᴸ weigh-hand)
weigh-alike = alike-by sharedWeighᴱ sharedWeighᴸ (way sharedWeighᴱ sharedWeighᴸ weigh-derived) (way sharedWeighᴱ sharedWeighᴸ weigh-hand)
  λ { _ (inl refl) → refl ; _ (inr (inl refl)) → refl }

less-alike : Alike sharedLessᴱ sharedLessᴸ (way sharedLessᴱ sharedLessᴸ less-derived) (way sharedLessᴱ sharedLessᴸ less-hand)
less-alike = alike-by sharedLessᴱ sharedLessᴸ (way sharedLessᴱ sharedLessᴸ less-derived) (way sharedLessᴱ sharedLessᴸ less-hand)
  λ { _ (inl refl) → refl ; _ (inr (inl refl)) → refl }

-- The two ways to 1 are told apart: by the coin, and not by the value.
two-ways : to (way sharedLessᴱ sharedLessᴸ less-derived 1) (to (results≅ sharedLessᴱ 1) (inl refl))
         ≡ to (way sharedLessᴱ sharedLessᴸ less-derived 1) (to (results≅ sharedLessᴱ 1) (inr (inl refl))) → ⊥
two-ways ()
