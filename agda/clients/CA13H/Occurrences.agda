{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA13H: a store has a SET of models. The runtime's search has a LIST of
-- occurrences, one for each derivation. Small trees show that neither the order nor
-- the number carries over.
module CA13H.Occurrences where

open import Kics.Base
open import Kics.Bag using (_≅_; to; from; from-to; cong; sym; trans; Discrete; Dec; yes; no; unique)
open import Kics.Runtime
open import CA13H.Language
open import CA13H.Store
open import CA13H.Enumerate using (listed; models)
open import CA13H.Query
open import CA13H.Controls using (x₂; y₂; pair; equal)

i j k : ID
i = false ∷ []
j = true ∷ []
k = []

bit : ID → Tree Bool
bit c = choice c (ret false) (ret true)

when-same : Bool → Bool → Tree (Val 2) → Tree (Val 2)
when-same true  true  t = t
when-same false false t = t
when-same true  false t = fail
when-same false true  t = fail

found-by : {A : Set} → List A → Outcome A
found-by xs = outcome xs exhausted

------------------------------------------------------------------------
-- 1. Where the two do agree: every unknown is in the answer, and each has a key that
-- is read. `x ≐ y`, once by reading one key twice, once by a guard over two keys.

shared guarded : Tree (Val 2)
shared  = bit i >>=ᵀ λ x → bit i >>=ᵀ λ y → ret (pair x y)
guarded = bit i >>=ᵀ λ x → bit j >>=ᵀ λ y → when-same x y (ret (pair x y))

agreeing : (search 2 [] shared ≡ found-by (listed 2 equal)) × (search 2 [] guarded ≡ found-by (listed 2 equal))
agreeing = refl , refl

------------------------------------------------------------------------
-- 2. A hidden unknown. The answer shows `x` alone. As a set there is one answer for
-- each bit. The search finds each twice, since `y` was drawn.

draws-hidden draws-one : Tree Bool
draws-hidden = bit i >>=ᵀ λ x → bit j >>=ᵀ λ _ → ret x
draws-one    = bit i

hidden-once : listed 1 (hide 1 1 (start 2)) ≡ (tt , false) ∷ (tt , true) ∷ []
hidden-once = refl

found-twice : search 2 [] draws-hidden ≡ found-by (false ∷ false ∷ true ∷ true ∷ [])
found-twice = refl

-- 3. An unknown that no path reads. Now there are fewer occurrences than models: two
-- against the four valuations of `x` and `y`.
unread : (search 2 [] draws-one ≡ found-by (false ∷ true ∷ [])) × (models 2 (start 2) ≡ 4)
unread = refl , refl

-- 4. Saying the same again. A constraint does nothing the second time (`redundant` in
-- `Controls`). A second branch doubles every occurrence.
said-twice : search 2 [] (choice k draws-one draws-one) ≡ found-by (false ∷ true ∷ false ∷ true ∷ [])
said-twice = refl

-- 5. The order is that of the branches, which no set has.
other-order : search 1 [] (choice i (ret true) (ret false)) ≡ found-by (true ∷ false ∷ [])
other-order = refl

-- 6. No answers, for two reasons. A problem without solutions is finished. A search
-- without fuel is cut, and what it would find isn't known.
clash : Tree (Val 2)
clash = bit i >>=ᵀ λ { false → fail ; true → bit i >>=ᵀ λ { false → ret (pair true false) ; true → fail } }

nothing-there : (search 1 [] clash ≡ outcome [] exhausted) × (solve 2 (x₂ is true ∷ x₂ is false ∷ []) ≡ nothing)
nothing-there = refl , refl
nothing-yet : search 0 [] draws-one ≡ outcome [] cut
nothing-yet = refl

------------------------------------------------------------------------
-- So the set of values doesn't determine the number of derivations.

SameValues : Tree Bool → Tree Bool → Set
SameValues t u = (v : Bool) → Derivation [] t v ⇔ Derivation [] u v

same-values : SameValues draws-hidden draws-one
same-values v = (λ { (inl (inl e)) → inl e ; (inl (inr e)) → inl e ; (inr (inl e)) → inr e ; (inr (inr e)) → inr e })
              , λ { (inl e) → inl (inl e) ; (inr e) → inr (inl e) }

values-dont-count : ((t u : Tree Bool) → SameValues t u → (v : Bool) → Derivation [] t v ≅ Derivation [] u v) → ⊥
values-dont-count h = two (trans (sym (from-to b (inl (inl refl)))) (trans (cong (from b) (one _ _)) (from-to b (inl (inr refl)))))
  where
  b = h draws-hidden draws-one same-values false
  bits : Discrete Bool
  bits true  true  = yes refl
  bits false false = yes refl
  bits true  false = no λ ()
  bits false true  = no λ ()
  one : (d e : Derivation [] draws-one false) → d ≡ e
  one (inl d) (inl e) = cong inl (unique bits d e)
  one (inr ()) _
  one _ (inr ())
  two : _≡_ {A = Derivation [] draws-hidden false} (inl (inl refl)) (inl (inr refl)) → ⊥
  two ()
