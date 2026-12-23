{-# OPTIONS --safe --cubical-compatible #-}

-- What has been decided, as far as a client can tell: by looking up identities.
-- Two lists of decisions that agree on every lookup count as one here, whatever
-- the order in which they were made.
module Link.States where

open import Kics.Base
open import Kics.Bag
open import Kics.Runtime

------------------------------------------------------------------------
-- What has been decided

infixr 9 _∘_
_∘_ : {A B C : Set} → (B → C) → (A → B) → A → C
(f ∘ g) a = f (g a)

false≢true : false ≡ true → ⊥
false≢true e = subst (λ { false → ⊤ ; true → ⊥ }) e tt

nothing≢just : {A : Set} {a : A} → nothing ≡ just a → ⊥
nothing≢just e = subst (λ { nothing → ⊤ ; (just _) → ⊥ }) e tt

sameID-refl : (i : ID) → sameID i i ≡ true
sameID-refl []          = refl
sameID-refl (false ∷ i) = sameID-refl i
sameID-refl (true ∷ i)  = sameID-refl i

sameID-true : (i j : ID) → sameID i j ≡ true → i ≡ j
sameID-true []          []          e = refl
sameID-true []          (_ ∷ _)     e = ⊥-elim (false≢true e)
sameID-true (false ∷ i) []          e = ⊥-elim (false≢true e)
sameID-true (true ∷ i)  []          e = ⊥-elim (false≢true e)
sameID-true (false ∷ i) (false ∷ j) e = cong (false ∷_) (sameID-true i j e)
sameID-true (false ∷ i) (true ∷ j)  e = ⊥-elim (false≢true e)
sameID-true (true ∷ i)  (false ∷ j) e = ⊥-elim (false≢true e)
sameID-true (true ∷ i)  (true ∷ j)  e = cong (true ∷_) (sameID-true i j e)

decided-here : (i : ID) (b : Bool) (δ : Decisions) → decided i ((i , b) ∷ δ) ≡ just b
decided-here i b δ with sameID i i | sameID-refl i
... | true  | _ = refl
... | false | e = ⊥-elim (false≢true e)

decided-other : (i j : ID) (b : Bool) (δ : Decisions) → (i ≡ j → ⊥) → decided i ((j , b) ∷ δ) ≡ decided i δ
decided-other i j b δ n with sameID i j | sameID-true i j
... | true  | e = ⊥-elim (n (e refl))
... | false | _ = refl

-- `ω` keeps all that `δ` has decided.
Into : Decisions → Decisions → Set
Into δ ω = (i : ID) (b : Bool) → decided i δ ≡ just b → decided i ω ≡ just b

into-trans : (δ θ ω : Decisions) → Into δ θ → Into θ ω → Into δ ω
into-trans δ θ ω f g i b e = g i b (f i b e)

into-new : (δ : Decisions) (j : ID) (c : Bool) → decided j δ ≡ nothing → Into δ ((j , c) ∷ δ)
into-new δ j c n i b e = trans (decided-other i j c δ λ { refl → nothing≢just (trans (sym n) e) }) e

-- Two paths whose decisions are kept by one `ω` can't have turned apart.
no-turn : {A : Set} {ω : Decisions} (i : ID) → decided i ω ≡ just false → decided i ω ≡ just true → A
no-turn i e f = ⊥-elim (false≢true (cong (λ { nothing → false ; (just b) → b }) (trans (sym e) f)))

same-id : (i j : ID) → Dec (i ≡ j)
same-id []          []          = yes refl
same-id []          (_ ∷ _)     = no λ e → subst (λ { [] → ⊤ ; (_ ∷ _) → ⊥ }) e tt
same-id (_ ∷ _)     []          = no λ e → subst (λ { [] → ⊥ ; (_ ∷ _) → ⊤ }) e tt
same-id (b ∷ i)     (c ∷ j) with bits b c | same-id i j
  where
  bits : Discrete Bool
  bits false false = yes refl
  bits false true  = no false≢true
  bits true  false = no (false≢true ∘ sym)
  bits true  true  = yes refl
... | yes refl | yes refl = yes refl
... | no n     | _        = no λ e → n (cong (λ { [] → b ; (x ∷ _) → x }) e)
... | yes _    | no n     = no λ e → n (cong (λ { [] → i ; (_ ∷ x) → x }) e)
