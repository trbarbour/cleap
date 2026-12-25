{-# OPTIONS --safe --cubical-compatible #-}

-- One step of a structural recursion that may choose, and the rule for it.
-- `Step r τ e f t` says how to come from the place of the step to the recursive call:
-- `e` is translated by `f`, `r` is the variable for the result of the call, and the
-- turns `t` lead to the place of the supply that the call gets. Agda finds `e`, `f` and
-- `t` from the constructors, so a user names no place. The parts that the way passes by
-- come with ordinary certificates of Link.Places, each for the whole of its place.
module CA13E.Step where

open import Kics.Base
open import Kics.Runtime
open import Kics.Supplies using (own; below-left; below-right; siblings)
open import Kics.Types
open import Meaning.Demand hiding (join)
open import Link.Read
open import Link.Translate
open import Link.Places using (Curried; apply; rec⁺)
open import CA13E.Beside

-- A part of the step that the way to the call passes by, with a certificate for every place.
Aside : (Γ : Ctx) (τ : Ty) → Exp Γ τ → (Supply → Envᴸ Γ → Lifted τ) → Set
Aside Γ τ e f = (s : Supply) → Tr Γ τ e (f s) (below s)

data Step {ρ : Ty} : {Γ : Ctx} (r : Var Γ ρ) (τ : Ty) → Exp Γ τ → (Supply → Envᴸ Γ → Lifted τ) → Turns → Set where
  -- The call. As every function it gets the left side of its place, and its arguments choose nothing.
  recursive    : ∀ {Γ} {r : Var Γ ρ} → Step r ρ (var r) (λ _ → valueᴸ r) (L ∷ [])
  in-suc       : ∀ {Γ e g t} {r : Var Γ ρ} → Step r nat e g t → Step r nat (sucᵉ e) (λ s γ → sucᴸ (g (left s) γ)) (L ∷ t)
  in-first     : ∀ {Γ a b g h t} {r : Var Γ ρ} → Step r nat a g t → Aside Γ nat b h
               → Step r (nat ⊗ nat) (pairᵉ a b) (λ s γ → pairᴸ (g (left s) γ) (h (left (right s)) γ)) (L ∷ t)
  in-second    : ∀ {Γ a b g h t} {r : Var Γ ρ} → Aside Γ nat a g → Step r nat b h t
               → Step r (nat ⊗ nat) (pairᵉ a b) (λ s γ → pairᴸ (g (left s) γ) (h (left (right s)) γ)) (R ∷ L ∷ t)
  -- A choice of the step itself, with the call in one alternative.
  chosen-left  : ∀ {Γ τ a b g h t} {r : Var Γ ρ} → Step r τ a g t → Aside Γ τ b h
               → Step r τ (a ⁇ᵉ b) (λ s γ → choiceOf τ (ident s) (g (left s) γ) (h (right s) γ)) (L ∷ t)
  chosen-right : ∀ {Γ τ a b g h t} {r : Var Γ ρ} → Aside Γ τ a g → Step r τ b h t
               → Step r τ (a ⁇ᵉ b) (λ s γ → choiceOf τ (ident s) (g (left s) γ) (h (right s) γ)) (R ∷ t)
  -- The body of a binding may use the bound value as often as it likes: that is one value.
  bound        : ∀ {Γ σ τ a b g h t} {r : Var Γ ρ} → Step r σ a g t → Aside (Γ ▸ σ) τ b h
               → Step r τ (bindᵉ a b) (λ s γ → h (right s) (γ , g (left s) γ)) (L ∷ t)
  in-body      : ∀ {Γ σ τ a b g h t} {r : Var Γ ρ} → Aside Γ σ a g → Step (there r) τ b h t
               → Step r τ (bindᵉ a b) (λ s γ → h (right s) (γ , g (left s) γ)) (R ∷ t)
  -- In an argument of another function, which comes first with its certificate.
  in-argument  : ∀ {Γ σ τ c a k g t} {r : Var Γ ρ} → Aside (∅ ▸ σ) τ c k → Step r σ a g t
               → Step r τ (call c (ε ▹ a)) (λ s γ → k (left s) (tt , g (left (right s)) γ)) (R ∷ L ∷ t)
  in-argument₁ : ∀ {Γ σ₁ σ₂ τ c a b k g h t} {r : Var Γ ρ} → Aside (∅ ▸ σ₁ ▸ σ₂) τ c k → Step r σ₁ a g t → Aside Γ σ₂ b h
               → Step r τ (call c (ε ▹ a ▹ b)) (λ s γ → k (left s) ((tt , g (left (right s)) γ) , h (left (right (right s))) γ)) (R ∷ L ∷ t)
  in-argument₂ : ∀ {Γ σ₁ σ₂ τ c a b k g h t} {r : Var Γ ρ} → Aside (∅ ▸ σ₁ ▸ σ₂) τ c k → Aside Γ σ₁ a g → Step r σ₂ b h t
               → Step r τ (call c (ε ▹ a ▹ b)) (λ s γ → k (left s) ((tt , g (left (right s)) γ) , h (left (right (right s))) γ)) (R ∷ R ∷ L ∷ t)

private
  -- The two sides of `s`, with the call on one of them.
  call-left : (t : Turns) (s : Supply) → Apart (beside t (left s)) (below (right s))
  call-left t s i a = siblings s (beside-in t (left s) i a)

  call-right : (t : Turns) (s : Supply) → Apart (below (left s)) (beside t (right s))
  call-right t s i a b = siblings s a (beside-in t (right s) i b)

  to-left : (s : Supply) → below (left (right s)) ⊆ below (right s)
  to-left s i = below-left (right s)

-- A step is a translation, and chooses only beside its call.
translate : ∀ {ρ Γ τ e f t} {r : Var Γ ρ} → Step r τ e f t → (s : Supply) → Tr Γ τ e (f s) (beside t s)
translate {r = r} recursive s = inᵗ (λ i ()) (varᵗ r λ _ → refl)
translate (in-suc p) s = inᵗ (λ i a → inr (inr a)) (sucᵗ (λ _ → refl) (translate p (left s)))
translate (in-first {t = t} p u) s = inᵗ (λ { i (inl a) → inr (inr a) ; i (inr b) → inr (inl b) })
  (pairᵗ (λ _ → refl) (translate p (left s)) (inᵗ (to-left s) (u (left (right s)))) (call-left t s))
translate (in-second {t = t} u p) s = inᵗ (λ i → inr)
  (pairᵗ (λ _ → refl) (u (left s)) (inᵗ (λ i a → inr (inr a)) (translate p (left (right s)))) (call-right (L ∷ t) s))
translate (chosen-left {t = t} p u) s = inᵗ (λ { i (inl e) → inl e ; i (inr (inl a)) → inr (inr a) ; i (inr (inr b)) → inr (inl b) })
  (choiceᵗ (ident s) (λ _ → refl) (translate p (left s)) (u (right s))
    (λ { i refl a → fresh (L ∷ []) s i (beside-in t (left s) i a) (inl refl) }) (λ { i refl b → fresh (R ∷ []) s i b (inl refl) }))
translate (chosen-right {t = t} u p) s = choiceᵗ (ident s) (λ _ → refl) (u (left s)) (translate p (right s))
    (λ { i refl a → fresh (L ∷ []) s i a (inl refl) }) (λ { i refl b → fresh (R ∷ []) s i (beside-in t (right s) i b) (inl refl) })
translate (bound {t = t} p u) s = inᵗ (λ { i (inl a) → inr (inr a) ; i (inr b) → inr (inl b) })
  (bindᵗ (λ _ → refl) (translate p (left s)) (u (right s)) (call-left t s))
translate (in-body {t = t} u p) s = inᵗ (λ i → inr) (bindᵗ (λ _ → refl) (u (left s)) (translate p (right s)) (call-right t s))
translate (in-argument {t = t} c p) s = inᵗ (λ { i (inl a) → inr (inr a) ; i (inr b) → inr (inl b) })
  (callᵗ (λ _ → refl) (in* (λ { i (inl ()) ; i (inr a) → inr (inr a) }) (_▹ᵗ_ {apart = λ i ()} εᵗ (translate p (left (right s))))) (c (left s))
    λ i a b → call-right (L ∷ t) s i b a)
translate (in-argument₁ {t = t} c p u) s = inᵗ (λ { i (inl a) → inr (inr a) ; i (inr b) → inr (inl b) })
  (callᵗ (λ _ → refl)
    (in* (λ { i (inl (inl ())) ; i (inl (inr a)) → inr (inr a) ; i (inr b) → inr (inl b) })
      (_▹ᵗ_ {apart = λ { i (inl ()) ; i (inr a) b → call-left t (right s) i a b }}
        (_▹ᵗ_ {apart = λ i ()} εᵗ (translate p (left (right s)))) (inᵗ (to-left (right s)) (u (left (right (right s)))))))
    (c (left s)) λ i a b → call-right (L ∷ t) s i b a)
translate (in-argument₂ {t = t} c u p) s = inᵗ (λ { i (inl a) → inr (inr a) ; i (inr b) → inr (inl b) })
  (callᵗ (λ _ → refl)
    (in* (λ { i (inl (inl ())) ; i (inl (inr a)) → inr (inl a) ; i (inr b) → inr (inr b) })
      (_▹ᵗ_ {apart = λ { i (inl ()) ; i (inr a) b → call-right (L ∷ t) (right s) i a b }}
        (_▹ᵗ_ {apart = λ i ()} εᵗ (u (left (right s)))) (inᵗ (λ i a → inr (inr a)) (translate p (left (right (right s)))))))
    (c (left s)) λ i a b → call-right (R ∷ L ∷ t) s i b a)

------------------------------------------------------------------------
-- The recursion

-- The environment with `n` in the place of the variable `x`.
put : ∀ {Γ} → Var Γ nat → Natᴸ → Envᴸ Γ → Envᴸ Γ
put here      n (γ , _) = γ , n
put (there x) n (γ , v) = put x n γ , v

-- The function `f`, with its argument `x` apart from the others.
matching : (Γ : Ctx) {τ : Ty} → (Supply → Curried Γ (Lifted τ)) → Var Γ nat → Supply → Natᴸ → Envᴸ Γ → Lifted τ
matching Γ f x s n γ = apply Γ (f s) (put x n γ)

-- `rec⁺` for the function `f`, with its prefix and its region from the step. What is left is that `f`
-- unfolds as the two arms say. For a generated `f` that holds by `refl`, and only there the turns meet
-- the program: a wrong step is refused there, whatever it is.
recursion : ∀ {Γ τ z b fz fb t} (f : Supply → Curried Γ (Lifted τ)) (x : Var Γ nat)
          → Aside Γ τ z fz → Step {Γ = Γ ▸ nat ▸ τ} here τ b fb t → Unfolds (matching Γ f x) (path t ++_) fz fb
          → (s : Supply) → Tr Γ τ (rec (var x) z b) (λ γ → matching Γ f x s (valueᴸ x γ) γ) (below s)
recursion {Γ} {t = t} f x zeros step unfolds s =
  rec⁺ s (matching Γ f x) x (path t) (beside t) unfolds zeros (translate step) (beside-in t) (fresh-path t)
