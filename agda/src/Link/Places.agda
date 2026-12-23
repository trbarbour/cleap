{-# OPTIONS --safe --cubical-compatible #-}

-- The rules of Link.Translate at the places in the supply where the generator puts
-- the parts of a term. A subterm at the place `s` chooses below `s`. Nothing in
-- Link.Translate or Link.Correct depends on these places: they are one way of
-- meeting the premises on regions. That the generator does use them is checked in
-- Translated, where each generated body has to unfold as its rules say.
module Link.Places where

open import Kics.Base
open import Kics.Bag
open import Kics.Runtime
open import Kics.Supplies hiding (Apart)
open import Kics.Types
open import Meaning.Demand hiding (join)
open import Link.Read
open import Link.Translate
open import Kics.Lift using (_>>=_; _>>_; vArg)
open import Link.Certify hiding (empty)
open import Link.Statement using (entryOf)
open import Agda.Builtin.Reflection using (Name; Term; TC; def; agda-sort; lit; checkType; unify)

------------------------------------------------------------------------
-- A lifted function takes its supply and then its arguments one by one

Curried : Ctx → Set → Set
Curried ∅       R = R
Curried (Γ ▸ τ) R = Curried Γ (Lifted τ → R)

apply : (Γ : Ctx) {R : Set} → Curried Γ R → Envᴸ Γ → R
apply ∅       r γ       = r
apply (Γ ▸ τ) f (γ , t) = apply Γ f γ t

-- The program `f` translates `e`, and chooses only below the supply it is given.
Translates : {Γ : Ctx} {τ : Ty} → Exp Γ τ → (Supply → Curried Γ (Lifted τ)) → Set
Translates {Γ} {τ} e f = (s : Supply) → Tr Γ τ e (apply Γ (f s)) (below s)

-- `TranslatesFor R f`: that for the declaration `f`, with the source term and the
-- program that the registry has for it.
macro
  TranslatesFor : Registry → Name → Term → TC ⊤
  TranslatesFor R f hole =
    check R >> (entryOf f (Registry.functions R) >>= λ where
      (fun-link _ fᴸ fᴱ _) →
        checkType (def (quote Translates) (vArg (def fᴱ []) ∷ vArg (def fᴸ []) ∷ [])) (agda-sort (lit zero)) >>= unify hole)

------------------------------------------------------------------------
-- Regions

private
  either : {A B C : Region} → A ⊆ C → B ⊆ C → A ∪ B ⊆ C
  either f g i (inl a) = f i a
  either f g i (inr b) = g i b

  empty : {A : Region} → nowhere ⊆ A
  empty i ()

  halves : (s : Supply) → below (left s) ∪ below (right s) ⊆ below s
  halves s = either (λ i → below-left s) (λ i → below-right s)

  itself : (s : Supply) → at s ⊆ below s
  itself s i refl = own s

  own-choice : (s : Supply) → at s ∪ (below (left s) ∪ below (right s)) ⊆ below s
  own-choice s = either (itself s) (halves s)

  not-left : (s : Supply) → Apart (at s) (below (left s))
  not-left s i refl = own-left s

  not-right : (s : Supply) → Apart (at s) (below (right s))
  not-right s i refl = own-right s

------------------------------------------------------------------------
-- The rules, with every subterm at its place

module _ {Γ : Ctx} (s : Supply) where

  var⁺ : ∀ {τ} (x : Var Γ τ) → Tr Γ τ (var x) (valueᴸ x) (below s)
  var⁺ x = inᵗ empty (varᵗ x λ _ → refl)

  zero⁺ : Tr Γ nat zeroᵉ (λ _ → zeroᴸ) (below s)
  zero⁺ = inᵗ empty (zeroᵗ λ _ → refl)

  fail⁺ : ∀ {τ f} → ((γ : Envᴸ Γ) → Fails τ (f γ)) → Tr Γ τ failᵉ f (below s)
  fail⁺ eq = inᵗ empty (failᵗ eq)

  suc⁺ : ∀ {e g} → Tr Γ nat e g (below (left s)) → Tr Γ nat (sucᵉ e) (λ γ → sucᴸ (g γ)) (below s)
  suc⁺ t = inᵗ (λ i → below-left s) (sucᵗ (λ _ → refl) t)

  pair⁺ : ∀ {a b g h} → Tr Γ nat a g (below (left s)) → Tr Γ nat b h (below (left (right s)))
        → Tr Γ (nat ⊗ nat) (pairᵉ a b) (λ γ → pairᴸ (g γ) (h γ)) (below s)
  pair⁺ t u = inᵗ (either (λ i → below-left s) (within (false ∷ true ∷ []) s)) (pairᵗ (λ _ → refl) t u (sides [] (false ∷ []) s))

  choice⁺ : ∀ {τ a b g h} → Tr Γ τ a g (below (left s)) → Tr Γ τ b h (below (right s))
          → Tr Γ τ (a ⁇ᵉ b) (λ γ → choiceOf τ (ident s) (g γ) (h γ)) (below s)
  choice⁺ t u = inᵗ (own-choice s) (choiceᵗ (ident s) (λ _ → refl) t u (not-left s) (not-right s))

  bind⁺ : ∀ {σ τ a b g h} → Tr Γ σ a g (below (left s)) → Tr (Γ ▸ σ) τ b h (below (right s))
        → Tr Γ τ (bindᵉ a b) (λ γ → h (γ , g γ)) (below s)
  bind⁺ t u = inᵗ (halves s) (bindᵗ (λ _ → refl) t u λ i a b → siblings s a b)

  -- The callee is at the left, and the arguments are at the right.
  call⁺ : ∀ {Φ τ c as gs h} → Tr* Γ Φ as gs (below (right s)) → Tr Φ τ c h (below (left s))
        → Tr Γ τ (call c as) (λ γ → h (gs γ)) (below s)
  call⁺ ts t = inᵗ (either (λ i → below-right s) (λ i → below-left s)) (callᵗ (λ _ → refl) ts t λ i a b → siblings s b a)

  -- The first argument is at the left, and the rest at the right.
  no-args⁺ : Tr* Γ ∅ ε (λ _ → tt) (below s)
  no-args⁺ = in* empty εᵗ

  one-arg⁺ : ∀ {σ a g} → Tr Γ σ a g (below (left s)) → Tr* Γ (∅ ▸ σ) (ε ▹ a) (λ γ → tt , g γ) (below s)
  one-arg⁺ t = in* (either empty (λ i → below-left s)) (_▹ᵗ_ {apart = λ i ()} εᵗ t)

  two-args⁺ : ∀ {σ τ a b g h} → Tr Γ σ a g (below (left s)) → Tr Γ τ b h (below (left (right s)))
            → Tr* Γ (∅ ▸ σ ▸ τ) (ε ▹ a ▹ b) (λ γ → (tt , g γ) , h γ) (below s)
  two-args⁺ t u = in* (either (either empty (λ i → below-left s)) (within (false ∷ true ∷ []) s))
    (_▹ᵗ_ {apart = λ { i (inl ()) ; i (inr a) b → sides [] (false ∷ []) s i a b }} (_▹ᵗ_ {apart = λ i ()} εᵗ t) u)

  -- Structural recursion on a variable, where `F` is the function. The next call is at the place `p` inside
  -- `s`, and what one step chooses, `steps`, has to be apart from it.
  rec⁺ : ∀ {τ z b} (F : Supply → Natᴸ → Envᴸ Γ → Lifted τ) {fz : Supply → Envᴸ Γ → Lifted τ}
           {fb : Supply → Envᴸ (Γ ▸ nat ▸ τ) → Lifted τ}
       → (x : Var Γ nat) (p : List Bool) (steps : Supply → Region) → Unfolds F (p ++_) fz fb
       → ((s : Supply) → Tr Γ τ z (fz s) (below s)) → ((s : Supply) → Tr (Γ ▸ nat ▸ τ) τ b (fb s) (steps s))
       → ((s : Supply) → steps s ⊆ below s) → ((s : Supply) → Apart (below (p ++ s)) (steps s))
       → Tr Γ τ (rec (var x) z b) (λ γ → F s (valueᴸ x γ) γ) (below s)
  rec⁺ F x p steps unfolds tz tb inside fresh = inᵗ (either empty λ i a → a)
    (recᵗ (p ++_) s (λ _ → refl) unfolds (varᵗ x λ _ → refl) tz tb
      record { zero-in = λ _ _ a → a ; step-in = inside ; next-in = λ s → within p s ; fresh = fresh } λ i ())
