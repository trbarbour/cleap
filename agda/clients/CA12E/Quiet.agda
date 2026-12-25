{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA12E, the premise. A lifted function is QUIET if its translation has the empty
-- region: neither its body nor anything that it calls allocates a choice of its own. That
-- is a statement about a translation, so it can't be read off the body's syntax: a body
-- without `_⁇_` may call a function that chooses, and then there is no such translation
-- (CA12E.Meaning).
--
-- The rules below are those of Link.Places with `nowhere` in place of `below s`. A callee
-- must itself be quiet. Each still takes the place `s` of its subterm, although no region
-- depends on it: the generator hands a callee the supply that belongs to its place, and
-- the unfolding has to say which.
module CA12E.Quiet where

open import Kics.Base
open import Kics.Bag
open import Kics.Runtime
open import Kics.Supplies using (within)
open import Kics.Types
open import Kics.Lift using (_>>=_; _>>_; vArg)
open import Meaning.Demand hiding (join)
open import Link.Read
open import Link.Translate
open import Link.Certify using (Registry; fun-link; check)
open import Link.Statement using (entryOf)
open import Link.Places using (Curried; apply; Translates)
open import Agda.Builtin.Reflection using (Name; Term; TC; def; agda-sort; lit; checkType; unify)

Quiet : {Γ : Ctx} {τ : Ty} → Exp Γ τ → (Supply → Curried Γ (Lifted τ)) → Set
Quiet {Γ} {τ} e f = (s : Supply) → Tr Γ τ e (apply Γ (f s)) nowhere

-- `QuietFor R f`: that for the declaration `f`, with its source term and its program.
macro
  QuietFor : Registry → Name → Term → TC ⊤
  QuietFor R f hole =
    check R >> (entryOf f (Registry.functions R) >>= λ where
      (fun-link _ fᴸ fᴱ _) →
        checkType (def (quote Quiet) (vArg (def fᴱ []) ∷ vArg (def fᴸ []) ∷ [])) (agda-sort (lit zero)) >>= unify hole)

private
  void : {A : Region} → nowhere ⊆ A
  void i ()

  merged : nowhere ∪ nowhere ⊆ nowhere
  merged i (inl a) = a
  merged i (inr a) = a

  apart : {A : Region} → Apart nowhere A
  apart i ()

-- The weaker statement, which is what the library's certificates say.
loosen : {Γ : Ctx} {τ : Ty} {e : Exp Γ τ} {f : Supply → Curried Γ (Lifted τ)} → Quiet e f → Translates e f
loosen q s = inᵗ void (q s)

------------------------------------------------------------------------
-- Terms. There is no rule for `_⁇ᵉ_`.

module _ {Γ : Ctx} (s : Supply) where

  var° : ∀ {τ} (x : Var Γ τ) → Tr Γ τ (var x) (valueᴸ x) nowhere
  var° x = varᵗ x λ _ → refl

  zero° : Tr Γ nat zeroᵉ (λ _ → zeroᴸ) nowhere
  zero° = zeroᵗ λ _ → refl

  fail° : ∀ {τ f} → ((γ : Envᴸ Γ) → Fails τ (f γ)) → Tr Γ τ failᵉ f nowhere
  fail° = failᵗ

  suc° : ∀ {e g} → Tr Γ nat e g nowhere → Tr Γ nat (sucᵉ e) (λ γ → sucᴸ (g γ)) nowhere
  suc° = sucᵗ λ _ → refl

  pair° : ∀ {a b g h} → Tr Γ nat a g nowhere → Tr Γ nat b h nowhere → Tr Γ (nat ⊗ nat) (pairᵉ a b) (λ γ → pairᴸ (g γ) (h γ)) nowhere
  pair° t u = inᵗ merged (pairᵗ (λ _ → refl) t u apart)

  bind° : ∀ {σ τ a b g h} → Tr Γ σ a g nowhere → Tr (Γ ▸ σ) τ b h nowhere → Tr Γ τ (bindᵉ a b) (λ γ → h (γ , g γ)) nowhere
  bind° t u = inᵗ merged (bindᵗ (λ _ → refl) t u apart)

  call° : ∀ {Φ τ c as gs h} → Tr* Γ Φ as gs nowhere → Tr Φ τ c h nowhere → Tr Γ τ (call c as) (λ γ → h (gs γ)) nowhere
  call° ts t = inᵗ merged (callᵗ (λ _ → refl) ts t apart)

  no-args° : Tr* Γ ∅ ε (λ _ → tt) nowhere
  no-args° = εᵗ

  one-arg° : ∀ {σ a g} → Tr Γ σ a g nowhere → Tr* Γ (∅ ▸ σ) (ε ▹ a) (λ γ → tt , g γ) nowhere
  one-arg° t = in* merged (_▹ᵗ_ {apart = apart} εᵗ t)

  two-args° : ∀ {σ τ a b g h} → Tr Γ σ a g nowhere → Tr Γ τ b h nowhere → Tr* Γ (∅ ▸ σ ▸ τ) (ε ▹ a ▹ b) (λ γ → (tt , g γ) , h γ) nowhere
  two-args° t u = in* merged (_▹ᵗ_ {apart = apart} (one-arg° t) u)

------------------------------------------------------------------------
-- A match on a variable, whose step is quiet. `p` is the place of the recursive call
-- inside the supply of the caller; without such a call any place will do. The four
-- equations are how the generated function unfolds.

module _ {Γ : Ctx} {τ : Ty} {z : Exp Γ τ} {b : Exp (Γ ▸ nat ▸ τ) τ}
  (F : Supply → Natᴸ → Envᴸ Γ → Lifted τ) {fz : Supply → Envᴸ Γ → Lifted τ} {fb : Supply → Envᴸ (Γ ▸ nat ▸ τ) → Lifted τ}
  (x : Var Γ nat) (p : List Bool)
  (at-zero   : (s : Supply) (γ : Envᴸ Γ) → F s zeroᴸ γ ≡ fz s γ)
  (at-suc    : (s : Supply) (n : Natᴸ) (γ : Envᴸ Γ) → F s (sucᴸ n) γ ≡ fb s ((γ , n) , F (p ++ s) n γ))
  (at-choice : (s : Supply) (i : ID) (l r : Natᴸ) (γ : Envᴸ Γ) → F s (choiceᴺ i l r) γ ≡ choiceOf τ i (F s l γ) (F s r γ))
  (at-fail   : (s : Supply) (γ : Envᴸ Γ) → Fails τ (F s failᴺ γ)) where

  private
    unfolds : Unfolds F (p ++_) fz fb
    unfolds = record { at-zero = at-zero ; at-suc = at-suc ; at-choice = at-choice ; at-fail = at-fail }

  -- The arm for zero may choose, at its own place. It is reached once, so nothing has to
  -- be apart from it but the steps, and they have nothing.
  match⁺ : ((s : Supply) → Tr Γ τ z (fz s) (below s)) → ((s : Supply) → Tr (Γ ▸ nat ▸ τ) τ b (fb s) nowhere)
         → (s : Supply) → Tr Γ τ (rec (var x) z b) (λ γ → F s (valueᴸ x γ) γ) (below s)
  match⁺ tz tb s = inᵗ (λ { i (inl ()) ; i (inr a) → a })
    (recᵗ (p ++_) s (λ _ → refl) unfolds (varᵗ x λ _ → refl) tz tb
      record { zero-in = λ _ _ a → a ; step-in = λ _ → void ; next-in = λ s → within p s ; fresh = λ _ _ _ () } apart)

  -- If it is quiet as well, so is the function.
  match° : ((s : Supply) → Tr Γ τ z (fz s) nowhere) → ((s : Supply) → Tr (Γ ▸ nat ▸ τ) τ b (fb s) nowhere)
         → (s : Supply) → Tr Γ τ (rec (var x) z b) (λ γ → F s (valueᴸ x γ) γ) nowhere
  match° tz tb s = inᵗ merged
    (recᵗ (p ++_) s (λ _ → refl) unfolds (varᵗ x λ _ → refl) tz tb
      record { zero-in = λ _ _ a → a ; step-in = λ _ _ a → a ; next-in = λ _ _ a → a ; fresh = λ _ _ () } apart)
