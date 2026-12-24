{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA12E, what a quiet certificate says about the running program, and that it isn't
-- to be had where a callee chooses. The first is for every declaration, every argument and
-- every caller.
module CA12E.Meaning where

open import Kics.Base
open import Kics.Bag
open import Kics.Runtime
open import Kics.Types
open import Meaning.Demand hiding (join)
open import Meaning.Approximation using (Some)
open import Meaning.Decisions hiding (Quiet)
open import Link.Read
open import Link.Follow
open import Link.Translate
open import Link.Decided
open import Link.Correct
open import Kics.Examples using (otherᴸ; otherᴱ)
open import CA12E.Quiet
open import CA12E.Programs

private
  no-member : {A : Set} (xs : List A) → ((x : A) → x ∈ xs → ⊥) → xs ≡ []
  no-member []       f = refl
  no-member (x ∷ xs) f = ⊥-elim (f x (inl refl))

module _ {Γ : Ctx} {τ : Ty} {e : Exp Γ τ} {f : Envᴸ Γ → Lifted τ} (q : Tr Γ τ e f nowhere) where

  -- No derivation of the source is given a choice.
  labels-nothing : {ρ : Env Γ} {y : Yield Γ τ} (d : ρ ⊢ e ⇓ y) → choices q d ≡ []
  labels-nothing d = no-member (choices q d) λ { (i , b) m → within-region q d i b m }

  -- A caller, in any state `δ` and with any values `γ`, that demands a part `p` of the
  -- result finds every choice as it was, but for those that `γ` holds.
  decides-nothing : (δ : Decisions) (γ : Envᴸ Γ) (p : Part τ) (asked : Some τ p) (a : Derivation δ (demand τ (f γ) p) tt)
                    (i : ID) → (Insideᴱ Γ i γ → ⊥) → decided i (final δ (demand τ (f γ) p) a) ≡ decided i δ
  decides-nothing δ γ p asked a i outside =
    let Δ , r , _ = to (open-correct q δ γ (λ _ ()) (λ _ _ ()) p asked) a in
    trans (open-elsewhere q δ γ (λ _ ()) (λ _ _ ()) p asked a i λ ())
      (final-outside δ (demandᴱ Γ γ Δ) r i λ o → outside (env-holds Γ i γ Δ o))

------------------------------------------------------------------------
-- `other` has no choice in its text. It calls `coin`, and draws one where its argument
-- holds nothing. So it has no quiet certificate, whatever rules might be added.

private
  choice-left : (i : ID) → nothing ≡ decided i ((i , false) ∷ []) → ⊥
  choice-left i e = nothing≢just (trans e (decided-here i false []))

other-not-quiet : Quiet otherᴱ otherᴸ → ⊥
other-not-quiet q = choice-left (false ∷ [])
  (sym (decides-nothing (q []) [] (tt , zeroᴸ) zeroᵖ tt (inl refl) (false ∷ []) λ { (inl ()) ; (inr ()) }))

-- The same goes for a step that calls it: this is the step of `throughOther`, at a place
-- `s` that is empty, for a predecessor and a result that hold no choice. Its text has none.
step : Exp (∅ ▸ nat ▸ nat) nat
step = sucᵉ (call otherᴱ (ε ▹ var here))

stepᴸ : Supply → Envᴸ (∅ ▸ nat ▸ nat) → Natᴸ
stepᴸ s (_ , r) = sucᴸ (otherᴸ (left (left s)) r)

-- It is the generated step ...
is-the-step : (s : Supply) (n : Natᴸ) → throughOtherᴸ s (sucᴸ n) ≡ stepᴸ s ((tt , n) , throughOtherᴸ (left (left (right (left s)))) n)
is-the-step s n = refl

step-not-quiet : ((s : Supply) → Tr (∅ ▸ nat ▸ nat) nat step (stepᴸ s) nowhere) → ⊥
step-not-quiet q = choice-left (false ∷ false ∷ false ∷ [])
  (sym (decides-nothing (q []) [] ((tt , zeroᴸ) , zeroᴸ) (sucᵖ zeroᵖ) tt (inl refl) (false ∷ false ∷ false ∷ []) λ { (inl (inl ())) ; (inl (inr ())) ; (inr ()) }))

-- ... and the whole function isn't quiet either.
throughOther-not-quiet : Quiet throughOtherᴱ throughOtherᴸ → ⊥
throughOther-not-quiet q = choice-left (false ∷ false ∷ false ∷ [])
  (sym (decides-nothing (q []) [] (tt , sucᴸ zeroᴸ) (sucᵖ zeroᵖ) tt (inl refl) (false ∷ false ∷ false ∷ []) λ { (inl ()) ; (inr ()) }))
