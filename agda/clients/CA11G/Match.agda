{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA11G, part 1. What a generated match forces, and where the runtime's bind is
-- in it. A lifted function that matches on a number has no `>>=ᵀ` in its code: it
-- pushes itself into the choices of its argument. `match-is-bind` says that every
-- observer that asks for the result gets the same TREE as the one that first runs
-- `force` on the argument and then goes on with the arm that it selects.
--
-- `force` stops at the first constructor. Its value is what stands there, with the
-- predecessor still unevaluated. It isn't the generated observer `observeNat`, which
-- reads a number to its end.
module CA11G.Match where

open import Kics.Base
open import Kics.Bag
open import Kics.Runtime
open import Kics.Types
open import Meaning.Demand using (Ty; nat; _⊗_; Part; Val; Ctx; _▸_; Exp; rec; Yield; _⊢_⇓_; Env; zeroᵖ; sucᵖ; pairᵖ)
open import Meaning.Approximation using (Some)
open import Link.Read
open import Link.Translate
open import Link.Decided using (choices)
open import Link.Alike using (Kept; kept-first)

------------------------------------------------------------------------
-- The computation that a match forces

-- A number as far as its first constructor: zero, or the successor of something.
Head : Set
Head = Maybe Natᴸ

force : Natᴸ → Tree Head
force zeroᴸ           = ret nothing
force (sucᴸ n)        = ret (just n)
force (choiceᴺ i l r) = choice i (force l) (force r)
force failᴺ           = fail

two : {A B C : Set} (f : A → B → C) {a a′ : A} {b b′ : B} → a ≡ a′ → b ≡ b′ → f a b ≡ f a′ b′
two f refl refl = refl

-- `observeNat` is `force` again and again, as far as the number goes.
whole-rest : Head → Tree Nat
whole-rest nothing  = ret zero
whole-rest (just n) = observeNat n >>=ᵀ λ x → ret (suc x)

whole-number : (t : Natᴸ) → observeNat t ≡ (force t >>=ᵀ whole-rest)
whole-number zeroᴸ           = refl
whole-number (sucᴸ n)        = refl
whole-number (choiceᴺ i l r) = two (choice i) (whole-number l) (whole-number r)
whole-number failᴺ           = refl

------------------------------------------------------------------------
-- Observers that ask for a result: they meet a choice or a failure at its top

record Asks (τ : Ty) {V : Set} (O : Lifted τ → Tree V) : Set where
  field
    at-choice : (i : ID) (l r : Lifted τ) → O (choiceOf τ i l r) ≡ choice i (O l) (O r)
    at-fail   : (t : Lifted τ) → Fails τ t → O t ≡ fail

-- The generated observers do,
observe-asks : (τ : Ty) → Asks τ (observe τ)
observe-asks nat         = record { at-choice = λ _ _ _ → refl ; at-fail = λ t e → cong observeNat e }
observe-asks (nat ⊗ nat) = record { at-choice = λ _ _ _ → refl ; at-fail = λ t e → cong observePair e }
observe-asks (nat ⊗ (_ ⊗ _)) = record { at-choice = λ _ () ; at-fail = λ () }
observe-asks ((_ ⊗ _) ⊗ _)   = record { at-choice = λ _ () ; at-fail = λ () }

-- and every demand for some part. Who demands nothing doesn't: see `Cases`.
demand-asks : (τ : Ty) (p : Part τ) → Some τ p → Asks τ (λ t → demand τ t p)
demand-asks nat zeroᵖ    _ = record { at-choice = λ _ _ _ → refl ; at-fail = λ t e → cong (λ t → demandᴺ t zeroᵖ) e }
demand-asks nat (sucᵖ p) _ = record { at-choice = λ _ _ _ → refl ; at-fail = λ t e → cong (λ t → demandᴺ t (sucᵖ p)) e }
demand-asks (nat ⊗ nat) (pairᵖ p q) _ = record { at-choice = λ _ _ _ → refl ; at-fail = λ t e → cong (λ t → demandᴾ t (pairᵖ p q)) e }
demand-asks (nat ⊗ (_ ⊗ _)) p _ = record { at-choice = λ _ () ; at-fail = λ () }
demand-asks ((_ ⊗ _) ⊗ _)   p _ = record { at-choice = λ _ () ; at-fail = λ () }

------------------------------------------------------------------------
-- The link, for any function that unfolds as the generator's do

module _ {Γ : Ctx} {τ : Ty} {F : Supply → Natᴸ → Envᴸ Γ → Lifted τ} {next : Supply → Supply}
  {fz : Supply → Envᴸ Γ → Lifted τ} {fb : Supply → Envᴸ (Γ ▸ nat ▸ τ) → Lifted τ} where

  -- The arm that a head selects. That of a successor gets the predecessor, and the
  -- result for it, both unevaluated.
  selected : Supply → Envᴸ Γ → Head → Lifted τ
  selected s γ nothing  = fz s γ
  selected s γ (just n) = fb s ((γ , n) , F (next s) n γ)

  match-is-bind : Unfolds F next fz fb → {V : Set} {O : Lifted τ → Tree V} → Asks τ O
                → (s : Supply) (t : Natᴸ) (γ : Envᴸ Γ) → O (F s t γ) ≡ (force t >>=ᵀ λ h → O (selected s γ h))
  match-is-bind u {O = O} o s zeroᴸ           γ = cong O (Unfolds.at-zero u s γ)
  match-is-bind u {O = O} o s (sucᴸ n)        γ = cong O (Unfolds.at-suc u s n γ)
  match-is-bind u {O = O} o s (choiceᴺ i l r) γ = trans (cong O (Unfolds.at-choice u s i l r γ))
    (trans (Asks.at-choice o i _ _) (two (choice i) (match-is-bind u o s l γ) (match-is-bind u o s r γ)))
  match-is-bind u {O = O} o s failᴺ           γ = Asks.at-fail o _ (Unfolds.at-fail u s γ)

------------------------------------------------------------------------
-- Every certified match is one of these. `t` is the translation that names it, and
-- `Match t` takes from `t` the scrutinee, the arms and their own translations.

record Match {Γ : Ctx} {τ : Ty} (e : Exp Γ nat) (z : Exp Γ τ) (b : Exp (Γ ▸ nat ▸ τ) τ) (f : Envᴸ Γ → Lifted τ) : Set where
  field
    {F}         : Supply → Natᴸ → Envᴸ Γ → Lifted τ
    {next}      : Supply → Supply
    {fz}        : Supply → Envᴸ Γ → Lifted τ
    {fb}        : Supply → Envᴸ (Γ ▸ nat ▸ τ) → Lifted τ
    {A}         : Region
    {zeros}     : Supply → Region
    {steps}     : Supply → Region
    supply      : Supply
    scrutinee   : Envᴸ Γ → Natᴸ
    unfolds     : Unfolds F next fz fb
    calls       : (γ : Envᴸ Γ) → f γ ≡ F supply (scrutinee γ) γ
    scrutineeᵗ  : Tr Γ nat e scrutinee A
    zero-armᵗ   : (s : Supply) → Tr Γ τ z (fz s) (zeros s)
    suc-armᵗ    : (s : Supply) → Tr (Γ ▸ nat ▸ τ) τ b (fb s) (steps s)

  arm : Envᴸ Γ → Head → Lifted τ
  arm = selected {F = F} {next} {fz} {fb} supply

  link : {V : Set} {O : Lifted τ → Tree V} → Asks τ O → (γ : Envᴸ Γ) → O (f γ) ≡ (force (scrutinee γ) >>=ᵀ λ h → O (arm γ h))
  link {O = O} o γ = trans (cong O (calls γ)) (match-is-bind unfolds o supply (scrutinee γ) γ)

  -- The choices of the scrutinee's own source derivation are among those of the whole.
  Holds-first : {R : Region} → Tr Γ τ (rec e z b) f R → Set
  Holds-first t = {ρ : Env Γ} {y : Yield Γ τ} (d : ρ ⊢ rec e z b ⇓ y) (ω : Decisions) → Kept (choices t d) ω → Kept (choices scrutineeᵗ (fst (snd d))) ω

record Yes : Set where

-- What is known of a translation of `e`, when `e` is a match.
IfMatch : {Γ : Ctx} {τ : Ty} (e : Exp Γ τ) {f : Envᴸ Γ → Lifted τ} {R : Region} → Tr Γ τ e f R → Set
IfMatch (rec e z b) {f} t = Σ (Match e z b f) λ m → Match.Holds-first m t
IfMatch _           t     = Yes

private
  wider : {Γ : Ctx} {τ : Ty} (e : Exp Γ τ) {f : Envᴸ Γ → Lifted τ} {R S : Region} (g : R ⊆ S) (t : Tr Γ τ e f R) → IfMatch e t → IfMatch e (inᵗ g t)
  wider (rec e z b)      g t m = m
  wider (Exp.var _)      g t m = _
  wider Exp.zeroᵉ        g t m = _
  wider (Exp.sucᵉ _)     g t m = _
  wider (Exp.pairᵉ _ _)  g t m = _
  wider (_ Exp.⁇ᵉ _)     g t m = _
  wider Exp.failᵉ        g t m = _
  wider (Exp.bindᵉ _ _)  g t m = _
  wider (Exp.call _ _)   g t m = _

matched : {Γ : Ctx} {τ : Ty} {e : Exp Γ τ} {f : Envᴸ Γ → Lifted τ} {R : Region} (t : Tr Γ τ e f R) → IfMatch e t
matched (varᵗ _ _)          = _
matched (zeroᵗ _)           = _
matched (sucᵗ _ _)          = _
matched (failᵗ _)           = _
matched (pairᵗ _ _ _ _)     = _
matched (choiceᵗ _ _ _ _ _ _) = _
matched (bindᵗ _ _ _ _)     = _
matched (callᵗ _ _ _ _)     = _
matched (recᵗ {g = g} next s c u t tz tb _ _) =
  record { supply = s ; scrutinee = g ; unfolds = u ; calls = c ; scrutineeᵗ = t ; zero-armᵗ = tz ; suc-armᵗ = tb }
  , λ d ω → kept-first (choices t (fst (snd d))) _ ω
matched {e = e} (inᵗ g t)   = wider e g t (matched t)

match-of : {Γ : Ctx} {τ : Ty} {e : Exp Γ nat} {z : Exp Γ τ} {b : Exp (Γ ▸ nat ▸ τ) τ} {f : Envᴸ Γ → Lifted τ} {R : Region}
         → Tr Γ τ (rec e z b) f R → Match e z b f
match-of t = fst (matched t)
