{-# OPTIONS --safe --cubical-compatible #-}

-- A MINIATURE of the study's generator, as a pure function, so that a fault can be
-- put into it as a value. Like the real one it has a front end that prepares the
-- declaration, and two readers that take what it prepared: one gives the source term
-- and one the program. The theorem at the end is about any front end at all.
module CA12H.Mini where

open import Kics.Base
open import Kics.Runtime
open import Kics.Examples using (Natᴸ; zeroᴸ; sucᴸ; choiceᴺ; failᴺ; Pairᴸ; pairᴸ; _+ᴸ_; +ᴱ)
open import Link.Certify using ()
open import Link.Correct using (closed-correct)
open import Link.Places
open import Link.Read using (Lifted; Envᴸ; valueᴸ; choiceOf; observe)
open import Link.Statement using (Agrees)
open import Link.Translate using (Tr; below)
open import Meaning.Demand hiding (join; value)
open import Meaning.Unfold using (Renaming; renameVar; under)
open import Translated using (+ᵗ)

------------------------------------------------------------------------
-- Declarations without arguments: a draw between two terms, a shared binding, a sum
-- and a pair

data Text (Γ : Ctx) : Ty → Set where
  use  : ∀ {τ} → Var Γ τ → Text Γ τ
  num  : Nat → Text Γ nat
  pick : ∀ {τ} → Text Γ τ → Text Γ τ → Text Γ τ
  bind : ∀ {σ τ} → Text Γ σ → Text (Γ ▸ σ) τ → Text Γ τ
  add  : Text Γ nat → Text Γ nat → Text Γ nat
  two  : Text Γ nat → Text Γ nat → Text Γ (nat ⊗ nat)

------------------------------------------------------------------------
-- The two readers

numᴱ : {Γ : Ctx} → Nat → Exp Γ nat
numᴱ zero    = zeroᵉ
numᴱ (suc n) = sucᵉ (numᴱ n)

numᴸ : Nat → Natᴸ
numᴸ zero    = zeroᴸ
numᴸ (suc n) = sucᴸ (numᴸ n)

source : ∀ {Γ τ} → Text Γ τ → Exp Γ τ
source (use x)    = var x
source (num n)    = numᴱ n
source (pick a b) = source a ⁇ᵉ source b
source (bind a b) = bindᵉ (source a) (source b)
source (add a b)  = call +ᴱ (ε ▹ source a ▹ source b)
source (two a b)  = pairᵉ (source a) (source b)

-- The places in the supply are those of the real generator.
program : ∀ {Γ τ} → Text Γ τ → Supply → Envᴸ Γ → Lifted τ
program (use x)            s γ = valueᴸ x γ
program (num n)            s γ = numᴸ n
program (pick {τ} a b)     s γ = choiceOf τ (ident s) (program a (left s) γ) (program b (right s) γ)
program (bind a b)         s γ = program b (right s) (γ , program a (left s) γ)
program (add a b)          s γ = (left s +ᴸ program a (left (right s)) γ) (program b (left (right (right s))) γ)
program (two a b)          s γ = pairᴸ (program a (left s) γ) (program b (left (right s)) γ)

------------------------------------------------------------------------
-- The readers agree on every text

numᵗ : {Γ : Ctx} (n : Nat) (s : Supply) → Tr Γ nat (numᴱ n) (λ _ → numᴸ n) (below s)
numᵗ zero    s = zero⁺ s
numᵗ (suc n) s = suc⁺ s (numᵗ n (left s))

readers-agree : ∀ {Γ τ} (t : Text Γ τ) (s : Supply) → Tr Γ τ (source t) (program t s) (below s)
readers-agree (use x)    s = var⁺ s x
readers-agree (num n)    s = numᵗ n s
readers-agree (pick a b) s = choice⁺ s (readers-agree a (left s)) (readers-agree b (right s))
readers-agree (bind a b) s = bind⁺ s (readers-agree a (left s)) (readers-agree b (right s))
readers-agree (add a b)  s =
  call⁺ s (two-args⁺ (right s) (readers-agree a (left (right s))) (readers-agree b (left (right (right s))))) (+ᵗ (left s))
readers-agree (two a b)  s = pair⁺ s (readers-agree a (left s)) (readers-agree b (left (right s)))

------------------------------------------------------------------------
-- Front ends

Front : Set
Front = ∀ {Γ τ} → Text Γ τ → Text Γ τ

-- A use of the binder before the newest one reads the newest one instead.
nearer : ∀ {Γ τ} → Var Γ τ → Var Γ τ
nearer (there {σ = nat} (here {τ = nat})) = here
nearer x                                  = x

shifting : Front
shifting (use x)    = use (nearer x)
shifting (num n)    = num n
shifting (pick a b) = pick (shifting a) (shifting b)
shifting (bind a b) = bind (shifting a) (shifting b)
shifting (add a b)  = add (shifting a) (shifting b)
shifting (two a b)  = two (shifting a) (shifting b)

-- Each use of a binding becomes the bound term itself, so a draw of its own.
rename : ∀ {Γ Δ τ} → Renaming Γ Δ → Text Γ τ → Text Δ τ
rename r (use x)    = use (renameVar x r)
rename r (num n)    = num n
rename r (pick a b) = pick (rename r a) (rename r b)
rename r (bind a b) = bind (rename r a) (rename (under r) b)
rename r (add a b)  = add (rename r a) (rename r b)
rename r (two a b)  = two (rename r a) (rename r b)

Filling : Ctx → Ctx → Set
Filling ∅       Δ = ⊤
Filling (Γ ▸ τ) Δ = Filling Γ Δ × Text Δ τ

older : ∀ {Δ σ} (Γ : Ctx) → Filling Γ Δ → Filling Γ (Δ ▸ σ)
older ∅       f       = tt
older {Δ} (Γ ▸ τ) (f , t) = older Γ f , rename (weakening Δ) t
  where
  weaken′ : ∀ {Φ σ} (Γ : Ctx) → Renaming Γ Φ → Renaming Γ (Φ ▸ σ)
  weaken′ ∅       r       = tt
  weaken′ (Γ ▸ τ) (r , y) = weaken′ Γ r , there y
  weakening : ∀ {σ} (Γ : Ctx) → Renaming Γ (Γ ▸ σ)
  weakening ∅       = tt
  weakening (Γ ▸ τ) = weaken′ Γ (weakening Γ) , there here

same : (Γ : Ctx) → Filling Γ Γ
same ∅       = tt
same (Γ ▸ τ) = older Γ (same Γ) , use here

filled : ∀ {Γ Δ τ} → Var Γ τ → Filling Γ Δ → Text Δ τ
filled here      (f , t) = t
filled (there x) (f , _) = filled x f

fill : ∀ {Γ Δ τ} → Filling Γ Δ → Text Γ τ → Text Δ τ
fill f (use x)            = filled x f
fill f (num n)            = num n
fill f (pick a b)         = pick (fill f a) (fill f b)
fill {Γ} f (bind a b)     = bind (fill f a) (fill (older Γ f , use here) b)
fill f (add a b)          = add (fill f a) (fill f b)
fill f (two a b)          = two (fill f a) (fill f b)

freshening : Front
freshening (use x)        = use x
freshening (num n)        = num n
freshening (pick a b)     = pick (freshening a) (freshening b)
freshening {Γ} (bind a b) = fill (same Γ , freshening a) (freshening b)
freshening (add a b)      = add (freshening a) (freshening b)
freshening (two a b)      = two (freshening a) (freshening b)

honest : Front
honest t = t

------------------------------------------------------------------------
-- WHATEVER the front end does, the two outputs correspond, one derivation to one.
-- So no comparison of the outputs with one another can find a fault in it.

any-front : (front : Front) {τ : Ty} (t : Text ∅ τ)
          → Agrees (source (front t)) (λ s → program (front t) s tt) (observe τ)
any-front front t = closed-correct (λ s → program (front t) s tt) (readers-agree (front t) [])
