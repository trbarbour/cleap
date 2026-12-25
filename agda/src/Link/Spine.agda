{-# OPTIONS --safe --cubical-compatible #-}

-- The arguments of a call, however many. Link.Places has a rule for none, for one and for
-- two. `Spine` is one inductive rule for all of them, in the order of the context: the first
-- argument is the outermost variable of the callee. (Step CA12F. Its cases and its faults are
-- in clients/CA12F.)
--
-- The generator hands the supply `s` of an argument list on from left to right. The first
-- argument chooses below `left s`, and the others get `right s`. So what is left after
-- `n` arguments is `left-after n s`, and the next one is at its left.
--
-- The rule says where an argument may make choices of ITS OWN. It says nothing about what an
-- argument reads: two of them may hold one choice of the caller's, through a variable, and
-- then they are not independent (`CA12F.Cases`, section 2).
module Link.Spine where

open import Kics.Base
open import Kics.Bag
open import Kics.Runtime
open import Kics.Supplies using (below-left; below-right; siblings)
open import Meaning.Demand hiding (join)
open import Link.Read
open import Link.Translate
open import Link.Places using (Curried; apply; Translates; call⁺)

------------------------------------------------------------------------
-- Places. They depend on how many arguments come before, and not on types.

-- What is left of the supply `s` after `n` arguments, and the place of the next one.
left-after : Nat → Supply → Supply
left-after zero    s = s
left-after (suc n) s = right (left-after n s)

place : Nat → Supply → Supply
place n s = left (left-after n s)

-- What the first `n` arguments may choose: a region for each, and nothing between them.
used : Nat → Supply → Region
used zero    s = nowhere
used (suc n) s = used n s ∪ below (place n s)

left-after-inside : (n : Nat) (s : Supply) → below (left-after n s) ⊆ below s
left-after-inside zero    s i b = b
left-after-inside (suc n) s i b = left-after-inside n s i (below-right (left-after n s) b)

place-inside : (n : Nat) (s : Supply) → below (place n s) ⊆ below s
place-inside n s i b = left-after-inside n s i (below-left (left-after n s) b)

used-inside : (n : Nat) (s : Supply) → used n s ⊆ below s
used-inside (suc n) s i (inl u) = used-inside n s i u
used-inside (suc n) s i (inr b) = place-inside n s i b

-- What the arguments so far may choose is apart from all that is left. This one induction
-- replaces a separate proof for each pair of places.
used-apart : (n : Nat) (s : Supply) → Apart (used n s) (below (left-after n s))
used-apart (suc n) s i (inl u) b = used-apart n s i u (below-right (left-after n s) b)
used-apart (suc n) s i (inr a) b = siblings (left-after n s) a b

next-apart : (n : Nat) (s : Supply) → Apart (used n s) (below (place n s))
next-apart n s i u b = used-apart n s i u (below-left (left-after n s) b)

------------------------------------------------------------------------
-- The separations, said of any two places

private
  Earlier : Nat → Nat → Set
  Earlier m zero    = ⊥
  Earlier m (suc n) = (m ≡ n) ⊎ Earlier m n

  suc-earlier : (m n : Nat) → Earlier m n → Earlier (suc m) (suc n)
  suc-earlier m (suc n) (inl e) = inl (cong suc e)
  suc-earlier m (suc n) (inr l) = inr (suc-earlier m n l)

  zero-earlier : (n : Nat) → Earlier zero (suc n)
  zero-earlier zero    = inl refl
  zero-earlier (suc n) = inr (zero-earlier n)

  one-earlier : (m n : Nat) → (m ≡ n → ⊥) → Earlier m n ⊎ Earlier n m
  one-earlier zero    zero    d = ⊥-elim (d refl)
  one-earlier zero    (suc n) d = inl (zero-earlier n)
  one-earlier (suc m) zero    d = inr (zero-earlier m)
  one-earlier (suc m) (suc n) d with one-earlier m n (λ e → d (cong suc e))
  ... | inl l = inl (suc-earlier m n l)
  ... | inr l = inr (suc-earlier n m l)

  earlier-used : (m n : Nat) (s : Supply) → Earlier m n → below (place m s) ⊆ used n s
  earlier-used m (suc n) s (inl refl) i b = inr b
  earlier-used m (suc n) s (inr l)    i b = inl (earlier-used m n s l i b)

-- Arguments at two different places never make the same choice of their own.
places-apart : (m n : Nat) → (m ≡ n → ⊥) → (s : Supply) → Apart (below (place m s)) (below (place n s))
places-apart m n d s i a b with one-earlier m n d
... | inl l = next-apart n s i (earlier-used m n s l i a) b
... | inr l = next-apart m s i (earlier-used n m s l i b) a

-- In a call at `s`, where the callee has `left s` and the arguments `right s`, no argument
-- makes a choice of the callee's.
callee-apart : (n : Nat) (s : Supply) → Apart (below (place n (right s))) (below (left s))
callee-apart n s i a b = siblings s b (place-inside n (right s) i a)

------------------------------------------------------------------------
-- The place of the argument that a variable of the callee stands for

size : Ctx → Nat
size ∅       = zero
size (Φ ▸ _) = suc (size Φ)

position : {Φ : Ctx} {σ : Ty} → Var Φ σ → Nat
position (here {Φ}) = size Φ
position (there x)  = position x

slot : {Φ : Ctx} {σ : Ty} → Var Φ σ → Supply → Supply
slot x = place (position x)

------------------------------------------------------------------------
-- The rule

infixl 5 _▹⁺_
data Spine (Γ : Ctx) (s : Supply) : (Φ : Ctx) → Args Γ Φ → (Envᴸ Γ → Envᴸ Φ) → Set where
  ε⁺   : Spine Γ s ∅ ε (λ _ → tt)
  _▹⁺_ : ∀ {Φ σ as a gs g} → Spine Γ s Φ as gs → Tr Γ σ a g (below (place (size Φ) s))
       → Spine Γ s (Φ ▸ σ) (as ▹ a) (λ γ → gs γ , g γ)

spine-used : ∀ {Γ s Φ as gs} → Spine Γ s Φ as gs → Tr* Γ Φ as gs (used (size Φ) s)
spine-used ε⁺ = εᵗ
spine-used {s = s} (_▹⁺_ {Φ = Φ} ts t) = _▹ᵗ_ {apart = next-apart (size Φ) s} (spine-used ts) t

spine : ∀ {Γ s Φ as gs} → Spine Γ s Φ as gs → Tr* Γ Φ as gs (below s)
spine {s = s} {Φ} ts = in* (used-inside (size Φ) s) (spine-used ts)

-- A call of a function with any number of arguments. `f` is the callee as it is generated,
-- which takes them one by one.
call-of : ∀ {Γ Φ τ c as gs} {f : Supply → Curried Φ (Lifted τ)} (s : Supply) → Spine Γ (right s) Φ as gs → Translates c f
        → Tr Γ τ (call c as) (λ γ → apply Φ (f (left s)) (gs γ)) (below s)
call-of s ts t = call⁺ s (spine ts) (t (left s))

------------------------------------------------------------------------
-- The order. The variable `x` of the callee stands for the source argument at `x`, for the
-- lifted argument at `x`, and these two correspond, with choices below the slot of `x`.

-- The arguments, and their translations, as one tuple for each context. A variable can be
-- looked up in these without matching on two indexed families at once.
Listed : Ctx → Ctx → Set
Listed Γ ∅       = ⊤
Listed Γ (Φ ▸ σ) = Listed Γ Φ × Exp Γ σ

listed : ∀ {Γ Φ} → Args Γ Φ → Listed Γ Φ
listed ε        = tt
listed (as ▹ a) = listed as , a

argument : {Γ Φ : Ctx} {σ : Ty} → Var Φ σ → Listed Γ Φ → Exp Γ σ
argument here      (_ , a)  = a
argument (there x) (as , _) = argument x as

private
  Placed : (Γ : Ctx) (s : Supply) (Φ : Ctx) → Listed Γ Φ → (Envᴸ Γ → Envᴸ Φ) → Set
  Placed Γ s ∅       as       gs = ⊤
  Placed Γ s (Φ ▸ σ) (as , a) gs = Placed Γ s Φ as (λ γ → fst (gs γ)) × Tr Γ σ a (λ γ → snd (gs γ)) (below (place (size Φ) s))

  placed : ∀ {Γ s Φ as gs} → Spine Γ s Φ as gs → Placed Γ s Φ (listed as) gs
  placed ε⁺        = tt
  placed (ts ▹⁺ t) = placed ts , t

  look : ∀ {Γ s Φ σ} (x : Var Φ σ) (as : Listed Γ Φ) (gs : Envᴸ Γ → Envᴸ Φ) → Placed Γ s Φ as gs
       → Tr Γ σ (argument x as) (λ γ → valueᴸ x (gs γ)) (below (slot x s))
  look here      as gs (_ , t)  = t
  look (there x) as gs (ts , _) = look x (fst as) (λ γ → fst (gs γ)) ts

at-slot : ∀ {Γ s Φ as gs σ} → Spine Γ s Φ as gs → (x : Var Φ σ) → Tr Γ σ (argument x (listed as)) (λ γ → valueᴸ x (gs γ)) (below (slot x s))
at-slot {as = as} {gs} ts x = look x (listed as) gs (placed ts)

------------------------------------------------------------------------
-- The rules of Link.Places are the first three cases, at the same places and with the same types

module _ {Γ : Ctx} (s : Supply) where
  none-of : Tr* Γ ∅ ε (λ _ → tt) (below s)
  none-of = spine ε⁺

  one-of : ∀ {σ a g} → Tr Γ σ a g (below (left s)) → Tr* Γ (∅ ▸ σ) (ε ▹ a) (λ γ → tt , g γ) (below s)
  one-of t = spine (ε⁺ ▹⁺ t)

  two-of : ∀ {σ τ a b g h} → Tr Γ σ a g (below (left s)) → Tr Γ τ b h (below (left (right s)))
         → Tr* Γ (∅ ▸ σ ▸ τ) (ε ▹ a ▹ b) (λ γ → (tt , g γ) , h γ) (below s)
  two-of t u = spine (ε⁺ ▹⁺ t ▹⁺ u)
