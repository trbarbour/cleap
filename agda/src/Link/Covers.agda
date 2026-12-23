{-# OPTIONS --safe --cubical-compatible #-}

-- First half of the comparison under fixed decisions: what a derivation yields can
-- be read from the lifted computation.
module Link.Covers where

open import Kics.Base
open import Kics.Bag
open import Kics.Runtime
open import Kics.Supplies using (Below)
open import Kics.Types
open import Meaning.Demand hiding (join)
open import Meaning.Answers using (firstOr; secondOr; pred)
open import Meaning.Approximation
open import Meaning.Decisions
open import Meaning.Narrow using (atMostᴱ-trans; value-below)
open import Link.Read
open import Link.Follow
open import Link.Translate
open import Link.Decided
open import Link.Alike

------------------------------------------------------------------------
-- Under one `ω`, the lifted computation reads at least what a source derivation
-- yields, when its environment and its decisions are those of `ω`

ReadsAtLeast : {Γ : Ctx} {τ : Ty} → Decisions → (Envᴸ Γ → Lifted τ) → Envᴸ Γ → Part τ → Set
ReadsAtLeast {τ = τ} ω f γ p = AtMost τ p (read τ ω (f γ))

along-≡ : {τ : Ty} (ω : Decisions) (p : Part τ) {t u : Lifted τ} → t ≡ u → AtMost τ p (read τ ω u) → AtMost τ p (read τ ω t)
along-≡ {τ} ω p e = subst (λ t → AtMost τ p (read τ ω t)) (sym e)

chosen : {τ : Ty} (ω : Decisions) (i : ID) (l r : Lifted τ) (p : Part τ) (b : Bool) → decided i ω ≡ just b
       → AtMost τ p (read τ ω (pick (just b) l l r)) → AtMost τ p (read τ ω (choiceOf τ i l r))
chosen {τ} ω i l r p b e m = subst (AtMost τ p) (sym (read-choice τ ω i l r))
  (subst (λ m → AtMost τ p (pick m (nothingOf τ) (read τ ω l) (read τ ω r))) (sym e) (go b m))
  where
  go : (b : Bool) → AtMost τ p (read τ ω (pick (just b) l l r)) → AtMost τ p (pick (just b) (nothingOf τ) (read τ ω l) (read τ ω r))
  go false m = m
  go true  m = m

module _ {Γ : Ctx} {τ : Ty} (ω : Decisions) (γ : Envᴸ Γ) {Z : Yield Γ τ → Set} {S : Natᵖ → Part τ → Yield (Γ ▸ nat ▸ τ) τ → Set}
  {next : Supply → Supply} {F : Supply → Natᴸ → Envᴸ Γ → Lifted τ} {fz : Supply → Envᴸ Γ → Lifted τ} {fb : Supply → Envᴸ (Γ ▸ nat ▸ τ) → Lifted τ}
  (unfolds : Unfolds F next fz fb)
  {inZ : (s : Supply) {y : Yield Γ τ} → Z y → Decisions}
  {inS : (s : Supply) {n : Natᵖ} {r : Part τ} {y : Yield (Γ ▸ nat ▸ τ) τ} → S n r y → Decisions}
  (coverZ : (s : Supply) {y : Yield Γ τ} (d : Z y) → Kept (inZ s d) ω → AtMost τ (snd y) (read τ ω (fz s γ)))
  (coverS : (s : Supply) (n : Natᴸ) (u : Lifted τ) {m : Natᵖ} {r : Part τ} {y : Yield (Γ ▸ nat ▸ τ) τ} (d : S m r y)
          → m ⊑ᴺ readᴺ ω n → AtMost τ r (read τ ω u) → Kept (inS s d) ω → AtMost τ (snd y) (read τ ω (fb s ((γ , n) , u)))) where

  coversR  : (t : Natᴸ) (s : Supply) (m : Natᵖ) {y : RecYield Γ τ} (k : Recursion Γ τ Z S m y) → m ⊑ᴺ readᴺ ω t
           → Kept (choicesR next inZ inS m s k) ω → AtMost τ (snd (snd y)) (read τ ω (F s t γ))
  coversR? : (t : Natᴸ) (s : Supply) (m : Natᵖ) {y : RecYield Γ τ} (k : Recursion? Γ τ Z S m y) → m ⊑ᴺ readᴺ ω t
           → Kept (choicesR? next inZ inS m s k) ω → AtMost τ (snd (snd y)) (read τ ω (F s t γ))
  coversR? t s m (inl refl) b c = nothing-atMost τ _
  coversR? t s m (inr k)    b c = coversR t s m k b c
  coversR t                s ⊥ᵖ       () b c
  coversR zeroᴸ            s zeroᵖ    (_ , d , refl) b c = along-≡ ω _ (Unfolds.at-zero unfolds s γ) (coverZ s d c)
  coversR (sucᴸ n)         s (sucᵖ m) (_ , k , _ , d , _ , refl) b c = along-≡ ω _ (Unfolds.at-suc unfolds s n γ)
    (coverS s n (F (next s) n γ) d b (coversR? n (next s) m k b (kept-first (choicesR? next inZ inS m (next s) k) (inS s d) ω c))
      (kept-second (choicesR? next inZ inS m (next s) k) (inS s d) ω c))
  coversR zeroᴸ            s (sucᵖ m) k () c
  coversR (sucᴸ n)         s zeroᵖ    k () c
  coversR failᴺ            s zeroᵖ    k () c
  coversR failᴺ            s (sucᵖ m) k () c
  coversR (choiceᴺ i l r)  s m@zeroᵖ    k b c = along-≡ ω _ (Unfolds.at-choice unfolds s i l r γ) (go (decided i ω) refl b)
    where
    go : (d : Maybe Bool) → decided i ω ≡ d → m ⊑ᴺ pick d ⊥ᵖ (readᴺ ω l) (readᴺ ω r) → AtMost τ _ (read τ ω (choiceOf τ i (F s l γ) (F s r γ)))
    go nothing      e ()
    go (just false) e b = chosen {τ} ω i (F s l γ) (F s r γ) _ false e (coversR l s m k b c)
    go (just true)  e b = chosen {τ} ω i (F s l γ) (F s r γ) _ true e (coversR r s m k b c)
  coversR (choiceᴺ i l r)  s m@(sucᵖ _) k b c = along-≡ ω _ (Unfolds.at-choice unfolds s i l r γ) (go (decided i ω) refl b)
    where
    go : (d : Maybe Bool) → decided i ω ≡ d → m ⊑ᴺ pick d ⊥ᵖ (readᴺ ω l) (readᴺ ω r) → AtMost τ _ (read τ ω (choiceOf τ i (F s l γ) (F s r γ)))
    go nothing      e ()
    go (just false) e b = chosen {τ} ω i (F s l γ) (F s r γ) _ false e (coversR l s m k b c)
    go (just true)  e b = chosen {τ} ω i (F s l γ) (F s r γ) _ true e (coversR r s m k b c)

covers  : ∀ {Γ τ e f A} (t : Tr Γ τ e f A) (ω : Decisions) (γ : Envᴸ Γ) {ρ : Env Γ} {y : Yield Γ τ} (d : ρ ⊢ e ⇓ y)
        → AtMostᴱ Γ ρ (readᴱ Γ ω γ) → Kept (choices t d) ω → AtMost τ (snd y) (read τ ω (f γ))
covers? : ∀ {Γ τ e f A} (t : Tr Γ τ e f A) (ω : Decisions) (γ : Envᴸ Γ) {ρ : Env Γ} {y : Yield Γ τ} (d : ρ ⊢ e ⇓? y)
        → AtMostᴱ Γ ρ (readᴱ Γ ω γ) → Kept (choices? t d) ω → AtMost τ (snd y) (read τ ω (f γ))
covers* : ∀ {Γ Φ as gs A} (t : Tr* Γ Φ as gs A) (ω : Decisions) (γ : Envᴸ Γ) {ρ : Env Γ} {y : Env Γ × Env Φ} (d : ρ ⊢* as ⇓ y)
        → AtMostᴱ Γ ρ (readᴱ Γ ω γ) → Kept (choices* t d) ω → AtMostᴱ Φ (snd y) (readᴱ Φ ω (gs γ))

private
  value-atMost : ∀ {Γ τ} (x : Var Γ τ) (ρ θ : Env Γ) → AtMostᴱ Γ ρ θ → AtMost τ (value x ρ) (value x θ)
  value-atMost here      (ρ , p) (θ , q) (a , b) = b
  value-atMost (there x) (ρ , p) (θ , q) (a , b) = value-atMost x ρ θ a

covers {Γ} {τ} (varᵗ x e) ω γ {ρ} (p , m , refl) a k = along-≡ ω p (e γ) (subst (AtMost τ p) (sym (read-value x ω γ))
  (atMost-trans τ p (value x ρ) _ (snd (parts-to τ p (value x ρ) m)) (value-atMost x ρ (readᴱ Γ ω γ) a)))
covers (zeroᵗ e)  ω γ refl a k = along-≡ ω zeroᵖ (e γ) tt
covers (sucᵗ e t) ω γ ((_ , p) , d , refl) a k = along-≡ ω (sucᵖ p) (e γ) (covers? t ω γ d a k)
covers (failᵗ _)  ω γ () a k
covers (pairᵗ e t u _) ω γ ((_ , p) , d , (_ , q) , c , refl) a k = along-≡ ω (pairᵖ p q) (e γ)
  (covers? t ω γ d a (kept-first (choices? t d) (choices? u c) ω k) , covers? u ω γ c a (kept-second (choices? t d) (choices? u c) ω k))
covers (choiceᵗ i e t u _ _) ω γ {y = y} (inl d) a k = along-≡ ω (snd y) (e γ) (chosen ω i _ _ (snd y) false (k i false (inl refl)) (covers t ω γ d a (λ j b → k j b ∘ inr)))
covers (choiceᵗ i e t u _ _) ω γ {y = y} (inr d) a k = along-≡ ω (snd y) (e γ) (chosen ω i _ _ (snd y) true (k i true (inl refl)) (covers u ω γ d a (λ j b → k j b ∘ inr)))
covers (bindᵗ {g = g} e t u _) ω γ (_ , d , (_ , p) , c , _ , refl) a k = along-≡ ω p (e γ)
  (covers u ω (γ , g γ) c (a , covers? t ω γ d a (kept-first (choices? t d) (choices u c) ω k)) (kept-second (choices? t d) (choices u c) ω k))
covers (callᵗ {gs = gs} e ts u _) ω γ (_ , d , (_ , p) , c , _ , refl) a k = along-≡ ω p (e γ)
  (covers u ω (gs γ) c (covers* ts ω γ d a (kept-first (choices* ts d) (choices u c) ω k)) (kept-second (choices* ts d) (choices u c) ω k))
covers {Γ} {τ} (recᵗ {g = g} next s e unfolds t tz tb _ _) ω γ ((_ , m) , d , (_ , _ , p) , c , _ , refl) a k = along-≡ ω p (e γ)
  (coversR ω γ unfolds (λ s d → covers (tz s) ω γ d a) (λ s n u d b h → covers (tb s) ω ((γ , n) , u) d ((a , b) , h))
    (g γ) s m c (covers t ω γ d a (kept-first (choices t d) _ ω k)) (kept-second (choices t d) _ ω k))
covers (inᵗ _ t)  ω γ d a k = covers t ω γ d a k
covers? {τ = τ} {f = f} t ω γ (inl refl) a k = nothing-atMost τ (read τ ω (f γ))
covers? t ω γ (inr d) a k = covers t ω γ d a k
covers* εᵗ        ω γ d a k = tt
covers* (ts ▹ᵗ t) ω γ (_ , d , _ , c , refl) a k =
  covers* ts ω γ d a (kept-first (choices* ts d) (choices? t c) ω k) , covers? t ω γ c a (kept-second (choices* ts d) (choices? t c) ω k)
covers* (in* _ ts) ω γ d a k = covers* ts ω γ d a k
