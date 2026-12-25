{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA13G, part 7. The first observation that doesn't fit, and what it takes.
-- `Observation` names ONE part for each answer. "Is there a zero among the first two?"
-- has an answer that is reached with two different parts. The repair is to sum over
-- the parts: an observer that reports the route it took fits again, and forgetting the
-- route is a sum over routes. The interface itself doesn't change.
module CA13G.Boundary where

open import Kics.Base
open import Kics.Bag
open import Kics.Runtime
open import Kics.Types
open import Meaning.Demand using (Natᵖ; ⊥ᵖ; zeroᵖ; sucᵖ; wholeᴺ)
open import Link.Follow using (nothing≢just; false≢true)
open import CA10G.Sequence using (then≅)
open import CA13G.Source
open import CA13G.Same
open import CA13G.Observe
open import CA13G.Correspond

------------------------------------------------------------------------
-- 1. The observer, by the route that it takes

-- `bound`: it has read as many as it may. `over`: the list ended. `found`: a zero.
-- `past x r`: the head is `suc x`, and then `r`. How much is read depends on what is
-- read. Routes are bounded, by their type.
data Step (A : Set) : Set where
  over found : Step A
  past      : Nat → A → Step A

Route : Nat → Set
Route zero    = ⊤
Route (suc n) = Step (Route n)

routeᵖ : (n : Nat) → Route n → Listᵖ
routeᵖ zero    _          = hole
routeᵖ (suc n) over        = nilᵖ
routeᵖ (suc n) found      = consᵖ zeroᵖ hole
routeᵖ (suc n) (past x r) = consᵖ (wholeᴺ (suc x)) (routeᵖ n r)

verdict : (n : Nat) → Route n → Bool
verdict zero    _          = false
verdict (suc n) over        = false
verdict (suc n) found      = true
verdict (suc n) (past _ r) = verdict n r

on-head : {n : Nat} → Tree (Route n) → Nat → Tree (Route (suc n))
on-head rest zero    = ret found
on-head rest (suc x) = rest >>=ᵀ λ r → ret (past x r)

routeᴸ : (n : Nat) → Listᴸ → Tree (Route n)
routeᴸ zero    _               = ret tt
routeᴸ (suc n) nilᴸ            = ret over
routeᴸ (suc n) (consᴸ h t)     = observeNat h >>=ᵀ on-head (routeᴸ n t)
routeᴸ (suc n) (choiceᴸ i l r) = choice i (routeᴸ (suc n) l) (routeᴸ (suc n) r)
routeᴸ (suc n) failᴸ           = fail

-- Is there a zero among the first `n`?
zeroAmong : (n : Nat) → Listᴸ → Tree Bool
zeroAmong n t = mapᵀ (verdict n) (routeᴸ n t)

------------------------------------------------------------------------
-- 2. No single part will do for its answer `true`

private
  L₀ L₁ L₂ : Listᴸ
  L₀ = consᴸ zeroᴸ failᴸ                       -- a zero, and nothing behind it can be read
  L₁ = consᴸ (sucᴸ zeroᴸ) (consᴸ zeroᴸ failᴸ)  -- the zero is the second
  L₂ = consᴸ (sucᴸ zeroᴸ) nilᴸ                 -- no zero

  common-part : (p : Listᵖ) → Derivation [] (demandᴸ L₀ p) tt → Derivation [] (demandᴸ L₁ p) tt → Derivation [] (demandᴸ L₂ p) tt
  common-part hole                a b = refl
  common-part (consᵖ ⊥ᵖ    hole)  a b = refl

not-one-part : (O : Observation Bool) → ((t : Listᴸ) → look O t ≡ zeroAmong 2 t) → ⊥
not-one-part O same-as = false≢true (reached (subst (λ u → Derivation [] u true) (same-as L₂)
  (from (ways (meets O L₂ true [])) (common-part (needs O true) (needed L₀ refl) (needed L₁ refl)))))
  where
  needed : (t : Listᴸ) → Derivation [] (zeroAmong 2 t) true → Derivation [] (demandᴸ t (needs O true)) tt
  needed t d = to (ways (meets O t true [])) (subst (λ u → Derivation [] u true) (sym (same-as t)) d)
  reached : Derivation [] (zeroAmong 2 L₂) true → false ≡ true
  reached d = d

------------------------------------------------------------------------
-- 3. The route has one

private
  steps : {A : Set} → Discrete A → Discrete (Step A)
  steps d over        over        = yes refl
  steps d over        found      = no λ e → subst (λ { over → ⊤ ; _ → ⊥ }) e tt
  steps d over        (past _ _) = no λ e → subst (λ { over → ⊤ ; _ → ⊥ }) e tt
  steps d found      over        = no λ e → subst (λ { found → ⊤ ; _ → ⊥ }) e tt
  steps d found      found      = yes refl
  steps d found      (past _ _) = no λ e → subst (λ { found → ⊤ ; _ → ⊥ }) e tt
  steps d (past _ _) over        = no λ e → subst (λ { (past _ _) → ⊤ ; _ → ⊥ }) e tt
  steps d (past _ _) found      = no λ e → subst (λ { (past _ _) → ⊤ ; _ → ⊥ }) e tt
  steps d (past x r) (past y s) with x ≟ y | d r s
  ... | yes p | yes q = yes (put p q)
    where
    put : x ≡ y → r ≡ s → past x r ≡ past y s
    put refl refl = refl
  ... | no n  | _     = no λ e → n (cong (λ { (past z _) → z ; _ → x }) e)
  ... | yes _ | no n  = no λ e → n (cong (λ { (past _ z) → z ; _ → r }) e)

  routes : (n : Nat) → Discrete (Route n)
  routes zero    = tts
  routes (suc n) = steps (routes n)

  end-apart : {A : Set} {x : Nat} {r : A} → over ≡ past x r → ⊥
  end-apart e = subst (λ { over → ⊤ ; _ → ⊥ }) e tt
  found-apart : {A : Set} {x : Nat} {r : A} → found ≡ past x r → ⊥
  found-apart e = subst (λ { found → ⊤ ; _ → ⊥ }) e tt
  end-found : {A : Set} → _≡_ {A = Step A} over found → ⊥
  end-found e = subst (λ { over → ⊤ ; _ → ⊥ }) e tt

  route-meets : (n : Nat) (t : Listᴸ) (r : Route n) (δ : Decisions) → δ ⊢ (routeᴸ n t , r) ≋ (demandᴸ t (routeᵖ n r) , tt)
  route-meets zero    t               r          δ = same-refl
  route-meets (suc n) nilᴸ            over        δ = same-ret (yes-yes (routes (suc n)) tts)
  route-meets (suc n) nilᴸ            found      δ = same-none end-found (λ ())
  route-meets (suc n) nilᴸ            (past _ _) δ = same-none end-apart (λ ())
  route-meets (suc n) (consᴸ h t)     over        δ = same-none (then-none δ (observeNat h) _ λ
    { δ zero e → end-found (sym e) ; δ (suc x) → then-none δ (routeᴸ n t) _ λ _ _ e → end-apart (sym e) }) (λ ())
  route-meets (suc n) (consᴸ h t)     found      δ = same-then _≟_ {k = on-head (routeᴸ n t)} {m = ret tt} (whole-number h zero)
    (λ { δ zero _ → refl ; δ (suc x) d → ⊥-elim (then-none δ (routeᴸ n t) _ (λ _ _ e → found-apart (sym e)) d) })
    (λ δ → same-ret (yes-yes (routes (suc n)) tts)) δ
  route-meets (suc n) (consᴸ h t)     (past x r) δ = same-then _≟_ {k = on-head (routeᴸ n t)} (whole-number h (suc x))
    (λ { δ zero e → ⊥-elim (found-apart e) ; δ (suc y) d → same-head y δ d })
    (same-map {f = past x} (routes n) (routes (suc n)) (λ _ → cong λ { (past _ z) → z ; _ → r }) (route-meets n t r)) δ
    where
    same-head : (y : Nat) (δ : Decisions) → Derivation δ (routeᴸ n t >>=ᵀ λ r → ret (past y r)) (past x r) → suc y ≡ suc x
    same-head y δ d with y ≟ x
    ... | yes e = cong suc e
    ... | no m  = ⊥-elim (then-none δ (routeᴸ n t) _ (λ _ _ e → m (cong (λ { (past z _) → z ; _ → y }) e)) d)
  route-meets (suc n) (choiceᴸ i l r) over        δ = same-choice (route-meets (suc n) l over) (route-meets (suc n) r over) δ
  route-meets (suc n) (choiceᴸ i l r) found      δ = same-choice (route-meets (suc n) l found) (route-meets (suc n) r found) δ
  route-meets (suc n) (choiceᴸ i l r) (past x s) δ = same-choice (route-meets (suc n) l (past x s)) (route-meets (suc n) r (past x s)) δ
  route-meets (suc n) failᴸ           over        δ = same-none (λ ()) (λ ())
  route-meets (suc n) failᴸ           found      δ = same-none (λ ()) (λ ())
  route-meets (suc n) failᴸ           (past _ _) δ = same-none (λ ()) (λ ())

route-of : (n : Nat) → Observation (Route n)
route-of n = record { look = routeᴸ n ; needs = routeᵖ n ; equals = routes n ; meets = route-meets n }

------------------------------------------------------------------------
-- 4. What it costs: a sum over the answers that are told apart no longer

-- For any observation and any function of its answer, from any decisions.
forgetting : {R V : Set} (O : Observation R) (f : R → V) (t : Listᴸ) (v : V) (δ : Decisions)
           → Derivation δ (mapᵀ f (look O t)) v ≅ Σ R λ r → Derivation δ (demandᴸ t (needs O r)) tt × (f r ≡ v)
forgetting O f t v δ = then≅ δ (look O t) _ ∘≅ Σ≅ λ r → ×≅ (ways (meets O t r δ)) id≅

-- For a source list: an answer comes in the ways of all routes to it, together.
zeroAmong≅ : (n : Nat) (e : Lst) (b : Bool) → Derivation [] (zeroAmong n (listᴸ [] e)) b ≅ Σ (Route n) λ r → (e ⇓ˡ routeᵖ n r) × (verdict n r ≡ b)
zeroAmong≅ n e b = then≅ [] (routeᴸ n (listᴸ [] e)) _ ∘≅ Σ≅ λ r → ×≅ (Program.ways≅ (route-of n) e r) id≅
