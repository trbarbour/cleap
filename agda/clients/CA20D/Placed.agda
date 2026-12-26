{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA20D, what a held item says is true. Follow its position from the root of the plan: one
-- arrives at the plan and the decisions that it keeps. And its prefix has spent the fuel of the
-- run to the last unit: the way there, and the paid part of a block.
module CA20D.Placed where

open import Kics.Base
open import Kics.Bag using (sym ; trans ; cong ; subst)
open import Kics.Runtime
open import CA14C.Program
open import CA18D.Word using (need ; sameID-self)
open import CA19B.Plan
open import CA20D.Account

private variable
  A : Set

------------------------------------------------------------------------
-- Walking from the root: the units on the way, the decisions at its end, and the plan there

Arrival : Set → Set
Arrival A = Maybe (Nat × (Decisions × Plan A))

one-more-unit : Arrival A → Arrival A
one-more-unit nothing        = nothing
one-more-unit (just (t , e)) = just (suc t , e)

side : Bool → Plan A → Plan A → Plan A
side false p q = p
side true  p q = q

-- The route names the key of each split too, and another key leads nowhere.
if-key : Bool → Arrival A → Arrival A
if-key true  a = a
if-key false a = nothing

walk  : Decisions → Plan A → Route → Arrival A
walkC : Maybe Bool → Decisions → ID → Bool → Plan A → Route → Arrival A
walk δ p                 []            = just (zero , δ , p)
walk δ (block n ks gs g) (_ ∷ _)       = nothing
walk δ (split i p q)     ((j , b) ∷ r) = if-key (sameID j i) (walkC (decided i δ) δ i b (side b p q) r)
walkC (just false) δ i false p r = walk δ p r
walkC (just false) δ i true  p r = nothing
walkC (just true)  δ i false p r = nothing
walkC (just true)  δ i true  p r = walk δ p r
walkC nothing      δ i b     p r = one-more-unit (walk ((i , b) ∷ δ) p r)

-- What is still to pay at the place where the item waits. An unopened split owes its first unit.
Spent : Nat → Nat → Decisions → Work A → Set
Spent f t δ (unsplit i p q)    = t ≡ f
Spent f t δ (part n ks gs g m) = t + need n δ ks ≡ f + suc m

Placed : Decisions → Plan A → Nat → Held A → Set
Placed δ₀ p₀ f h = Σ Nat λ t → (walk δ₀ p₀ (position h) ≡ just (t , decisions h , plan-of (work h))) × Spent f t (decisions h) (work h)

Each-placed : Decisions → Plan A → Nat → Account A → Set
Each-placed δ₀ p₀ f []            = ⊤
Each-placed δ₀ p₀ f (have _ ∷ is) = Each-placed δ₀ p₀ f is
Each-placed δ₀ p₀ f (wait h ∷ is) = Placed δ₀ p₀ f h × Each-placed δ₀ p₀ f is

------------------------------------------------------------------------
-- One step more

private
  after : Arrival A → (ID × Bool) → Arrival A
  after nothing            x = nothing
  after (just (t , δ , p)) x = plus t (walk δ p (x ∷ []))
    where
    plus : Nat → Arrival _ → Arrival _
    plus zero    a = a
    plus (suc t) a = one-more-unit (plus t a)

  after-unit : (a : Arrival A) (x : ID × Bool) → one-more-unit (after a x) ≡ after (one-more-unit a) x
  after-unit nothing  x = refl
  after-unit (just _) x = refl

  after-key : (s : Bool) {a a′ : Arrival A} (x : ID × Bool) → a ≡ after a′ x → if-key s a ≡ after (if-key s a′) x
  after-key true  x e = e
  after-key false x e = refl

  own-key : (i : ID) (a : Arrival A) → if-key (sameID i i) a ≡ a
  own-key i a = cong (λ s → if-key s a) (sameID-self i)

  step-on  : (δ : Decisions) (p : Plan A) (π : Route) (x : ID × Bool) → walk δ p (π ▹ x) ≡ after (walk δ p π) x
  step-onC : (m : Maybe Bool) (δ : Decisions) (i : ID) (b : Bool) (p : Plan A) (π : Route) (x : ID × Bool) → walkC m δ i b p (π ▹ x) ≡ after (walkC m δ i b p π) x
  step-on δ p                 []            x = refl
  step-on δ (block n ks gs g) (_ ∷ π)       x = refl
  step-on δ (split i p q)     ((j , b) ∷ π) x = after-key (sameID j i) x (step-onC (decided i δ) δ i b (side b p q) π x)
  step-onC (just false) δ i false p π x = step-on δ p π x
  step-onC (just false) δ i true  p π x = refl
  step-onC (just true)  δ i false p π x = refl
  step-onC (just true)  δ i true  p π x = step-on δ p π x
  step-onC nothing      δ i b     p π x = trans (cong one-more-unit (step-on ((i , b) ∷ δ) p π x)) (after-unit (walk ((i , b) ∷ δ) p π) x)

  -- Along a decided bit, and along an open one
  follow : (t : Nat) (δ : Decisions) (i : ID) (b : Bool) (p q : Plan A) → decided i δ ≡ just b → after (just (t , δ , split i p q)) (i , b) ≡ just (t , δ , side b p q)
  follow zero    δ i false p q u = trans (own-key i _) (cong (λ m → walkC m δ i false p []) u)
  follow zero    δ i true  p q u = trans (own-key i _) (cong (λ m → walkC m δ i true q []) u)
  follow (suc t) δ i b     p q u = cong one-more-unit (follow t δ i b p q u)
  pay-one : (t : Nat) (δ : Decisions) (i : ID) (b : Bool) (p q : Plan A) → decided i δ ≡ nothing → after (just (t , δ , split i p q)) (i , b) ≡ just (suc t , (i , b) ∷ δ , side b p q)
  pay-one zero    δ i b p q u = trans (own-key i _) (cong (λ m → walkC m δ i b (side b p q) []) u)
  pay-one (suc t) δ i b p q u = cong one-more-unit (pay-one t δ i b p q u)

  +-suc : (m n : Nat) → m + suc n ≡ suc (m + n)
  +-suc zero    n = refl
  +-suc (suc m) n = cong suc (+-suc m n)
  +-zero : (m : Nat) → m + zero ≡ m
  +-zero zero    = refl
  +-zero (suc m) = cong suc (+-zero m)
  +-assoc : (a b c : Nat) → (a + b) + c ≡ a + (b + c)
  +-assoc zero    b c = refl
  +-assoc (suc a) b c = cong suc (+-assoc a b c)

  Owes : Nat → Nat → Maybe Nat → Set
  Owes price f nothing  = ⊤
  Owes price f (just m) = price ≡ f + suc m
  owes : (price f : Nat) → Owes price f (left-to-pay price f)
  owes zero        f       = tt
  owes (suc price) zero    = refl
  owes (suc price) (suc f) = one-each (left-to-pay price f) (owes price f)
    where
    one-each : (o : Maybe Nat) → Owes price f o → Owes (suc price) (suc f) o
    one-each nothing  _ = tt
    one-each (just _) e = cong suc e

  each-++ : (δ₀ : Decisions) (p₀ : Plan A) (f : Nat) (is js : Account A) → Each-placed δ₀ p₀ f is → Each-placed δ₀ p₀ f js → Each-placed δ₀ p₀ f (is ++ js)
  each-++ δ₀ p₀ f []            js a       b = b
  each-++ δ₀ p₀ f (have _ ∷ is) js a       b = each-++ δ₀ p₀ f is js a b
  each-++ δ₀ p₀ f (wait _ ∷ is) js (h , a) b = h , each-++ δ₀ p₀ f is js a b

------------------------------------------------------------------------
-- Every held item of a run is placed

module _ {A : Set} (δ₀ : Decisions) (p₀ : Plan A) (F : Nat) where

  from-here : (p : Plan A) (f t : Nat) (δ : Decisions) (π : Route) → walk δ₀ p₀ π ≡ just (t , δ , p) → t + f ≡ F → Each-placed δ₀ p₀ F (account f δ π p)
  from-here (block n ks gs g) f t δ π w e = go (left-to-pay (need n δ ks) f) refl
    where
    go : (m : Maybe Nat) → left-to-pay (need n δ ks) f ≡ m → Each-placed δ₀ p₀ F (settle m δ π n ks gs g)
    go nothing  o = tt
    go (just m) o = (t , w , trans (cong (t +_) (subst (Owes (need n δ ks) f) o (owes _ f))) (trans (sym (+-assoc t f (suc m))) (cong (_+ suc m) e))) , tt
  from-here (split i p q) f t δ π w e = go (decided i δ) refl f e
    where
    there : {a : Arrival A} (x : ID × Bool) → after (just (t , δ , split i p q)) x ≡ a → walk δ₀ p₀ (π ▹ x) ≡ a
    there x v = trans (step-on δ₀ p₀ π x) (trans (cong (λ a → after a x) w) v)
    go : (m : Maybe Bool) → decided i δ ≡ m → (f : Nat) → t + f ≡ F → Each-placed δ₀ p₀ F (accountC m f δ π i p q)
    go (just false) u f       e = from-here p f t δ _ (there _ (follow t δ i false p q u)) e
    go (just true)  u f       e = from-here q f t δ _ (there _ (follow t δ i true p q u)) e
    go nothing      u zero    e = (t , w , trans (sym (+-zero t)) e) , tt
    go nothing      u (suc f) e = each-++ δ₀ p₀ F (account f _ _ p) _
      (from-here p f (suc t) _ _ (there _ (pay-one t δ i false p q u)) (trans (sym (+-suc t f)) e))
      (from-here q f (suc t) _ _ (there _ (pay-one t δ i true p q u)) (trans (sym (+-suc t f)) e))

placed : (p : Plan A) (f : Nat) (δ : Decisions) → Each-placed δ p f (account f δ [] p)
placed p f δ = from-here δ p f p f zero δ [] refl refl
