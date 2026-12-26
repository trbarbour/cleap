{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA26M, the criterion. `forecast` goes through the bindings and calls of a program to its
-- pair and says whether the first field draws first what one variable holds, and only then on its
-- own. If so, CA24N's records in scope are no more than the ways through that variable's draws,
-- whatever the program is that translates the term, for all fuel and all decisions of the caller.
module CA26M.Forecast where

open import Kics.Base
open import Kics.Bag using (sym ; trans ; cong ; subst)
open import Kics.Runtime
open import Kics.Supplies using (_occurs-in_)
open import Kics.Types
open import Meaning.Demand hiding (join)
open import Link.Read
open import Link.Translate
open import CA21N.Origin
open import CA21N.Split using (observed-key)
open import CA26M.Count
open import CA26M.Order

data Forecast : Set where
  shared-first : Forecast   -- the draws of one variable, then others that the second field can't read
  shared-only  : Forecast   -- the draws of one variable, and no others
  unknown      : Forecast   -- the criterion doesn't say

------------------------------------------------------------------------
-- The source side

-- At the pair each variable that holds nothing but choices leads itself. Of keys that a variable
-- holds, nothing is known any more.
outside : Whose → Whose
outside none = none
outside _    = any

if-flat : {X : Set} → Bool → X → Maybe X
if-flat true  x = just x
if-flat false x = nothing

entered : {W : Ctx} (Γ : Ctx) → (Var Γ nat → Var W nat) → Shapes ∅ Γ → Shapes W Γ
entered ∅             ρ ss                    = tt
entered (Γ ▸ nat)     ρ (ss , shape w f _) = entered Γ (λ x → ρ (there x)) ss , shape (outside w) f (if-flat f (ρ here))
entered (Γ ▸ (_ ⊗ _)) ρ (ss , shape w f _) = entered Γ (λ x → ρ (there x)) ss , shape (outside w) f nothing

of-leader : {X : Set} → Maybe X → Bool → Forecast
of-leader (just _) true  = shared-first
of-leader (just _) false = shared-only
of-leader nothing  _     = unknown

leader-at : ∀ {Γ τ} → Exp Γ τ → Shapes ∅ Γ → Maybe (Var Γ nat)
leader-at {Γ} a ss = leader-of a (entered Γ (λ x → x) ss)

forecast : ∀ {Γ τ} → Exp Γ τ → Shapes ∅ Γ → Forecast
forecast (pairᵉ a b) ss = of-leader (leader-at a ss) (loud a)
forecast (bindᵉ a b) ss = forecast b (ss , shape-of a ss)
forecast (call c as) ss = forecast c (shapes-of as ss)
forecast (var x)     ss = unknown
forecast zeroᵉ       ss = unknown
forecast (sucᵉ e)    ss = unknown
forecast (a ⁇ᵉ b)    ss = unknown
forecast failᵉ       ss = unknown
forecast (rec e z b) ss = unknown

-- What a caller says who gives numbers without choices
all-still : (W Γ : Ctx) → Shapes W Γ
all-still W ∅       = tt
all-still W (Γ ▸ τ) = all-still W Γ , still

------------------------------------------------------------------------
-- What the criterion says about the value

record Foreseen (t : Pairᴸ) : Set where
  field
    field₁ field₂ draw : Natᴸ
    is-pair : t ≡ pairᴸ field₁ field₂
    is-flat : Flat draw
    is-led  : Led (λ i → insideᴺ i field₂ → ⊥) (tops draw) field₁

private
  Held : (Γ : Ctx) → Envᴸ Γ → ID → Set
  Held ∅       γ       i = ⊥
  Held (Γ ▸ τ) (γ , t) i = Held Γ γ i ⊎ Inside τ i t

  Outside : (Γ : Ctx) → Envᴸ Γ → Region → Set
  Outside Γ γ A = (i : ID) → Held Γ γ i → A ∋ i → ⊥

  held : (Γ : Ctx) (fs : Flags Γ) (γ : Envᴸ Γ) {i : ID} → Used Γ fs γ i → Held Γ γ i
  held (Γ ▸ τ) (fs , b) (γ , t) (inl u)       = inl (held Γ fs γ u)
  held (Γ ▸ τ) (fs , b) (γ , t) (inr (_ , o)) = inr o

  -- Of the bindings and calls outside, only the shapes are wanted, not the regions.
  All : ID → Set
  All _ = ⊤

module Outer = Means {∅} tt All

private
  module _ {W : Ctx} (ω : Envᴸ W) (Q : ID → Set) where
    open Means ω Q

    outside-in : (w : Whose) {i : ID} → Outer.In w i → In (outside w) i
    outside-in none ()
    outside-in own  o = tt
    outside-in any  o = tt

    -- A flat value begins with its own choices.
    leads-itself : (f : Bool) (x : Var W nat) (t : Natᴸ) → valueᴸ x ω ≡ t → (f ≡ true → Flat t) → LedBy nat (if-flat f x) t
    leads-itself true  x t e fl = subst (λ v → Led Q (tops v) t × Flat v) (sym e) (flat-led Q t (fl refl) , fl refl)
    leads-itself false x t e fl = tt

    entered-good : {Γ : Ctx} (ρ : Var Γ nat → Var W nat) (ss : Shapes ∅ Γ) (γ : Envᴸ Γ) → ((x : Var Γ nat) → valueᴸ (ρ x) ω ≡ valueᴸ x γ)
                 → Outer.Goods Γ ss γ → Goods Γ (entered Γ ρ ss) γ
    entered-good {∅}           ρ ss                   γ       same gs       = tt
    entered-good {Γ ▸ nat}     ρ (ss , shape w f _) (γ , t) same (gs , g) = entered-good (λ x → ρ (there x)) ss γ (λ x → same (there x)) gs ,
      good (λ i o → outside-in w (Outer.Good.keys-in g i o)) (Outer.Good.is-flat g) (leads-itself f (ρ here) t (same here) (Outer.Good.is-flat g))
    entered-good {Γ ▸ (_ ⊗ _)} ρ (ss , shape w f _) (γ , t) same (gs , g) = entered-good (λ x → ρ (there x)) ss γ (λ x → same (there x)) gs ,
      good (λ i o → outside-in w (Outer.Good.keys-in g i o)) (Outer.Good.is-flat g) tt

-- At a pair, with the variable that leads
module _ {Γ : Ctx} {a b : Exp Γ nat} {g h : Envᴸ Γ → Natᴸ} {A B : Region} (t : Tr Γ nat a g A) (u : Tr Γ nat b h B) (apart : Apart A B)
  (ss : Shapes ∅ Γ) (γ : Envᴸ Γ) (gs : Outer.Goods Γ ss γ) (alone : Outside Γ γ A) where

  private
    Q : ID → Set
    Q i = insideᴺ i (h γ) → ⊥

    not-second : (i : ID) → A ∋ i → Q i
    not-second i x o = go (origin u γ i o)
      where
      go : Origin (loud b) B Γ (uses b) γ i → ⊥
      go (inl (_ , y)) = apart i x y
      go (inr v)       = alone i (held Γ (uses b) γ v) x

    good-γ : Means.Goods γ Q Γ (entered Γ (λ x → x) ss) γ
    good-γ = entered-good γ Q (λ x → x) ss γ (λ x → refl) gs

  led-by : (x : Var Γ nat) → leader-at a ss ≡ just x → Led Q (tops (valueᴸ x γ)) (g γ) × Flat (valueᴸ x γ)
  led-by x e = subst (λ m → Means.LedBy γ Q nat m (g γ)) e (Means.leads γ Q t not-second (entered Γ (λ x → x) ss) γ good-γ)

  foreseen-at : (x : Var Γ nat) → leader-at a ss ≡ just x → Foreseen (pairᴸ (g γ) (h γ))
  foreseen-at x e = record { field₁ = g γ ; field₂ = h γ ; draw = valueᴸ x γ ; is-pair = refl ; is-flat = snd (led-by x e) ; is-led = fst (led-by x e) }

------------------------------------------------------------------------
-- The whole program

Says : Forecast → Set
Says shared-first = ⊤
Says shared-only  = ⊤
Says unknown      = ⊥

ForeseenAt : (τ : Ty) → Lifted τ → Set
ForeseenAt nat             t = ⊥
ForeseenAt (nat ⊗ nat)     t = Foreseen t
ForeseenAt (nat ⊗ (_ ⊗ _)) t = ⊥
ForeseenAt ((_ ⊗ _) ⊗ _)   t = ⊥

private
  everywhere : {A : Region} → Outer.Inner A
  everywhere i a = tt

  held-value : ∀ {Γ τ} (e : Exp Γ τ) {f A} → Tr Γ τ e f A → (γ : Envᴸ Γ) (i : ID) → Inside τ i (f γ) → (A ∋ i) ⊎ Held Γ γ i
  held-value {Γ} e t γ i o = go (origin t γ i o)
    where
    go : Origin (loud e) _ Γ (uses e) γ i → _
    go (inl (_ , a)) = inl a
    go (inr u)       = inr (held Γ (uses e) γ u)

  held-args : ∀ {Γ Φ as gs A} → Tr* Γ Φ as gs A → (γ : Envᴸ Γ) (i : ID) → Held Φ (gs γ) i → (A ∋ i) ⊎ Held Γ γ i
  held-args εᵗ γ i ()
  held-args (ts ▹ᵗ t) γ i (inl o) = go (held-args ts γ i o)
    where
    go : _ ⊎ _ → _
    go (inl a) = inl (inl a)
    go (inr x) = inr x
  held-args (_▹ᵗ_ {a = e} ts t) γ i (inr o) = go (held-value e t γ i o)
    where
    go : _ ⊎ _ → _
    go (inl a) = inl (inr a)
    go (inr x) = inr x
  held-args (in* f ts) γ i o = go (held-args ts γ i o)
    where
    go : _ ⊎ _ → _
    go (inl a) = inl (f i a)
    go (inr x) = inr x

foreseen : ∀ {Γ τ e f A} → Tr Γ τ e f A → (ss : Shapes ∅ Γ) (γ : Envᴸ Γ) → Outer.Goods Γ ss γ → Outside Γ γ A → Says (forecast e ss) → ForeseenAt τ (f γ)
foreseen (pairᵗ {a = a} {g = g} {h} eq t u apart) ss γ gs alone says = subst Foreseen (sym (eq γ)) (go (leader-at a ss) refl says)
  where
  go : (m : Maybe _) → leader-at a ss ≡ m → Says (of-leader m (loud a)) → Foreseen (pairᴸ (g γ) (h γ))
  go (just x) e _ = foreseen-at t u apart ss γ gs (λ i o a → alone i o (inl a)) x e
  go nothing  e ()
foreseen {Γ} (bindᵗ {τ = τ} {a = a} {g = g} eq t u apart) ss γ gs alone says = subst (ForeseenAt τ) (sym (eq γ))
  (foreseen u (ss , shape-of a ss) (γ , g γ) (gs , Outer.means t everywhere ss γ gs) away says)
  where
  away : (i : ID) → Held Γ γ i ⊎ Inside _ i (g γ) → _ → ⊥
  away i (inl o) y = alone i o (inr y)
  away i (inr o) y = go (held-value a t γ i o)
    where
    go : _ ⊎ _ → ⊥
    go (inl x) = apart i x y
    go (inr x) = alone i x (inr y)
foreseen (callᵗ {τ = τ} {as = as} {gs = hs} eq ts t apart) ss γ gs alone says = subst (ForeseenAt τ) (sym (eq γ))
  (foreseen t (shapes-of as ss) (hs γ) (Outer.means* ts everywhere ss γ gs) away says)
  where
  away : (i : ID) → Held _ (hs γ) i → _ → ⊥
  away i o y = go (held-args ts γ i o)
    where
    go : _ ⊎ _ → ⊥
    go (inl x) = apart i x y
    go (inr x) = alone i x (inr y)
foreseen (inᵗ f t) ss γ gs alone says = foreseen t ss γ gs (λ i o a → alone i o (f i a)) says
foreseen (varᵗ x eq) ss γ gs alone ()
foreseen (zeroᵗ eq) ss γ gs alone ()
foreseen (sucᵗ eq t) ss γ gs alone ()
foreseen (failᵗ eq) ss γ gs alone ()
foreseen (choiceᵗ i eq t u _ _) ss γ gs alone ()
foreseen (recᵗ next s eq un t tz tb st _) ss γ gs alone ()

------------------------------------------------------------------------
-- And about the records

-- No more keys may be noted down than the second field holds.
Tight : (ID → Bool) → Natᴸ → Set
Tight noted t = (i : ID) → noted i ≡ true → insideᴺ i t

led-over : (noted : ID → Bool) (second : Natᴸ) → Tight noted second → {s : Tree ⊤} {t : Natᴸ} → Led (λ i → insideᴺ i second → ⊥) s t → Over noted s (observeNat t)
led-over noted second tight (then {t} no) = below λ i o → absent (noted i) (tight i) (no i (observed-key i t o))
  where
  absent : (c : Bool) {X : Set} → (c ≡ true → X) → (X → ⊥) → c ≡ false
  absent true  f n = ⊥-elim (n (f refl))
  absent false f n = refl
led-over noted second tight (first p q) = branch (led-over noted second tight p) (led-over noted second tight q)
led-over noted second tight failed      = nothing-there

module _ {t : Pairᴸ} (f : Foreseen t) (noted : ID → Bool) (tight : Tight noted (Foreseen.field₂ f)) (n : Nat) (δ : Decisions) where
  open Foreseen f

  -- At most one record for each way through the shared draws
  foreseen-records : records noted n δ (observeNat field₁) ≤ successes n δ (tops draw)
  foreseen-records = few-records noted n δ (led-over noted field₂ tight is-led)

  -- So more successes than such ways mean that a record serves twice.
  foreseen-reuse : suc (successes n δ (tops draw)) ≤ successes n δ (observeNat field₁) → suc (records noted n δ (observeNat field₁)) ≤ successes n δ (observeNat field₁)
  foreseen-reuse = reused noted n δ (led-over noted field₂ tight is-led)
