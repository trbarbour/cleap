{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA27B, chains of independent `upTo` draws: draws whose arguments have no choice, and
-- then one test. The longest way refuses every value but the last, and it asks for every
-- key of the sum. So the conditions of `Right` hold for all bounds, targets and sums.
module CA27B.Chains where

open import Kics.Base
open import Kics.Bag using (sym; trans; subst)
open import Kics.Runtime hiding (run; Verdict)
open import Kics.Types
open import Kics.Examples using (upToᴸ)
open import Link.Places using (Curried; apply)
open import Link.Read using (Envᴸ; valueᴸ)
open import Meaning.Demand using (Ctx; ∅; _▸_; Var; here; there; nat; _⊗_; Exp)
open import Search.Programs using (numᴸ)
open import CA15E.Prune using () renaming (it-is to told-is)
open import CA15E.Sound using (Each)
open import CA18B.Hints
open import CA18B.Justified using (Known-key; Coveredᴺ)
open import CA19F.Package using (Offer; Package; checked; ordinary; tree; route; route-for)
import CA19F.Package as Draws
open import CA19F.Queries using (change-offer; wider-offer)
open import CA19F.Program
open import CA20F.Enough using (InItem; support-reads)
open import CA20F.Judge using (it-is; unknown; Why)
open import CA20F.Support using (support)
open import CA20F.Use using (all-draws; the-sum's)
import CA20F.Use as Short
open import CA22L.Cost using (price)
open import CA27B.Numbers
open import CA27B.Path
open import CA27B.Right

private variable
  Γ : Ctx

------------------------------------------------------------------------
-- 1. What the generator makes of such a draw

data Drawn-number (a : Natᴸ) : Set where
  a-numeral : (n : Nat) → a ≡ numᴸ n → Drawn-number a
  an-upTo   : (s : Supply) (n : Nat) → a ≡ upToᴸ s (numᴸ n) → Drawn-number a

Drawn-all : (Γ : Ctx) → Envᴸ Γ → Set
Drawn-all ∅             γ       = ⊤
Drawn-all (Γ ▸ nat)     (γ , a) = Drawn-all Γ γ × Drawn-number a
Drawn-all (Γ ▸ (_ ⊗ _)) (γ , _) = Drawn-all Γ γ

-- A program all of whose draws are such, at its place and with its arguments
Chain : Program Γ → Supply → Envᴸ Γ → Set
Chain (draw {Φ} _ f as P) s γ = let a = apply Φ (f (left (left s))) (run-args as (right (left s)) γ) in Drawn-number a × Chain P (right s) (γ , a)
Chain (test _ _ _)        s γ = ⊤

drawn-at-test : (P : Program Γ) (s : Supply) (γ : Envᴸ Γ) → Drawn-all Γ γ → Chain P s γ → let p = at-test P s γ in Drawn-all (Point.scope p) (Point.numbers p)
drawn-at-test (draw _ _ _ P) s γ d (a , c) = drawn-at-test P (right s) _ (d , a) c
drawn-at-test (test _ _ _)   s γ d _       = d

------------------------------------------------------------------------
-- 2. The path

private
  value-drawn : (γ : Envᴸ Γ) → Drawn-all Γ γ → (x : Var Γ nat) → Drawn-number (valueᴸ x γ)
  value-drawn γ       (_ , d) here                  = d
  value-drawn (γ , _) (d , _) (there {σ = nat} x)   = value-drawn γ d x
  value-drawn (γ , _) d       (there {σ = _ ⊗ _} x) = value-drawn γ d x

-- No draw was decided for a value.
Unstopped-all : Decisions → Point → Set
Unstopped-all δ P = (x : Var (Point.scope P) nat) → Unstopped δ (valueᴸ x (Point.numbers P))

goes-through : (δ : Decisions) (P : Point) → Drawn-all (Point.scope P) (Point.numbers P) → Unstopped-all δ P → Through δ (go-on δ) P
goes-through δ P d u = each (items (Point.sum P))
  where
  number : (a : Natᴸ) → Drawn-number a → Unstopped δ a → Along δ (go-on δ) a
  number .(numᴸ n)          (a-numeral n refl) u = numeral-along δ (go-on δ) n
  number .(upToᴸ s (numᴸ n)) (an-upTo s n refl) u = upTo-goes-on δ n s u
  each : (us : List (Item (Point.scope P))) → Each (Along-item δ (go-on δ) (Point.numbers P)) us
  each []          = tt
  each (unit ∷ us) = tt , each us
  each (at x ∷ us) = number (valueᴸ x (Point.numbers P)) (value-drawn (Point.numbers P) d x) (u x) , each us

-- Before the search nothing is decided.
chain-through : (P : Program Γ) (s : Supply) (γ : Envᴸ Γ) → Drawn-all Γ γ → Chain P s γ → (t : Maybe Nat) → Through-route (route-for t (at-test P s γ))
chain-through P s γ d c nothing  = tt
chain-through P s γ d c (just t) = go-on [] , goes-through [] (at-test P s γ) (drawn-at-test P s γ d c) λ _ _ _ ()

-- After some decisions, none of them for a value, a search that ends has paid for the keys
-- of the sum that are still open. Where a draw was decided for a value, the keys behind it
-- are open and no path asks for them, so they have to be taken off (`Controls.stopped`).
after-decisions : (t : Nat) (P : Point) (m : Nat) (δ : Decisions) → Drawn-all (Point.scope P) (Point.numbers P) → Unstopped-all δ P
                → Exhausted (status (search m δ (guard-at t P))) → price (support P) δ ≤ m
after-decisions t P m δ d u = sum-paid t P m δ (go-on δ) (go-on-agrees δ) (goes-through δ P d u)

------------------------------------------------------------------------
-- 3. When the sum has the keys of all draws: each variable with keys comes in it.

Among : Var Γ nat → List (Item Γ) → Set
Among x []          = ⊥
Among x (unit ∷ us) = Among x us
Among x (at y ∷ us) = (x ≡ y) ⊎ Among x us

-- A variable that the sum doesn't have is a numeral.
Uses-all : (Γ : Ctx) → Envᴸ Γ → ((x : Var Γ nat) → Set) → Set
Uses-all ∅             γ       in-sum = ⊤
Uses-all (Γ ▸ nat)     (γ , a) in-sum = Uses-all Γ γ (λ x → in-sum (there x)) × ((Σ Nat λ n → a ≡ numᴸ n) ⊎ in-sum here)
Uses-all (Γ ▸ (_ ⊗ _)) (γ , _) in-sum = Uses-all Γ γ (λ x → in-sum (there x))

private
  uses : (γ : Envᴸ Γ) (in-sum : Var Γ nat → Set) → Uses-all Γ γ in-sum → (x : Var Γ nat) → (Σ Nat λ n → valueᴸ x γ ≡ numᴸ n) ⊎ in-sum x
  uses γ       in-sum (_ , u) here                  = u
  uses (γ , _) in-sum (u , _) (there {σ = nat} x)   = uses γ (λ x → in-sum (there x)) u x
  uses (γ , _) in-sum u       (there {σ = _ ⊗ _} x) = uses γ (λ x → in-sum (there x)) u x

  covered-known : (ks : List ID) (a : Natᴸ) → Coveredᴺ ks a → (i : ID) → Known-key (keysᴺ a) i → Known-key ks i
  covered-known ks zeroᴸ           c i (() , _)
  covered-known ks (sucᴸ a)        c i k = covered-known ks a c i k
  covered-known ks failᴺ           c i (() , _)
  covered-known ks (choiceᴺ j l r) ((x , p) , _)  i (inl _ , q) = x , trans p q
  covered-known ks (choiceᴺ j l r) (_ , cl , cr) i (inr x , q) = in-either (keysᴺ l) (covered-known ks l cl i) (x , q)
    where
    in-either : (js : List ID) → (Known-key js i → Known-key ks i) → Known-key (js ++ keysᴺ r) i → Known-key ks i
    in-either []       f k           = covered-known ks r cr i k
    in-either (_ ∷ js) f (inl _ , p) = f (inl tt , p)
    in-either (_ ∷ js) f (inr y , p) = in-either js (λ { (y , p) → f (inr y , p) }) (y , p)

  of-a-variable : (Γ : Ctx) (γ : Envᴸ Γ) (i : ID) → Known-key (keysᴱ Γ γ) i → Σ (Var Γ nat) λ x → Known-key (keysᴺ (valueᴸ x γ)) i
  of-a-variable ∅             γ       i (() , _)
  of-a-variable (Γ ▸ (_ ⊗ _)) (γ , _) i k = let x , q = of-a-variable Γ γ i k in there x , q
  of-a-variable (Γ ▸ nat)     (γ , a) i k = by (keysᴱ Γ γ) (of-a-variable Γ γ i) k
    where
    by : (js : List ID) → (Known-key js i → Σ (Var Γ nat) λ x → Known-key (keysᴺ (valueᴸ x γ)) i) → Known-key (js ++ keysᴺ a) i → Σ (Var (Γ ▸ nat) nat) λ x → Known-key (keysᴺ (valueᴸ x (γ , a))) i
    by []       f k           = here , k
    by (_ ∷ js) f (inl _ , p) = let x , q = f (inl tt , p) in there x , q
    by (_ ∷ js) f (inr y , p) = by js (λ { (y , p) → f (inr y , p) }) (y , p)

  its-item : (ks : List ID) (γ : Envᴸ Γ) (x : Var Γ nat) (us : List (Item Γ)) → Each (InItem ks γ) us → Among x us → Coveredᴺ ks (valueᴸ x γ)
  its-item ks γ x []          h       ()
  its-item ks γ x (unit ∷ us) (_ , h) m = its-item ks γ x us h m
  its-item ks γ x (at y ∷ us) (c , h) m = by m
    where
    by : (x ≡ y) ⊎ Among x us → Coveredᴺ ks (valueᴸ x γ)
    by (inl e) = subst (λ y → Coveredᴺ ks (valueᴸ y γ)) (sym e) c
    by (inr m) = its-item ks γ x us h m

all-used : (P : Point) → Uses-all (Point.scope P) (Point.numbers P) (λ x → Among x (items (Point.sum P))) → All-used P
all-used P u i k = let x , q = of-a-variable (Point.scope P) γ i k in by x q (uses γ (λ x → Among x (items (Point.sum P))) u x)
  where
  γ = Point.numbers P
  by : (x : Var (Point.scope P) nat) → Known-key (keysᴺ (valueᴸ x γ)) i → (Σ Nat λ n → valueᴸ x γ ≡ numᴸ n) ⊎ Among x (items (Point.sum P)) → Known-key (support P) i
  by x q (inl (n , e)) = ⊥-elim (numeral-keyless n i (subst (λ a → Known-key (keysᴺ a) i) e q))
  by x q (inr m)       = covered-known (support P) (valueᴸ x γ) (its-item (support P) γ x (items (Point.sum P)) (support-reads P) m) i q

------------------------------------------------------------------------
-- 4. Offers. An ordinary search always knows its status.

module _ {Δ : Ctx} {e : Exp Δ (nat ⊗ nat)} {f : Supply → Curried Δ Pairᴸ} where

  Chain-offer Uses-offer : Offer e f → Supply → Envᴸ Δ → Set
  Chain-offer (checked p)  s γ = Chain (Package.program p) s γ
  Chain-offer (ordinary _) s γ = ⊤
  Uses-offer (checked p)  s γ = let p = at-test (Package.program p) s γ in Uses-all (Point.scope p) (Point.numbers p) (λ x → Among x (items (Point.sum p)))
  Uses-offer (ordinary _) s γ = ⊤

  offer-through : (o : Offer e f) (s : Supply) (γ : Envᴸ Δ) → Drawn-all Δ γ → Chain-offer o s γ → Through-route (route o s γ)
  offer-through (checked p)  s γ d c = chain-through (Package.program p) s γ d c (numeral? (valueᴸ (Package.owed p) γ))
  offer-through (ordinary _) s γ d c = tt

  offer-used : (o : Offer e f) (s : Supply) (γ : Envᴸ Δ) → Uses-offer o s γ → Used-route (route o s γ)
  offer-used (checked p)  s γ u = by (numeral? (valueᴸ (Package.owed p) γ))
    where
    by : (n : Maybe Nat) → Used-route (route-for n (at-test (Package.program p) s γ))
    by nothing  = tt
    by (just _) = all-used (at-test (Package.program p) s γ) u
  offer-used (ordinary _) s γ u = tt

------------------------------------------------------------------------
-- 5. Two generated queries, for all arguments. `change` pays `x + (y + y)`, so its sum has
-- all draws. `wider` pays the same and has a draw between them that nothing uses.

Ends : {Δ : Ctx} {e : Exp Δ (nat ⊗ nat)} {f : Supply → Curried Δ Pairᴸ} → Nat → Offer e f → Envᴸ Δ → Set
Ends m o γ = Exhausted (status (search m [] (tree o [] γ)))

module _ (k m t b c : Nat) where

  private
    γ : Envᴸ (∅ ▸ nat ▸ nat ▸ nat)
    γ = ((tt , numᴸ t) , numᴸ b) , numᴸ c
    drawn : Drawn-all (∅ ▸ nat ▸ nat ▸ nat) γ
    drawn = ((tt , a-numeral t refl) , a-numeral b refl) , a-numeral c refl
    through = offer-through change-offer [] γ drawn (an-upTo _ b refl , an-upTo _ c refl , tt)
    used = offer-used change-offer [] γ
      (((((tt , inl (t , refl)) , inl (b , refl)) , inl (c , refl)) , inr (inl refl)) , inr (inr (inl refl)))

  -- Whoever has evidence knows that `change` ends, for all arguments, budgets and fuels.
  change-known : Ends m change-offer γ
               → (snd (Draws.ask-quick k m change-offer [] γ) ≡ told-is exhausted)
               × (snd (Short.ask-quick k m all-draws change-offer [] γ) ≡ it-is exhausted)
               × (snd (Short.ask-quick k m the-sum's change-offer [] γ) ≡ it-is exhausted)
  change-known x = CA19F-knows k m change-offer [] γ through used x , draws-know k m change-offer [] γ through used x , sum-knows k m change-offer [] γ through x

  change-unknown : (w : Why) → snd (Short.ask-quick k m the-sum's change-offer [] γ) ≡ unknown w → status (search m [] (tree change-offer [] γ)) ≡ cut
  change-unknown = unknown-is-cut k m change-offer [] γ through

module _ (k m t u b c : Nat) where

  private
    γ : Envᴸ (∅ ▸ nat ▸ nat ▸ nat ▸ nat)
    γ = (((tt , numᴸ t) , numᴸ u) , numᴸ b) , numᴸ c

  -- For `wider` the evidence of the sum's keys does it.
  wider-known : Ends m wider-offer γ → snd (Short.ask-quick k m the-sum's wider-offer [] γ) ≡ it-is exhausted
  wider-known = sum-knows k m wider-offer [] γ (offer-through wider-offer [] γ
    ((((tt , a-numeral t refl) , a-numeral u refl) , a-numeral b refl) , a-numeral c refl) (an-upTo _ b refl , an-upTo _ u refl , an-upTo _ c refl , tt))
