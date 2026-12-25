{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA19F: whatever the generator offers, its user gets the reference's result. This
-- holds for every offer, supply and environment, and nothing is asked of whoever made the
-- offer. For a package it is CA18B's theorem. Its condition, that the solver knows every
-- key, is proved here for all packages at once.
module CA19F.Right where

open import Kics.Base
open import Kics.Bag using (trans; sym; cong; subst)
open import Kics.Runtime hiding (run)
open import Kics.Types
open import Kics.Examples using (_+ᴸ_)
open import Link.Places using (Curried; apply)
open import Link.Read using (Envᴸ; valueᴸ)
open import Meaning.Demand using (Ctx; ∅; _▸_; Var; here; there; nat; _⊗_; Exp)
open import Search.Programs using (numᴸ)
open import CA13H.Language renaming (Var to Unknown)
open import CA11H.Workload using (minusᴸ; settledᴸ)
open import CA15E.Prune
open import CA15E.Sound using (Justified; Closed)
import CA15E.Settled as Settled
open import CA18B.Syntax hiding (run)
open import CA18B.Syntax using () renaming (run to run-sum)
open import CA18B.Hints
open import CA18B.Justified
open import CA18B.Pruned
open import CA19F.Program
open import CA19F.Package

private variable
  Γ Φ Δ : Ctx

------------------------------------------------------------------------
-- 1. At its test, a program with a known target is CA18B's guard.

at-the-test : (P : Program Γ) (t : Var Γ nat) (n : Nat) (s : Supply) (γ : Envᴸ Γ) → valueᴸ t γ ≡ numᴸ n
            → let p = at-test P s γ in observePair (run P t s γ) ≡ guarded (Point.sum p) (Point.supply p) n (Point.numbers p) (Point.after p)
at-the-test (draw _ f as P) t n s γ e = at-the-test P (there t) n (right s) _ e
at-the-test (test g a b)    t n s γ e = cong (λ a → observePair (settledᴸ (left s) (minusᴸ (left (left (right s))) a (run-sum g (left (right (right (left (right s))))) γ)) _)) e

private
  as-number : Maybe Nat → Natᴸ
  as-number nothing  = zeroᴸ
  as-number (just n) = numᴸ n

numeral-right : (a : Natᴸ) (n : Nat) → numeral? a ≡ just n → a ≡ numᴸ n
numeral-right zeroᴸ    n e = cong as-number e
numeral-right (sucᴸ a) n e = by (numeral? a) (numeral-right a) e
  where
  by : (m : Maybe Nat) → ((k : Nat) → m ≡ just k → a ≡ numᴸ k) → suc-of m ≡ just n → sucᴸ a ≡ numᴸ n
  by (just k) h e = trans (cong sucᴸ (h k refl)) (cong as-number e)
  by nothing  h ()

------------------------------------------------------------------------
-- 2. The solver knows every key.

known-distinct : (ks : List ID) (i : ID) → Known-key ks i → Known-key (distinct ks) i
known-distinct (j ∷ ks) i there-is = by (unknown-of (distinct ks) j) (unknown-right (distinct ks) j) there-is
  where
  by : (m : Maybe (Unknown (size (distinct ks)))) → ((x : Unknown (size (distinct ks))) → m ≡ just x → key (distinct ks) x ≡ j)
     → Known-key (j ∷ ks) i → Known-key (unless-there m j (distinct ks)) i
  by (just x) h (inl _ , p) = x , trans (h x refl) p
  by nothing  h (inl _ , p) = inl tt , p
  by (just _) h (inr x , p) = known-distinct ks i (x , p)
  by nothing  h (inr x , p) = let y , q = known-distinct ks i (x , p) in inr y , q

environment-covered : (Γ : Ctx) (γ : Envᴸ Γ) (js : List ID) → ((i : ID) → Known-key (keysᴱ Γ γ) i → Known-key js i) → Coveredᴱ js Γ γ
environment-covered ∅             γ       js h = tt
environment-covered (Γ ▸ nat)     (γ , a) js h =
  environment-covered Γ γ js (λ i k → h i (known-first (keysᴱ Γ γ) (keysᴺ a) i k)) ,
  covered-more (keysᴺ a) js (λ i k → h i (known-second (keysᴱ Γ γ) (keysᴺ a) i k)) a (own-keys a)
environment-covered (Γ ▸ (_ ⊗ _)) (γ , _) js h = environment-covered Γ γ js h

module _ (ks : List ID) where

  plus-covered : (s : Supply) (a b : Natᴸ) → Coveredᴺ ks a → Coveredᴺ ks b → Coveredᴺ ks ((s +ᴸ a) b)
  plus-covered s zeroᴸ           b c d = d
  plus-covered s (sucᴸ a)        b c d = plus-covered (left (left s)) a b c d
  plus-covered s (choiceᴺ i l r) b (k , cl , cr) d = k , plus-covered s l b cl d , plus-covered s r b cr d
  plus-covered s failᴺ           b c d = tt

  -- A sum brings no key of its own.
  sum-covered : (g : Sum Γ) (s : Supply) (γ : Envᴸ Γ) → ((x : Var Γ nat) → Coveredᴺ ks (valueᴸ x γ)) → Coveredᴺ ks (run-sum g s γ)
  sum-covered nil     s γ h = tt
  sum-covered (up g)  s γ h = sum-covered g (left s) γ h
  sum-covered (at x)  s γ h = h x
  sum-covered (g ⊕ k) s γ h = plus-covered (left s) (run-sum g (left (right s)) γ) (run-sum k (left (right (right s))) γ) (sum-covered g (left (right s)) γ h) (sum-covered k (left (right (right s))) γ h)

-- What is behind the test has no other keys than its numbers.
after-covered : (P : Program Γ) (s : Supply) (γ : Envᴸ Γ) (ks : List ID)
              → let p = at-test P s γ in Coveredᴱ ks (Point.scope p) (Point.numbers p) → Coveredᵀ ks (observePair (Point.after p))
after-covered (draw _ f as P) s γ ks c = after-covered P _ _ ks c
after-covered (test g a b)    s γ ks c = pair-covered ks (run-sum a s₁ γ) (run-sum b s₂ γ) (sum-covered ks a s₁ γ inside) (sum-covered ks b s₂ γ inside)
  where
  inside = covered-value ks γ c
  s₁ = left (left (right (right s)))
  s₂ = left (right (left (right (right s))))

------------------------------------------------------------------------
-- 3. Both ways to ask

Right : {A : Set} → Told → Outcome A → Set
Right (it-is s) o = s ≡ status o
Right not-known o = ⊤

module _ (k m : Nat) where

  -- For a package whose target is known
  module Pruned (P : Program Δ) (t : Var Δ nat) (n : Nat) (s : Supply) (γ : Envᴸ Δ) (is-known : valueᴸ t γ ≡ numᴸ n) where

    private
      p  = at-test P s γ
      ks = keys-of p
      E  = at-the-test P t n s γ is-known

    covers : Coveredᴱ ks (Point.scope p) (Point.numbers p)
    covers = environment-covered (Point.scope p) (Point.numbers p) ks (known-distinct (keysᴱ (Point.scope p) (Point.numbers p)))

    open Pruning (Point.sum p) (Point.supply p) n (Point.numbers p) (Point.after p) ks k m

    private
      inside = covered-value ks (Point.numbers p) covers
      behind-it = after-covered P s γ ks covers

    same-list : found (report-at k m n p) ≡ answers (search m [] (observePair (run P t s γ)))
    same-list = trans answers-kept (cong (λ T → answers (search m [] T)) (sym E))

    same-all : whole k m (hints-for n p) (observePair (run P t s γ)) ≡ search m [] (observePair (run P t s γ))
    same-all = trans (outcome-kept inside behind-it) (cong (search m []) (sym E))

    status-told : Right (snd (quick k m (hints-for n p) (observePair (run P t s γ)))) (search m [] (observePair (run P t s γ)))
    status-told = subst (λ T → Right told-now (search m [] T))
      (trans (erased (Point.sum p) (Point.supply p) n (Point.numbers p) (Point.after p) ks) (sym E))
      (turned told-now (Settled.status-right (size ks) (key ks) k m h J C))
      where
      h = hinted (Point.sum p) n (Point.numbers p) (Point.after p) ks
      told-now = status-known (size ks) (key ks) k (report-at k m n p)
      J : Justified (size ks) (key ks) h
      J = justified (Point.sum p) n (Point.numbers p) (Point.after p) ks
      C : Closed (size ks) (key ks) h
      C = items-closed ks (Point.numbers p) inside (observePair (Point.after p)) behind-it (just n) (items (Point.sum p))
      turned : (w : Told) → Settled.Right (size ks) (key ks) k m h J C w → Right w (search m [] (erase h))
      turned (it-is _) r = r
      turned not-known r = tt

  ----------------------------------------------------------------------
  -- For every offer. The tree equation is used here and nothing else of the package.

  private
    record Good (r : Route) (T : Tree (Nat × Nat)) : Set where
      constructor good
      field
        list    : fst (quick k m r T) ≡ answers (search m [] T)
        status′ : Right (snd (quick k m r T)) (search m [] T)
        all     : whole k m r T ≡ search m [] T

    routed : (P : Program Δ) (t : Var Δ nat) (s : Supply) (γ : Envᴸ Δ) → Good (route-for (numeral? (valueᴸ t γ)) (at-test P s γ)) (observePair (run P t s γ))
    routed P t s γ = by (numeral? (valueᴸ t γ)) (numeral-right (valueᴸ t γ))
      where
      by : (n : Maybe Nat) → ((j : Nat) → n ≡ just j → valueᴸ t γ ≡ numᴸ j) → Good (route-for n (at-test P s γ)) (observePair (run P t s γ))
      by (just n) h = let open Pruned P t n s γ (h n refl) in good same-list status-told same-all
      by nothing  h = good refl refl refl

    all-good : {e : Exp Δ (nat ⊗ nat)} {f : Supply → Curried Δ Pairᴸ} (o : Offer e f) (s : Supply) (γ : Envᴸ Δ) → Good (route o s γ) (tree o s γ)
    all-good (ordinary _)                s γ = good refl refl refl
    all-good (checked (package P t _ E)) s γ = subst (λ v → Good (route-for (numeral? (valueᴸ t γ)) (at-test P s γ)) (observePair v)) (sym (E s γ)) (routed P t s γ)

  module _ {e : Exp Δ (nat ⊗ nat)} {f : Supply → Curried Δ Pairᴸ} (o : Offer e f) (s : Supply) (γ : Envᴸ Δ) where

    -- The same answers, in order and with repetitions, at the same fuel
    answers-right : fst (ask-quick k m o s γ) ≡ answers (search m [] (tree o s γ))
    answers-right = Good.list (all-good o s γ)

    -- A status that is told is the reference's.
    told-right : Right (snd (ask-quick k m o s γ)) (search m [] (tree o s γ))
    told-right = Good.status′ (all-good o s γ)

    -- The whole outcome
    outcome-right : ask k m o s γ ≡ search m [] (tree o s γ)
    outcome-right = Good.all (all-good o s γ)
