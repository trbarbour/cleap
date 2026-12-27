{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA26B: when a search that ends is surely known to end. If one way through the query's
-- tree meets as many open keys as the evidence counts, then a reference that ends has the
-- fuel for all of them. Then the evidence covers every skipped subtree, whatever the solver
-- skipped. So `exhausted` can't get lost, for any budget, fuel and order of the keys.
module CA26B.Right where

open import Kics.Base
open import Kics.Bag using (sym; trans; cong; subst)
open import Kics.Runtime hiding (run; Verdict)
open import Kics.Types using (Pairᴸ)
open import Link.Places using (Curried)
open import Link.Read using (Envᴸ)
open import Meaning.Demand using (Ctx; nat; _⊗_; Exp)
open import CA15E.Prune using (Told; Report; Skip; walked; skipped; at-most) renaming (it-is to told-is)
open import CA18B.Hints using (size)
open import CA19F.Package using (Offer; Route; hints-for; plain; route; tree)
import CA19F.Package as Landed
import CA19F.Right as LandedRight
open import CA20F.Judge using (Verdict; it-is; unknown; Why; Priced)
open import CA20F.Right using (verdict-right)
import CA20F.Judge as J
open import CA20F.Use using (Evidence; none; all-draws; the-sum's; priced; report-on; quick; ask-quick)
open import CA22L.Judge using (has-fuel; says-once)
import CA22L.Right as L
open import CA22O.Use using (Indexes)
open import CA23Q.Use using (ask-quick-one; verdict-alone)
import CA23Q.Right as Q

------------------------------------------------------------------------
-- 1. One way through a tree, and how many open keys it meets. `w` says what to do at each
-- open key; a decided one is followed. Where `w` ends, the counting ends.

along  : {A : Set} → List Bool → Decisions → Tree A → Nat
alongC : {A : Set} → Maybe Bool → List Bool → Decisions → ID → Tree A → Tree A → Nat
along w δ (ret _)        = 0
along w δ (choice i l r) = alongC (decided i δ) w δ i l r
along w δ fail           = 0
alongC (just false) w           δ i l r = along w δ l
alongC (just true)  w           δ i l r = along w δ r
alongC nothing      []          δ i l r = 0
alongC nothing      (false ∷ w) δ i l r = suc (along w ((i , false) ∷ δ) l)
alongC nothing      (true ∷ w)  δ i l r = suc (along w ((i , true) ∷ δ) r)

-- A search that ends has fuel for each way.
has-the-fuel  : {A : Set} (w : List Bool) (m : Nat) (δ : Decisions) (T : Tree A) → Exhausted (status (search m δ T)) → along w δ T ≤ m
has-the-fuelC : {A : Set} (d : Maybe Bool) (w : List Bool) (m : Nat) (δ : Decisions) (i : ID) (l r : Tree A)
              → Exhausted (status (searchC d m δ i l r)) → alongC d w δ i l r ≤ m
has-the-fuel w m δ (ret _)        e = tt
has-the-fuel w m δ (choice i l r) e = has-the-fuelC (decided i δ) w m δ i l r e
has-the-fuel w m δ fail           e = tt
has-the-fuelC (just false) w           m       δ i l r e = has-the-fuel w m δ l e
has-the-fuelC (just true)  w           m       δ i l r e = has-the-fuel w m δ r e
has-the-fuelC nothing      []          m       δ i l r e = tt
has-the-fuelC nothing      (_ ∷ _)     zero    δ i l r ()
has-the-fuelC nothing      (false ∷ w) (suc m) δ i l r e = has-the-fuel w m ((i , false) ∷ δ) l
  (fst (both-exhausted (status (search m ((i , false) ∷ δ) l)) (status (search m ((i , true) ∷ δ) r)) e))
has-the-fuelC nothing      (true ∷ w)  (suc m) δ i l r e = has-the-fuel w m ((i , true) ∷ δ) r
  (snd (both-exhausted (status (search m ((i , false) ∷ δ) l)) (status (search m ((i , true) ∷ δ) r)) e))

------------------------------------------------------------------------
-- 2. The condition. It speaks of the evidence and the tree, and not of the solver. For
-- closed arguments a user gives the way, and Agda computes the rest.

MetBy : List Bool → Priced → Tree (Nat × Nat) → Set
MetBy w nothing   T = ⊥
MetBy w (just js) T = size js ≤ along w [] T

OneWay : List Bool → Evidence → Route → Tree (Nat × Nat) → Set
OneWay w v (hints-for t P) T = MetBy w (priced v P) T
OneWay w v plain           T = ⊤

------------------------------------------------------------------------
-- 3. Then nothing is unknown if the reference ends.

private
  ≤-trans : (a b c : Nat) → a ≤ b → b ≤ c → a ≤ c
  ≤-trans zero    b       c       p q = tt
  ≤-trans (suc a) (suc b) (suc c) p q = ≤-trans a b c p q
  ≤-trans (suc a) zero    c       () q
  ≤-trans (suc a) (suc b) zero    p ()

  tests-true : (a b : Nat) → a ≤ b → at-most a b ≡ true
  tests-true zero    b       p = refl
  tests-true (suc a) (suc b) p = tests-true a b p
  tests-true (suc a) zero    ()

  ends-so : {s : Status} → exhausted ≡ s → Exhausted s
  ends-so refl = tt

  Known : Verdict → Set
  Known v = Σ Status λ s → v ≡ it-is s

  is-known : {n : Nat} {A : Set} (w : Status) (b : Bool) (us : List (Skip n A)) (y : Why) → b ≡ true → Known (says-once w b us y)
  is-known cut       b     us y e = cut , refl
  is-known exhausted true  us y e = exhausted , refl
  is-known exhausted false us y ()

  -- A verdict that is known and right is the reference's status.
  so-it-ends : {A : Set} (v : Verdict) (o : Outcome A) → Known v → J.Right v o → exhausted ≡ status o → v ≡ it-is exhausted
  so-it-ends _ o (s , refl) r e = cong it-is (trans r (sym e))

module _ (k m : Nat) (w : List Bool) (v : Evidence) {Δ : Ctx} {e : Exp Δ (nat ⊗ nat)} {f : Supply → Curried Δ Pairᴸ} (o : Offer e f) (s : Supply) (γ : Envᴸ Δ) where

  private
    T = tree o s γ

    known-by : (js : Priced) → MetBy w js T → exhausted ≡ status (search m [] T) → has-fuel js m ≡ true
    known-by nothing   () e
    known-by (just js) p  e = tests-true (size js) m (≤-trans (size js) (along w [] T) m p (has-the-fuel w m [] T (ends-so e)))

    known : (r : Route) → OneWay w v r T → exhausted ≡ status (search m [] T) → Known (snd (quick k m v r T))
    known (hints-for t P) p e = subst Known (cong snd (L.same-quick k m v (hints-for t P) T))
      (is-known (walked R) (has-fuel (priced v P) m) (skipped R) _ (known-by (priced v P) p e))
      where R = report-on k m t P
    known plain           p e = _ , refl

  -- CA20F, with either evidence
  complete : OneWay w v (route o s γ) T → exhausted ≡ status (search m [] T) → snd (ask-quick k m v o s γ) ≡ it-is exhausted
  complete p e = so-it-ends _ (search m [] T) (known (route o s γ) p e) (verdict-right k m v o s γ) e

  -- What CA19F knows to be exhausted stays known, though its solver has other keys.
  never-lost : OneWay w v (route o s γ) T → snd (Landed.ask-quick k m o s γ) ≡ told-is exhausted → snd (ask-quick k m v o s γ) ≡ it-is exhausted
  never-lost p e = complete p (subst (λ t → LandedRight.Right t (search m [] T)) e (LandedRight.told-right k m o s γ))

  -- And CA23Q, with any choice of its indexes, and for the verdict alone
  never-lost-indexed : (x : Indexes) → OneWay w v (route o s γ) T → snd (Landed.ask-quick k m o s γ) ≡ told-is exhausted
                     → (snd (ask-quick-one k m x v o s γ) ≡ it-is exhausted) × (verdict-alone k m x v o s γ ≡ it-is exhausted)
  never-lost-indexed x p e = trans (cong snd (Q.same-ask k m x v o s γ)) (never-lost p e) , trans (Q.same-alone k m x v o s γ) (never-lost p e)
