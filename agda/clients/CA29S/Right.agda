{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA29S, the theorems about the client: with a witness the one search gives the whole
-- outcome of the ordinary search, for every solver budget, every fuel and all decisions
-- before it. Without one, nothing wrong is told. Every path that CA28O accepts is accepted.
module CA29S.Right where

open import Kics.Base
open import Kics.Bag using (sym; trans; cong; subst)
open import Kics.Runtime hiding (run; Verdict)
open import Kics.Types
open import Link.Places using (Curried)
open import Link.Read using (Envᴸ)
open import Meaning.Demand using (Ctx; nat; _⊗_; Exp)
open import CA15E.Assignments using (Assignment)
open import CA18B.Hints using (size)
open import CA18B.Numbers using (at-most-true)
open import CA19F.Package using (Offer; Route; hints-for; plain; route; tree)
open import CA19F.Program using (Point)
open import CA20F.Judge using (Verdict; it-is; unknown; Why; Right; judge)
open import CA20F.Support using (support)
open import CA20F.Use using (report-on)
open import CA22L.Cost using (price-at-first)
open import CA27B.Right using (Through-route; guard-at)
open import CA28O.Preset
open import CA28O.PresetRight using (same-search)
open import CA28O.Right using (found-verdict; list-at; verdict-at; no-fuel; Fits; fits-after)
open import CA28O.Use using (one-search; all-told; told; if-shown)
open import CA28O.Way using (Decided; Along-route)
open import CA29S.Meet
open import CA29S.Use

private variable
  Δ : Ctx

------------------------------------------------------------------------
-- 1. Any route with its tree

-- If the status isn't known, a search that ends would have paid the price.
cut-at : (k m t : Nat) (P : Point) (e : Assignment) → Witness [] e P → (w : Why) → judge (just (support P)) (report-on k m t P) ≡ unknown w
       → status (search m [] (guard-at t P)) ≡ cut
cut-at k m t P e h w u = by (status (search m [] (guard-at t P))) refl
  where
  ks = support P
  by : (c : Status) → status (search m [] (guard-at t P)) ≡ c → c ≡ cut
  by cut       _ = refl
  by exhausted x = ⊥-elim (no-fuel k m t P w u
    (at-most-true (size ks) m (subst (_≤ m) (price-at-first ks) (witness-paid t P m [] e (λ _ _ ()) h (subst Exhausted (sym x) tt)))))

module _ (k m : Nat) where

  private
    same-outcome : {xs ys : List (Nat × Nat)} {a b : Status} → xs ≡ ys → a ≡ b → outcome xs a ≡ outcome ys b
    same-outcome refl refl = refl
    told-right : (w : Verdict) (o : Outcome (Nat × Nat)) → Right w o → ((y : Why) → w ≡ unknown y → status o ≡ cut) → told w ≡ status o
    told-right (it-is s)   o r h = r
    told-right (unknown y) o r h = sym (h y refl)

  certified-right : (r : Route) (T : Tree (Nat × Nat)) → Fits r T → (c : Witnessed r) → certified k m r T c ≡ search m [] T
  certified-right plain           T _    _       = refl
  certified-right (hints-for t P) _ refl (e , h) = trans (cong all-told (found-verdict k m t P))
    (same-outcome (list-at k m t P) (told-right _ (search m [] (guard-at t P)) (verdict-at k m t P) (cut-at k m t P e h)))

  -- A path that is refused leaves the status unknown. What is told is right.
  tried-list : (e : Assignment) (r : Route) (T : Tree (Nat × Nat)) → Fits r T → fst (tried k m e r T) ≡ answers (search m [] T)
  tried-list e plain           T _    = refl
  tried-list e (hints-for t P) _ refl = trans (cong fst (found-verdict k m t P)) (list-at k m t P)

  tried-right : (e : Assignment) (r : Route) (T : Tree (Nat × Nat)) → Fits r T → Right (snd (tried k m e r T)) (search m [] T)
  tried-right e plain           T _    = refl
  tried-right e (hints-for t P) _ refl = subst (λ q → Right (tell-by e (hints-for t P) (snd q)) o) (sym (found-verdict k m t P))
    (by _ (verdict-at k m t P) (cut-at k m t P e))
    where
    o = search m [] (guard-at t P)
    by : (w : Verdict) → Right w o → (Witness [] e P → (y : Why) → w ≡ unknown y → status o ≡ cut) → Right (tell-by e (hints-for t P) w) o
    by (it-is s)   r h = r
    by (unknown y) r h = on (witness? e [] P)
      where
      on : (d : Decided (Witness [] e P)) → Right (if-shown d y) o
      on (inl p) = sym (h p y refl)
      on (inr _) = tt

  -- A witness is never refused.
  tried-knows : (e : Assignment) (r : Route) (T : Tree (Nat × Nat)) → Fits r T → Witness-route e r → snd (tried k m e r T) ≡ it-is (status (search m [] T))
  tried-knows e r T f c = by (snd (one-search k m r T)) (tried-right e r T f)
    where
    shown : (d : Decided (Witness-route e r)) (y : Why) → if-shown d y ≡ it-is cut
    shown (inl _) y = refl
    shown (inr n) y = ⊥-elim (n c)
    by : (w : Verdict) → Right (tell-by e r w) (search m [] T) → tell-by e r w ≡ it-is (status (search m [] T))
    by (it-is s)   q = cong it-is q
    by (unknown y) q = trans (shown (witness-route? e r) y) (cong it-is (subst (λ v → Right v (search m [] T)) (shown (witness-route? e r) y) q))

------------------------------------------------------------------------
-- 2. CA28O's certificates are witnesses.

along-route-witness : (e : Assignment) (r : Route) → Along-route e r → Witness-route e r
along-route-witness e (hints-for t P) h = through-witness [] e P h
along-route-witness e plain           h = tt

from-chain : (r : Route) → Through-route r → Witnessed r
from-chain (hints-for t P) (e , h) = e , through-witness [] e P h
from-chain plain           _       = (λ _ → true) , tt

------------------------------------------------------------------------
-- 3. Offers, after any decisions

module _ {e : Exp Δ (nat ⊗ nat)} {f : Supply → Curried Δ Pairᴸ} (o : Offer e f) (s : Supply) (γ : Envᴸ Δ) (k m : Nat) (δ : Decisions) where

  private
    r = route-after δ (route o s γ)
    T = tree-after δ (tree o s γ)
    same = same-search δ m (tree o s γ)

  -- Answers, order, repetitions and status
  ask-right : (c : Witnessed r) → ask-certified k m o s γ δ c ≡ search m δ (tree o s γ)
  ask-right c = trans (certified-right k m r T (fits-after o s γ δ) c) (sym same)

  ask-tried-right : (p : Assignment) → (fst (ask-tried k m o s γ δ p) ≡ answers (search m δ (tree o s γ))) × Right (snd (ask-tried k m o s γ δ p)) (search m δ (tree o s γ))
  ask-tried-right p = trans (tried-list k m p r T (fits-after o s γ δ)) (sym (cong answers same))
                    , subst (Right (snd (ask-tried k m o s γ δ p))) (sym same) (tried-right k m p r T (fits-after o s γ δ))

  ask-tried-knows : (p : Assignment) → Witness-route p r → snd (ask-tried k m o s γ δ p) ≡ it-is (status (search m δ (tree o s γ)))
  ask-tried-knows p c = trans (tried-knows k m p r T (fits-after o s γ δ) c) (cong (λ o → it-is (status o)) (sym same))
