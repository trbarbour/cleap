{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA28O, the theorems. With the certificate the one search gives the whole outcome of
-- the ordinary search, for every solver budget, every fuel and all decisions before it.
-- Without it, nothing wrong is told.
module CA28O.Right where

open import Kics.Base
open import Kics.Bag using (sym; trans; cong; subst)
open import Kics.Runtime hiding (run; Verdict)
open import Kics.Types
open import Link.Places using (Curried)
open import Link.Read using (Envᴸ; valueᴸ)
open import Meaning.Demand using (Ctx; Var; nat; _⊗_; Exp)
open import Search.Programs using (numᴸ)
open import CA15E.Assignments using (Assignment)
open import CA15E.Prune using (Report; found; walked; skipped; visits; fuel; decisions; opens; at-most; erase)
open import CA15E.Sound using (Each; begin-same; Same)
open import CA18B.Hints using (size; key; hinted)
open import CA18B.Justified using (erased; justified)
open import CA18B.Numbers using (at-most-true)
open import CA19F.Package using (Offer; checked; ordinary; package; Route; hints-for; plain; route; route-for; tree)
import CA19F.Right as DrawsRight
open import CA19F.Program
open import CA20F.Behind using (Lost; lost-ends)
open import CA20F.Judge using (Verdict; it-is; unknown; Why; too-little-fuel; Right; judge; judge-right; settle; settle-right; Sure; ends)
open import CA20F.Support using (support)
open import CA20F.Use using (the-sum's; report-on)
import CA20F.Use as Short
open import CA20F.Right using (skipped-lost)
open import CA22L.Cost using (price; price-at-first)
open import CA22L.Judge using (has-fuel; judge-once; says-once)
import CA22L.Right as LR
open import CA23Q.Right using (one-quick)
open import CA24P.Package using (both-indexes)
open import CA27B.Right using (Through; Through-route; guard-at; sum-paid)
open import CA27C.Ahead using (fewer-visits)
open import CA27C.Right using (reports)
open import CA28O.Preset
open import CA28O.PresetRight
open import CA28O.Use
open import CA28O.Way

private variable
  Δ : Ctx

------------------------------------------------------------------------
-- 1. Any query at its test, whatever its numbers are

private
  at-most-means : (a b : Nat) → at-most a b ≡ true → a ≤ b
  at-most-means zero    b       e = tt
  at-most-means (suc a) (suc b) e = at-most-means a b e
  at-most-means (suc a) zero    ()

  is-exhausted : (p : Status) → Exhausted p → exhausted ≡ p
  is-exhausted exhausted _ = refl

  each-map : {B : Set} {P Q : B → Set} (us : List B) → ((u : B) → P u → Q u) → Each P us → Each Q us
  each-map []       f _       = tt
  each-map (u ∷ us) f (p , h) = f u p , each-map us f h

  same-outcome : {xs ys : List (Nat × Nat)} {a b : Status} → xs ≡ ys → a ≡ b → outcome xs a ≡ outcome ys b
  same-outcome refl refl = refl

module _ (k m t : Nat) (P : Point) where

  private
    ks = support P
    T = guard-at t P
    R = report-on k m t P
    E = erased (Point.sum P) (Point.supply P) t (Point.numbers P) (Point.after P) ks
    S = begin-same (size ks) (key ks) k m (hinted (Point.sum P) t (Point.numbers P) (Point.after P) ks) (justified (Point.sum P) t (Point.numbers P) (Point.after P) ks)

    sure : Each (Sure (just ks)) (skipped R)
    sure = each-map (skipped R) (λ u l e → is-exhausted _ (lost-ends (size ks) (key ks) k u l (at-most-means (opens (size ks) (key ks) (decisions u)) (fuel u) e)))
      (skipped-lost k m t P)

  -- The one search of the client, as CA20F describes it
  found-verdict : one-search k m (hints-for t P) T ≡ (found R , judge (just ks) R)
  found-verdict = trans (one-quick k m both-indexes the-sum's (hints-for t P) T) (LR.same-quick k m the-sum's (hints-for t P) T)

  list-at : found R ≡ answers (search m [] T)
  list-at = trans (Same.answers-same S) (cong (λ T → answers (search m [] T)) E)

  verdict-at : Right (judge (just ks) R) (search m [] T)
  verdict-at = judge-right (just ks) R (search m [] T) (trans (cong (both (walked R)) (settle-right (just ks) (skipped R) sure))
    (trans (Same.status-same S) (cong (λ T → status (search m [] T)) E)))

  -- If the status isn't known, the fuel is less than the price.
  no-fuel : (w : Why) → judge (just ks) R ≡ unknown w → has-fuel (just ks) m ≡ true → ⊥
  no-fuel w u f = by (walked R) (has-fuel (just ks) m) f (trans (LR.same-judge (just ks) m R (LR.all-alike k m t P (just ks) (LR.counts k m t P the-sum's))) u)
    where
    by : (s : Status) (b : Bool) → b ≡ true → says-once s b (skipped R) too-little-fuel ≡ unknown w → ⊥
    by cut       b     _  ()
    by exhausted true  _  ()
    by exhausted false () _

  -- Then a search that ends would have paid the price.
  cut-at : (e : Assignment) → Through [] e P → (w : Why) → judge (just ks) R ≡ unknown w → status (search m [] T) ≡ cut
  cut-at e h w u = by (status (search m [] T)) refl
    where
    by : (c : Status) → status (search m [] T) ≡ c → c ≡ cut
    by cut       _ = refl
    by exhausted x = ⊥-elim (no-fuel w u (at-most-true (size ks) m (subst (_≤ m) (price-at-first ks) (sum-paid t P m [] e (λ _ _ ()) h (subst Exhausted (sym x) tt)))))

  -- The solver never adds a visit. With a budget of zero every node is visited.
  visits-less : visits (report-on k m t P) ≤ visits (report-on 0 m t P)
  visits-less = fewer-visits (reports 0 k m tt ks t P)

------------------------------------------------------------------------
-- 2. Any route with its tree

-- The tree is the guard that the route is about.
Fits : Route → Tree (Nat × Nat) → Set
Fits (hints-for t P) T = T ≡ guard-at t P
Fits plain           T = ⊤

module _ (k m : Nat) where

  private
    told-right : (w : Verdict) (o : Outcome (Nat × Nat)) → Right w o → ((y : Why) → w ≡ unknown y → status o ≡ cut) → told w ≡ status o
    told-right (it-is s)   o r h = r
    told-right (unknown y) o r h = sym (h y refl)

  certified-right : (r : Route) (T : Tree (Nat × Nat)) → Fits r T → (c : Through-route r) → certified k m r T c ≡ search m [] T
  certified-right plain           T _    _       = refl
  certified-right (hints-for t P) _ refl (e , h) = trans (cong all-told (found-verdict k m t P))
    (same-outcome (list-at k m t P) (told-right _ (search m [] (guard-at t P)) (verdict-at k m t P) (cut-at k m t P e h)))

  -- A path that is tried and refused leaves the status unknown. What is told is right.
  tried-list : (e : Assignment) (r : Route) (T : Tree (Nat × Nat)) → Fits r T → fst (tried k m e r T) ≡ answers (search m [] T)
  tried-list e plain           T _    = refl
  tried-list e (hints-for t P) _ refl = trans (cong fst (found-verdict k m t P)) (list-at k m t P)

  tried-right : (e : Assignment) (r : Route) (T : Tree (Nat × Nat)) → Fits r T → Right (snd (tried k m e r T)) (search m [] T)
  tried-right e plain           T _    = refl
  tried-right e (hints-for t P) _ refl = subst (λ q → Right (tell-by e (hints-for t P) (snd q)) o) (sym (found-verdict k m t P))
    (by _ (verdict-at k m t P) (cut-at k m t P e))
    where
    o = search m [] (guard-at t P)
    by : (w : Verdict) → Right w o → (Through [] e P → (y : Why) → w ≡ unknown y → status o ≡ cut) → Right (tell-by e (hints-for t P) w) o
    by (it-is s)   r h = r
    by (unknown y) r h = on (through? [] e P)
      where
      on : (d : Decided (Through [] e P)) → Right (if-shown d y) o
      on (inl p) = sym (h p y refl)
      on (inr _) = tt

  -- A path that gives a certificate is never refused.
  tried-knows : (e : Assignment) (r : Route) (T : Tree (Nat × Nat)) → Fits r T → Along-route e r → snd (tried k m e r T) ≡ it-is (status (search m [] T))
  tried-knows e r T f c = by (snd (one-search k m r T)) (tried-right e r T f)
    where
    shown : (d : Decided (Along-route e r)) (y : Why) → if-shown d y ≡ it-is cut
    shown (inl _) y = refl
    shown (inr n) y = ⊥-elim (n c)
    by : (w : Verdict) → Right (tell-by e r w) (search m [] T) → tell-by e r w ≡ it-is (status (search m [] T))
    by (it-is s)   q = cong it-is q
    by (unknown y) q = trans (shown (along-route? e r) y) (cong it-is (subst (λ v → Right v (search m [] T)) (shown (along-route? e r) y) q))

------------------------------------------------------------------------
-- 3. Offers

module _ {e : Exp Δ (nat ⊗ nat)} {f : Supply → Curried Δ Pairᴸ} (o : Offer e f) (s : Supply) (γ : Envᴸ Δ) where

  fits : Fits (route o s γ) (tree o s γ)
  fits = by o
    where
    known : (P : Program Δ) (t : Var Δ nat) (n : Maybe Nat) → ((j : Nat) → n ≡ just j → valueᴸ t γ ≡ numᴸ j) → Fits (route-for n (at-test P s γ)) (observePair (run P t s γ))
    known P t nothing  h = tt
    known P t (just n) h = DrawsRight.at-the-test P t n s γ (h n refl)
    by : (o : Offer e f) → Fits (route o s γ) (tree o s γ)
    by (ordinary _)          = tt
    by (checked (package P t _ E)) = subst (λ a → Fits (route-for (numeral? (valueᴸ t γ)) (at-test P s γ)) (observePair a)) (sym (E s γ))
      (known P t (numeral? (valueᴸ t γ)) (DrawsRight.numeral-right (valueᴸ t γ)))

  fits-after : (δ : Decisions) → Fits (route-after δ (route o s γ)) (tree-after δ (tree o s γ))
  fits-after δ = by (route o s γ) (tree o s γ) fits
    where
    by : (r : Route) (T : Tree (Nat × Nat)) → Fits r T → Fits (route-after δ r) (tree-after δ T)
    by plain           T _    = tt
    by (hints-for t P) _ refl = sym (after-guard δ t P)

  module _ (k m : Nat) where

    -- Exact status and answers, at every budget and every fuel
    ask-right : (c : Through-route (route o s γ)) → ask-certified k m o s γ c ≡ search m [] (tree o s γ)
    ask-right = certified-right k m (route o s γ) (tree o s γ) fits

    tried-is-right : (p : Assignment) → (fst (ask-tried k m o s γ p) ≡ answers (search m [] (tree o s γ))) × Right (snd (ask-tried k m o s γ p)) (search m [] (tree o s γ))
    tried-is-right p = tried-list k m p (route o s γ) (tree o s γ) fits , tried-right k m p (route o s γ) (tree o s γ) fits

    -- After any decisions
    module _ (δ : Decisions) where

      private
        r = route-after δ (route o s γ)
        T = tree-after δ (tree o s γ)
        same = same-search δ m (tree o s γ)

      after-right : (c : Through-route r) → ask-certified-after k m o s γ δ c ≡ search m δ (tree o s γ)
      after-right c = trans (certified-right k m r T (fits-after δ) c) (sym same)

      tried-after-right : (p : Assignment) → (fst (ask-tried-after k m o s γ δ p) ≡ answers (search m δ (tree o s γ))) × Right (snd (ask-tried-after k m o s γ δ p)) (search m δ (tree o s γ))
      tried-after-right p = trans (tried-list k m p r T (fits-after δ)) (sym (cong answers same))
                          , subst (Right (snd (ask-tried-after k m o s γ δ p))) (sym same) (tried-right k m p r T (fits-after δ))

      tried-after-knows : (p : Assignment) → Along-route p r → snd (ask-tried-after k m o s γ δ p) ≡ it-is (status (search m δ (tree o s γ)))
      tried-after-knows p c = trans (tried-knows k m p r T (fits-after δ) c) (cong (λ o → it-is (status o)) (sym same))
