{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA31B, the theorem: the client's outcome is that of the ordinary search, for every
-- offer, solver budget, fuel, decisions and path. Answers, order, repetitions and status.
module CA31B.Right where

open import Kics.Base
open import Kics.Bag using (sym; trans; cong; subst)
open import Kics.Runtime hiding (run; Verdict)
open import Kics.Types using (Pairᴸ)
open import Link.Places using (Curried)
open import Link.Read using (Envᴸ)
open import Meaning.Demand using (Ctx; nat; _⊗_; Exp)
open import CA15E.Assignments using (Assignment)
open import CA15E.Prune using (Skip)
open import CA18B.Justified using (erased)
open import CA19F.Package using (Offer; Route; hints-for; plain; route; tree)
open import CA19F.Program using (Point)
open import CA20F.Judge using (Verdict; it-is; unknown; Right; Priced)
open import CA20F.Support using (support)
open import CA20F.Use using (the-sum's)
open import CA22L.Judge using (has-fuel; settle-each)
import CA22L.Right as LR
open import CA22O.Search using (Made; made)
open import CA22O.Use using (sum-keys; made-on)
open import CA23Q.Right using (one-whole)
open import CA23Q.Use using (told-late; settled-late)
open import CA24P.Package using (both-indexes)
open import CA26O.Right using (module AnyList)
open import CA27B.Right using (guard-at)
open import CA28O.Preset using (route-after; tree-after)
open import CA28O.PresetRight using (same-search)
open import CA28O.Right using (Fits; fits-after)
open import CA28O.Way using (Decided)
open import CA29S.Right using (tried-list; tried-right)
open import CA30C.Once using (met?)
open import CA30C.Path using (bits; follow)
open import CA30C.Use using (tried; all-tell; same-tried)
open import CA31B.Settle

------------------------------------------------------------------------
-- 1. The outcome in terms of landed ones: what CA30C tells, and where it tells nothing, what
-- CA23Q settles. Both are about the same report.

or-settled : List (Nat × Nat) × Verdict → Outcome (Nat × Nat) → Outcome (Nat × Nat)
or-settled (xs , it-is s)   x = outcome xs s
or-settled (xs , unknown _) x = x

module _ {n : Nat} (m : Nat) (js : Priced) {P : Set} (d : Decided P) where

  in-parts : (M : Made n (Nat × Nat)) → settled-by (has-fuel js m) d M ≡ or-settled (all-tell d (told-late m js M)) (settled-late m js M)
  in-parts (made xs cut       us)       = refl
  in-parts (made xs exhausted [])       = refl
  in-parts (made xs exhausted (u ∷ us)) = by (has-fuel js m) d
    where
    by : (b : Bool) (d : Decided P) → settled-by b d (made xs exhausted (u ∷ us))
       ≡ or-settled (all-tell d (xs , CA23Q.Use.if-covered b (CA20F.Judge.why js))) (outcome xs (CA23Q.Use.settle-if b (u ∷ us)))
    by true  d       = refl
    by false (inl _) = refl
    by false (inr _) = refl

or-settled-right : (q : List (Nat × Nat) × Verdict) (x o : Outcome (Nat × Nat)) → fst q ≡ answers o → Right (snd q) o → x ≡ o → or-settled q x ≡ o
or-settled-right (xs , it-is s)   x o l r p = by l r
  where
  by : {xs : List (Nat × Nat)} {s : Status} → xs ≡ answers o → s ≡ status o → outcome xs s ≡ o
  by refl refl = refl
or-settled-right (xs , unknown _) x o l r p = p

------------------------------------------------------------------------
-- 2. Any query at its test, and any route with its tree

module _ (k m : Nat) (e : Assignment) where

  whole-right : (r : Route) (T : Tree (Nat × Nat)) → Fits r T → whole k m e r T ≡ search m [] T
  whole-right plain           T _    = refl
  whole-right (hints-for t P) _ refl = trans (in-parts m (just ks) (met? e [] P ks) (made-on k m true ks t P))
    (or-settled-right (tried k m e r T) _ (search m [] T) its-list its-verdict again)
    where
    r = hints-for t P
    T = guard-at t P
    ks = sum-keys true P
    module A = AnyList k m t P (support P)
    same = same-tried k m e e (λ _ → refl) r T
    its-list : fst (tried k m e r T) ≡ answers (search m [] T)
    its-list = trans (cong fst same) (tried-list k m e r T refl)
    its-verdict : Right (snd (tried k m e r T)) (search m [] T)
    its-verdict = subst (λ q → Right (snd q) (search m [] T)) (sym same) (tried-right k m e r T refl)
    again : settled-late m (just ks) (made-on k m true ks t P) ≡ search m [] T
    again = trans (one-whole k m both-indexes the-sum's r T) (trans (LR.same-whole k m the-sum's r T)
      (trans (A.outcome-is the-sum's) (cong (search m []) (erased (Point.sum P) (Point.supply P) t (Point.numbers P) (Point.after P) (support P)))))

------------------------------------------------------------------------
-- 3. Offers, after any decisions

module _ (k m : Nat) {Δ : Ctx} {e : Exp Δ (nat ⊗ nat)} {f : Supply → Curried Δ Pairᴸ} (o : Offer e f) (s : Supply) (γ : Envᴸ Δ) (δ : Decisions) where

  tried-settled : (p : Assignment) → settle-tried k m o s γ δ p ≡ search m δ (tree o s γ)
  tried-settled p = trans (whole-right k m p (route-after δ (route o s γ)) (tree-after δ (tree o s γ)) (fits-after o s γ δ)) (sym (same-search δ m (tree o s γ)))

  path-settled : (ρ : Decisions) → settle-path k m o s γ δ ρ ≡ search m δ (tree o s γ)
  path-settled ρ = tried-settled (follow (bits ρ))
