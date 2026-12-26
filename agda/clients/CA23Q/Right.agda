{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA23Q: with one test and any choice of the indexes, what is told is CA20F's: the
-- answers, the verdict with its reason, and the settled outcome. The verdict that is asked
-- for alone is the same one. So all are right for the ordinary search.
module CA23Q.Right where

open import Kics.Base
open import Kics.Bag using (trans; sym; cong; subst)
open import Kics.Runtime hiding (run; Verdict)
open import Kics.Types using (Pairᴸ)
open import Link.Places using (Curried)
open import Link.Read using (Envᴸ)
open import Meaning.Demand using (Ctx; nat; _⊗_; Exp)
open import CA15E.Prune using (Skip; Report; walked; skipped)
open import CA18B.Hints using (size)
open import CA19F.Program using (Point)
open import CA19F.Package using (Offer; Route; hints-for; plain; route; tree)
open import CA20F.Support
open import CA20F.Judge using (Verdict; it-is; too-little-fuel; Why; Priced; why)
open import CA20F.Right using (Right; answers-right; verdict-right; outcome-right)
open import CA20F.Use
open import CA22L.Judge
import CA22L.Use as L
import CA22L.Right as LR
open import CA22O.Search
open import CA22O.Use
open import CA22O.Right using (same-sum-keys; same-draw-keys; same-counted; same-made)
import CA22O.Right as OR
open import CA23Q.Use

-- 1. The test can wait until something was skipped.
module _ {n : Nat} {A : Set} where

  same-late : (w : Status) (us : List (Skip n A)) (b : Bool) (y : Why) → says-late w us b y ≡ says-once w b us y
  same-late cut       us      b     y = refl
  same-late exhausted []      true  y = refl
  same-late exhausted []      false y = refl
  same-late exhausted (_ ∷ _) true  y = refl
  same-late exhausted (_ ∷ _) false y = refl

  same-settle-late : (us : List (Skip n A)) (b : Bool) → settle-late us b ≡ settle-once b us
  same-settle-late []      true  = refl
  same-settle-late []      false = refl
  same-settle-late (_ ∷ _) true  = refl
  same-settle-late (_ ∷ _) false = refl

-- 2. CA22L's functions, for any choice of the indexes
module _ (k m : Nat) where

  private
    report-as : (x : Indexes) (t : Nat) (P : Point) → made-on k m (solver x) (support P) t P ≡ kept-of (report-on k m t P)
    report-as x t P = same-made k m (solver x) (support P) t P

  one-quick : (x : Indexes) (v : Evidence) (r : Route) (T : Tree (Nat × Nat)) → quick-one k m x v r T ≡ L.quick-once k m v r T
  one-quick x v plain           T = refl
  one-quick x v (hints-for t P) T = trans (cong (quick-with-one k m x v t P) (same-sum-keys (gathering x) P))
    (trans (cong (told-late m (counted (gathering x) v P (support P))) (report-as x t P))
    (trans (cong (λ js → told-late m js (kept-of R)) (same-counted (gathering x) v P))
           (cong (fst (L.quick-once k m v (hints-for t P) T) ,_) (same-late (walked R) (skipped R) (has-fuel (priced v P) m) (why (priced v P))))))
    where R = report-on k m t P

  one-whole : (x : Indexes) (v : Evidence) (r : Route) (T : Tree (Nat × Nat)) → whole-one k m x v r T ≡ L.whole-once k m v r T
  one-whole x v plain           T = refl
  one-whole x v (hints-for t P) T = trans (cong (whole-with-one k m x v t P) (same-sum-keys (gathering x) P))
    (trans (cong (settled-late m (counted (gathering x) v P (support P))) (report-as x t P))
    (trans (cong (λ js → settled-late m js (kept-of R)) (same-counted (gathering x) v P))
           (cong (λ s → outcome (answers (L.whole-once k m v (hints-for t P) T)) (both (walked R) s)) (same-settle-late (skipped R) (has-fuel (priced v P) m)))))
    where R = report-on k m t P

  one-alone : (x : Indexes) (v : Evidence) (r : Route) (T : Tree (Nat × Nat)) → alone k m x v r T ≡ L.early k m v r (snd (L.quick-once k m v r T))
  one-alone x none      plain           T = refl
  one-alone x all-draws plain           T = refl
  one-alone x the-sum's plain           T = refl
  one-alone x none      (hints-for t P) T = cong snd (one-quick x none (hints-for t P) T)
  one-alone x the-sum's (hints-for t P) T = cong snd (one-quick x the-sum's (hints-for t P) T)
  one-alone x all-draws (hints-for t P) T = trans (cong (λ js → test-first k m x t P (has-fuel (just js) m)) (same-draw-keys (gathering x) P))
    (by (has-fuel (priced all-draws P) m))
    where
    R = report-on k m t P
    by : (b : Bool) → test-first k m x t P b ≡ L.if-covered k m b (says-once (walked R) b (skipped R) too-little-fuel)
    by true  = refl
    by false = trans (cong (searched k m x t P false) (same-sum-keys (gathering x) P))
      (trans (cong (verdict-given m false) (report-as x t P)) (same-late (walked R) (skipped R) false too-little-fuel))

  -- 3. What the user gets is CA20F's.
  module _ {Δ : Ctx} {e : Exp Δ (nat ⊗ nat)} {f : Supply → Curried Δ Pairᴸ} (x : Indexes) (v : Evidence) (o : Offer e f) (s : Supply) (γ : Envᴸ Δ) where

    private
      r = route o s γ
      T = tree o s γ
      reference = search m [] T

    same-ask : ask-quick-one k m x v o s γ ≡ ask-quick k m v o s γ
    same-ask = trans (one-quick x v r T) (LR.same-ask k m v o s γ)

    same-outcome : ask-one k m x v o s γ ≡ ask k m v o s γ
    same-outcome = trans (one-whole x v r T) (LR.same-outcome k m v o s γ)

    same-alone : verdict-alone k m x v o s γ ≡ snd (ask-quick k m v o s γ)
    same-alone = trans (one-alone x v r T) (LR.same-early k m v o s γ)

    -- One test for each subtree, or one for all, with the same indexes or with others
    same-tests : (y : Indexes) → ask-quick-one k m x v o s γ ≡ ask-quick-by k m y v o s γ
    same-tests y = trans same-ask (sym (OR.same-ask k m y v o s γ))

    -- 4. So it is right for the ordinary search.
    answers-one : fst (ask-quick-one k m x v o s γ) ≡ answers reference
    answers-one = trans (cong fst same-ask) (answers-right k m v o s γ)

    verdict-one : Right (snd (ask-quick-one k m x v o s γ)) reference
    verdict-one = subst (λ w → Right w reference) (sym (cong snd same-ask)) (verdict-right k m v o s γ)

    alone-right : Right (verdict-alone k m x v o s γ) reference
    alone-right = subst (λ w → Right w reference) (sym same-alone) (verdict-right k m v o s γ)

    outcome-one : ask-one k m x v o s γ ≡ reference
    outcome-one = trans same-outcome (outcome-right k m v o s γ)
