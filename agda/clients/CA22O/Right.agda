{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA22O: whichever indexes are used, what is told is CA20F's, reasons included, and
-- so is the settled outcome. What CA20F proves of them follows.
module CA22O.Right where

open import Kics.Base
open import Kics.Bag using (trans; sym; cong; subst)
open import Kics.Runtime hiding (run; Verdict)
open import Kics.Types using (Pairᴸ; observePair)
open import Link.Places using (Curried)
open import Link.Read using (Envᴸ)
open import Meaning.Demand using (Ctx; nat; _⊗_; Exp)
open import CA15E.Prune using (nothing-known)
open import CA15E.Sound using (begin)
open import CA18B.Hints using (size; key; items; hinted)
open import CA19F.Program using (Point; keys-of)
open import CA19F.Package using (Offer; Route; hints-for; plain; route; tree)
open import CA19G.Tools using (tools; module Hints)
open import CA19G.Right using (tools-agree; items-same)
open import CA20F.Support
open import CA20F.Right using (Right; answers-right; verdict-right; outcome-right)
open import CA20F.Use
open import CA21L.Distinct
open import CA22O.Search
open import CA22O.SearchRight
open import CA22O.Use

-- 1. The lists: the same keys in the same order
same-sum-keys : (g : Bool) (P : Point) → sum-keys g P ≡ support P
same-sum-keys false P = refl
same-sum-keys true  P = same-distinct (read (Point.numbers P) (items (Point.sum P)))

same-draw-keys : (g : Bool) (P : Point) → draw-keys g P ≡ keys-of P
same-draw-keys false P = refl
same-draw-keys true  P = same-keys P

same-counted : (g : Bool) (v : Evidence) (P : Point) → counted g v P (support P) ≡ priced v P
same-counted g none      P = refl
same-counted g all-draws P = cong just (same-draw-keys g P)
same-counted g the-sum's P = refl

module _ (k m : Nat) where

  -- 2. The report, for any list of keys
  same-made : (b : Bool) (ks : List ID) (t : Nat) (P : Point) → made-on k m b ks t P ≡ kept-of (report-with k m ks t P)
  same-made b ks t P = trans (walk-kept a k m [] (nothing-known (size ks)) (Hints.itemsᵀ (tools b false γ ks) γ (observePair (Point.after P)) (just t) (items (Point.sum P))))
    (cong (λ h → kept-of (begin (size ks) (key ks) k m h)) (items-same a (observePair (Point.after P)) (just t) (items (Point.sum P))))
    where
    γ = Point.numbers P
    a = tools-agree γ ks b false

  -- 3. What the user gets
  same-quick : (x : Indexes) (v : Evidence) (r : Route) (T : Tree (Nat × Nat)) → quick-by k m x v r T ≡ quick k m v r T
  same-quick x v plain           T = refl
  same-quick x v (hints-for t P) T = trans (cong (quick-with k m x v t P) (same-sum-keys (gathering x) P))
    (trans (cong (told (counted (gathering x) v P (support P))) (same-made (solver x) (support P) t P))
           (cong (λ js → told js (kept-of (report-on k m t P))) (same-counted (gathering x) v P)))

  same-whole : (x : Indexes) (v : Evidence) (r : Route) (T : Tree (Nat × Nat)) → whole-by k m x v r T ≡ whole k m v r T
  same-whole x v plain           T = refl
  same-whole x v (hints-for t P) T = trans (cong (whole-with k m x v t P) (same-sum-keys (gathering x) P))
    (trans (cong (settled (counted (gathering x) v P (support P))) (same-made (solver x) (support P) t P))
           (cong (λ js → settled js (kept-of (report-on k m t P))) (same-counted (gathering x) v P)))

  module _ {Δ : Ctx} {e : Exp Δ (nat ⊗ nat)} {f : Supply → Curried Δ Pairᴸ} (x : Indexes) (v : Evidence) (o : Offer e f) (s : Supply) (γ : Envᴸ Δ) where

    same-ask : ask-quick-by k m x v o s γ ≡ ask-quick k m v o s γ
    same-ask = same-quick x v (route o s γ) (tree o s γ)

    same-outcome : ask-by k m x v o s γ ≡ ask k m v o s γ
    same-outcome = same-whole x v (route o s γ) (tree o s γ)

    private
      reference = search m [] (tree o s γ)

    -- 4. So it is right for the ordinary search.
    answers-by : fst (ask-quick-by k m x v o s γ) ≡ answers reference
    answers-by = trans (cong fst same-ask) (answers-right k m v o s γ)

    verdict-by : Right (snd (ask-quick-by k m x v o s γ)) reference
    verdict-by = subst (λ w → Right w reference) (sym (cong snd same-ask)) (verdict-right k m v o s γ)

    outcome-by : ask-by k m x v o s γ ≡ reference
    outcome-by = trans same-outcome (outcome-right k m v o s γ)
