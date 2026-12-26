{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA22L: one test says what CA20F's test of every skipped subtree says. So the quick
-- observation is CA20F's, with the reason of an unknown status, and so is the settled
-- outcome. This holds for each kind of evidence, every route and every offer.
module CA22L.Right where

open import Kics.Base
open import Kics.Bag using (sym; trans; cong; subst)
open import Kics.Runtime hiding (run; Verdict)
open import Kics.Types
open import Link.Places using (Curried)
open import Link.Read using (Envᴸ; valueᴸ)
open import Meaning.Demand using (Ctx; Var; nat; _⊗_; Exp)
open import Search.Programs using (numᴸ)
open import CA15E.Prune hiding (finish; settle; settle-one)
open import CA15E.Sound using (Each; begin; begin-same; Same; owing)
open import CA18B.Hints using (size; key; items-tree; number-tree; hinted; items; Item; unit; at; Left; less-one)
open import CA18B.Justified using (Coveredᴺ; covered-value; items-justified; justified)
open import CA19F.Program
open import CA19F.Package using (package; Offer; checked; ordinary; Route; hints-for; plain; route; route-for; tree)
open import CA19F.Right using (numeral-right)
open import CA20F.Support
open import CA20F.Enough using (InItem; support-reads; all-covered)
open import CA20F.Judge
open import CA20F.Use
open import CA20F.Right using (items-front; module Pruned; covered-ends; verdict-right; answers-right; outcome-right)
open import CA22L.Cost
open import CA22L.Level
open import CA22L.Judge
open import CA22L.Use

private variable
  Γ Δ : Ctx

------------------------------------------------------------------------
-- 1. A list with the sum's keys has every choice before the end of the guard.

module _ (js ks : List ID) (γ : Envᴸ Γ) where

  private
    yes : Tree ⊤
    yes = ret tt

  items-drawn  : (o : Left) (us : List (Item Γ)) → Each (InItem js γ) us → Drawn js (items-tree γ ks yes o us)
  number-drawn : (o : Left) (a : Natᴸ) (us : List (Item Γ)) → Coveredᴺ js a → Each (InItem js γ) us → Drawn js (number-tree γ ks yes o a us)
  items-drawn (just zero)    [] h = tt
  items-drawn (just (suc _)) [] h = tt
  items-drawn nothing        [] h = tt
  items-drawn o (unit ∷ us) (_ , h) = items-drawn (less-one o) us h
  items-drawn o (at x ∷ us) (c , h) = number-drawn o (valueᴸ x γ) us c h
  number-drawn o zeroᴸ           us c h = items-drawn o us h
  number-drawn o (sucᴸ a)        us c h = number-drawn (less-one o) a us c h
  number-drawn o (choiceᴺ i l r) us (k , cl , cr) h = k , number-drawn o l us cl h , number-drawn o r us cr h
  number-drawn o failᴺ           us c h = tt

------------------------------------------------------------------------
-- 2. All skipped subtrees pass the test, or none does. It is known beforehand which.

module _ (k m t : Nat) (P : Point) where

  private
    γ  = Point.numbers P
    ks = support P
    us = items (Point.sum P)
    R  = report-on k m t P

  Counts : Priced → Set
  Counts nothing   = ⊤
  Counts (just js) = Once js × Each (InItem js γ) us

  counts : (v : Evidence) → Counts (priced v P)
  counts none      = tt
  counts all-draws = distinct-once (keysᴱ (Point.scope P) γ) , each-in us
    where
    each-in : (us : List (Item (Point.scope P))) → Each (InItem (keys-of P) γ) us
    each-in []          = tt
    each-in (unit ∷ us) = tt , each-in us
    each-in (at x ∷ us) = covered-value (keys-of P) γ (all-covered P) x , each-in us
  counts the-sum's = distinct-once (read γ us) , support-reads P

  all-alike : (js : Priced) → Counts js → Each (λ u → ends js u ≡ has-fuel js m) (skipped R)
  all-alike nothing   _          = always (skipped R)
    where
    always : (us : List (Skip (size ks) (Nat × Nat))) → Each (λ u → false ≡ false) us
    always []       = tt
    always (_ ∷ us) = refl , always us
  all-alike (just js) (once , h) = all-say (size ks) (key ks) k js once (at-most (size js) m) m
    (hinted (Point.sum P) t γ (Point.after P) ks) (items-tree γ ks (ret tt) (just t) us)
    (items-front γ ks (observePair (Point.after P)) (just t) us) (items-justified γ ks (ret tt) (just t) us) (items-drawn js ks γ (just t) us h) refl

module _ {n : Nat} {A : Set} (js : Priced) (m : Nat) where

  private
    Alike : List (Skip n A) → Set
    Alike = Each λ u → ends js u ≡ has-fuel js m

  same-judge : (R : Report n A) → Alike (skipped R) → judge-once js m R ≡ judge js R
  same-judge R h = by (walked R) (skipped R) h
    where
    passes : (us : List (Skip n A)) → Alike us → has-fuel js m ≡ true → all-end js us ≡ true
    passes []       _       e = refl
    passes (u ∷ us) (p , h) e = trans (cong (_&& all-end js us) (trans p e)) (passes us h e)
    by : (w : Status) (us : List (Skip n A)) → Alike us → says-once w (has-fuel js m) us (why js) ≡ says {n} {A} w (all-end js us) (why js)
    by cut       us h = refl
    by exhausted us h = on (has-fuel js m) refl us h
      where
      on : (b : Bool) → has-fuel js m ≡ b → (us : List (Skip n A)) → Alike us → says-once exhausted b us (why js) ≡ says {n} {A} exhausted (all-end js us) (why js)
      on true  e us       h       = cong (λ b → says {n} {A} exhausted b (why js)) (sym (passes us h e))
      on false e []       h       = refl
      on false e (u ∷ us) (p , _) = cong (λ b → says {n} {A} exhausted (b && all-end js us) (why js)) (sym (trans p e))

  same-settle : (us : List (Skip n A)) → Alike us → settle-once (has-fuel js m) us ≡ settle js us
  same-settle us h = by (has-fuel js m) refl us h
    where
    by : (b : Bool) → has-fuel js m ≡ b → (us : List (Skip n A)) → Alike us → settle-once b us ≡ settle js us
    by true  e []       _       = refl
    by true  e (u ∷ us) (p , h) = trans (by true e us h) (cong (λ c → both (settle-one c u) (settle js us)) (sym (trans p e)))
    by false e []       _       = refl
    by false e (u ∷ us) (p , h) = trans (cong (both (status (search (fuel u) (decisions u) (erase (subtree u))))) (by false e us h))
      (cong (λ c → both (settle-one c u) (settle js us)) (sym (trans p e)))

------------------------------------------------------------------------
-- 3. The whole observation is CA20F's.

module _ (k m : Nat) where

  same-quick : (v : Evidence) (r : Route) (T : Tree (Nat × Nat)) → quick-once k m v r T ≡ quick k m v r T
  same-quick v (hints-for t P) T = cong (found R ,_) (same-judge (priced v P) m R (all-alike k m t P (priced v P) (counts k m t P v)))
    where R = report-on k m t P
  same-quick v plain           T = refl

  same-whole : (v : Evidence) (r : Route) (T : Tree (Nat × Nat)) → whole-once k m v r T ≡ whole k m v r T
  same-whole v (hints-for t P) T = cong (λ s → outcome (found R) (both (walked R) s)) (same-settle (priced v P) m (skipped R) (all-alike k m t P (priced v P) (counts k m t P v)))
    where R = report-on k m t P
  same-whole v plain           T = refl

  -- With fuel for all draws nothing is cut, so the status needs no search.
  private
    at-most-means : (a b : Nat) → at-most a b ≡ true → a ≤ b
    at-most-means zero    b       e = tt
    at-most-means (suc a) (suc b) e = at-most-means a b e
    at-most-means (suc a) zero    ()

    early-right : (v : Evidence) (P : Program Δ) (t : Var Δ nat) (s : Supply) (γ : Envᴸ Δ) (T : Tree (Nat × Nat))
                → (r : Maybe Nat) → ((j : Nat) → r ≡ just j → valueᴸ t γ ≡ numᴸ j)
                → let ρ = route-for r (at-test P s γ) in early k m v ρ (snd (quick-once k m v ρ T)) ≡ snd (quick k m v ρ T)
    early-right none      P t s γ T (just n) h = cong snd (same-quick none (hints-for n (at-test P s γ)) T)
    early-right the-sum's P t s γ T (just n) h = cong snd (same-quick the-sum's (hints-for n (at-test P s γ)) T)
    early-right none      P t s γ T nothing  h = refl
    early-right all-draws P t s γ T nothing  h = refl
    early-right the-sum's P t s γ T nothing  h = refl
    early-right all-draws P t s γ T (just n) h = by (at-most (size js) m) refl
      where
      open Pruned k m P t n s γ (h n refl)
      p  = at-test P s γ
      js = keys-of p
      R  = report-on k m n p
      by : (b : Bool) → at-most (size js) m ≡ b → if-covered k m b (judge-once (just js) m R) ≡ judge (just js) R
      by false e = same-judge (just js) m R (all-alike k m n p (just js) (counts k m n p all-draws))
      by true  e = trans (early-says (walked R) (skipped R) (has-fuel js′ m) e walked-ends) (same-judge js′ m R (all-alike k m n p js′ (counts k m n p all-draws)))
        where
        js′ = just js
        ks = support p
        h′ = hinted (Point.sum p) n (Point.numbers p) (Point.after p) ks
        early-says : (w : Status) (us : List (Skip (size ks) (Nat × Nat))) (b : Bool) → b ≡ true → Exhausted w → it-is exhausted ≡ says-once w b us too-little-fuel
        early-says exhausted us true  _  _ = refl
        early-says exhausted us false () _
        early-says cut       us b     _  ()
        walked-ends : Exhausted (walked R)
        walked-ends = fst (both-exhausted (walked R) (owing (skipped R)) (subst Exhausted
          (sym (Same.status-same (begin-same (size ks) (key ks) k m h′ (justified (Point.sum p) n (Point.numbers p) (Point.after p) ks))))
          (covered-ends js m [] (erase h′) covered (subst (_≤ m) (sym (price-at-first js)) (at-most-means (size js) m e)))))

  module _ (v : Evidence) {e : Exp Δ (nat ⊗ nat)} {f : Supply → Curried Δ Pairᴸ} (o : Offer e f) (s : Supply) (γ : Envᴸ Δ) where

    private
      r = route o s γ
      T = tree o s γ

    -- The answers, the verdict and its reason
    same-ask : ask-quick-once k m v o s γ ≡ ask-quick k m v o s γ
    same-ask = same-quick v r T

    same-outcome : ask-once k m v o s γ ≡ ask k m v o s γ
    same-outcome = same-whole v r T

    -- So CA20F's theorems hold for them.
    answers-once : fst (ask-quick-once k m v o s γ) ≡ answers (search m [] T)
    answers-once = trans (cong fst same-ask) (answers-right k m v o s γ)

    verdict-once : Right (snd (ask-quick-once k m v o s γ)) (search m [] T)
    verdict-once = subst (λ w → Right w (search m [] T)) (sym (cong snd same-ask)) (verdict-right k m v o s γ)

    outcome-once : ask-once k m v o s γ ≡ search m [] T
    outcome-once = trans same-outcome (outcome-right k m v o s γ)

  same-early : (v : Evidence) {e : Exp Δ (nat ⊗ nat)} {f : Supply → Curried Δ Pairᴸ} (o : Offer e f) (s : Supply) (γ : Envᴸ Δ)
             → verdict-early k m v o s γ ≡ snd (ask-quick k m v o s γ)
  same-early v o@(ordinary _)                s γ = plainly v {tree o s γ}
    where
    plainly : (v : Evidence) {T : Tree (Nat × Nat)} → early k m v plain (snd (quick-once k m v plain T)) ≡ snd (quick k m v plain T)
    plainly none      = refl
    plainly all-draws = refl
    plainly the-sum's = refl
  same-early v o@(checked (package P t _ E)) s γ = early-right v P t s γ (tree o s γ) (numeral? (valueᴸ t γ)) (numeral-right (valueᴸ t γ))
