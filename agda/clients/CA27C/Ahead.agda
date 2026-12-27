{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA27C: one tree, one list of keys, and two solver budgets. The search with the larger
-- budget is always ahead: it has looked at all that the other one has, and maybe at more.
-- So where the smaller budget refutes, the larger one does, if it hasn't before. The larger
-- one then finds no cut that the smaller one doesn't find, and visits no more nodes. And if
-- it skips nothing, neither does the smaller one.
--
-- This is about any tree with hints. Nothing is asked of the hints or of the keys.
module CA27C.Ahead where

open import Kics.Base
open import Kics.Bag using (sym; trans; cong; subst)
open import Kics.Runtime hiding (run)
open import CA13H.Language
open import CA13H.Store using (Store; start; tell)
open import CA13H.Query using (Progress; run; run-rest)
open import CA15E.Prune
open import CA15E.Sound using (begin)

private
  ≤-less : (a b : Nat) → suc a ≤ b → a ≤ b
  ≤-less zero    b       _ = tt
  ≤-less (suc a) (suc b) p = ≤-less a b p

  ≤-more : (a b : Nat) → a ≤ b → a ≤ suc b
  ≤-more zero    b       _ = tt
  ≤-more (suc a) (suc b) p = ≤-more a b p

  ≤-+ : (a b c d : Nat) → a ≤ b → c ≤ d → (a + c) ≤ (b + d)
  ≤-+ zero    zero    c d _ q = q
  ≤-+ zero    (suc b) c d _ q = ≤-more c (b + d) (≤-+ zero b c d tt q)
  ≤-+ (suc a) (suc b) c d p q = ≤-+ a b c d p q

module _ (n : Nat) where

  ----------------------------------------------------------------------
  -- 1. One check

  -- From the first state, more looking leads to the second one. Nothing is refuted between.
  data Leads : Store n → Problem n → Store n → Problem n → Set where
    here : {σ : Store n} {cs : Problem n} → Leads σ cs σ cs
    step : {σ τ υ : Store n} {c : Atom n} {cs ds : Problem n} → tell n σ c ≡ just τ → Leads τ cs υ ds → Leads σ (c ∷ cs) υ ds

  leads-more : {σ τ : Store n} {cs ds : Problem n} (es : Problem n) → Leads σ cs τ ds → Leads σ (cs ++ es) τ (ds ++ es)
  leads-more es here       = here
  leads-more es (step e l) = step e (leads-more es l)

  -- The two results of a check: the first is of the smaller budget.
  data Ahead : Checked n → Checked n → Set where
    refutes  : {c : Checked n} → Ahead c refuted
    both-on  : {σ τ : Store n} {cs ds : Problem n} → Leads σ cs τ ds → Ahead (open-as (known σ cs)) (open-as (known τ ds))

  -- A check itself leads somewhere, or refutes.
  data Went (σ : Store n) (cs : Problem n) : Checked n → Set where
    refuted-there : Went σ cs refuted
    went-to       : {τ : Store n} {ds : Problem n} → Leads σ cs τ ds → Went σ cs (open-as (known τ ds))

  went : (k : Nat) (σ : Store n) (cs : Problem n) → Went σ cs (result (run n k σ cs))
  went k       σ []       = went-to here
  went zero    σ (c ∷ cs) = went-to here
  went (suc k) σ (c ∷ cs) = by (tell n σ c) refl
    where
    onward : {τ : Store n} {r : Checked n} → tell n σ c ≡ just τ → Went τ cs r → Went σ (c ∷ cs) r
    onward e refuted-there = refuted-there
    onward e (went-to l)   = went-to (step e l)
    by : (r : Maybe (Store n)) → tell n σ c ≡ r → Went σ (c ∷ cs) (result (run-rest n k r cs))
    by nothing  e = refuted-there
    by (just τ) e = onward e (went k τ cs)

  -- The larger budget starts ahead, looks at no less, and so ends ahead.
  ahead : (k l : Nat) → k ≤ l → (σ τ : Store n) (cs ds : Problem n) → Leads σ cs τ ds → Ahead (result (run n k σ cs)) (result (run n l τ ds))
  ahead k l h σ τ cs ds here = same k l h σ cs
    where
    same : (k l : Nat) → k ≤ l → (σ : Store n) (cs : Problem n) → Ahead (result (run n k σ cs)) (result (run n l σ cs))
    same k       l       h σ []       = both-on here
    same zero    l       h σ (c ∷ cs) = by (went l σ (c ∷ cs))
      where
      by : {r : Checked n} → Went σ (c ∷ cs) r → Ahead (open-as (known σ (c ∷ cs))) r
      by refuted-there = refutes
      by (went-to l)   = both-on l
    same (suc k) (suc l) h σ (c ∷ cs) = by (tell n σ c)
      where
      by : (r : Maybe (Store n)) → Ahead (result (run-rest n k r cs)) (result (run-rest n l r cs))
      by nothing  = refutes
      by (just τ) = same k l h τ cs
  ahead zero    l h σ τ (c ∷ cs) ds (step e s) = by (went l τ ds)
    where
    joined : {σ τ υ : Store n} {cs ds es : Problem n} → Leads σ cs τ ds → Leads τ ds υ es → Leads σ cs υ es
    joined here       m = m
    joined (step e l) m = step e (joined l m)
    by : {r : Checked n} → Went τ ds r → Ahead (open-as (known σ (c ∷ cs))) r
    by refuted-there = refutes
    by (went-to l)   = both-on (step e (joined s l))
  ahead (suc k) l h σ τ (c ∷ cs) ds (step {τ = υ} e s) = subst (λ r → Ahead (result (run-rest n k r cs)) (result (run n l τ ds))) (sym e)
    (ahead k l (≤-less k l h) υ τ cs ds s)

  ----------------------------------------------------------------------
  -- 2. The two reports: the first is of the smaller budget.

  record Dominates {A : Set} (R S : Report n A) : Set where
    constructor dominates
    field
      cut-too      : walked S ≡ cut → walked R ≡ cut
      skips-too    : skipped S ≡ [] → skipped R ≡ []
      fewer-visits : visits S ≤ visits R
  open Dominates public

  module _ (key : Var n → ID) (k l : Nat) (small : k ≤ l) {A : Set} where

    private
      P : Nat → Nat → Decisions → Known n → Hinted n A → Report n A
      P b = prune n key b

      looked-at : {R S : Report n A} (a b : Nat) → Dominates R S → Dominates (look-at a R) (look-at b S)
      looked-at a b (dominates x y z) = dominates x y z

      visited : {R S : Report n A} → Dominates R S → Dominates (visit R) (visit S)
      visited (dominates x y z) = dominates x y z

      together : {R R′ S S′ : Report n A} → Dominates R S → Dominates R′ S′ → Dominates (beside R R′) (beside S S′)
      together {R} {R′} {S} {S′} (dominates x y z) (dominates x′ y′ z′) = dominates (cuts (walked S) (walked S′) x x′) (none (skipped S) y y′) (≤-+ (visits S) (visits R) (visits S′) (visits R′) z z′)
        where
        cut-first : (w v : Status) → w ≡ cut → both w v ≡ cut
        cut-first .cut v refl = refl
        cut-second : (w v : Status) → v ≡ cut → both w v ≡ cut
        cut-second exhausted .cut refl = refl
        cut-second cut       .cut refl = refl
        cuts : (w w′ : Status) → (w ≡ cut → walked R ≡ cut) → (w′ ≡ cut → walked R′ ≡ cut) → both w w′ ≡ cut → both (walked R) (walked R′) ≡ cut
        cuts cut       w′ x x′ e = cut-first (walked R) (walked R′) (x refl)
        cuts exhausted w′ x x′ e = cut-second (walked R) (walked R′) (x′ e)
        none : (us : List (Skip n A)) → (us ≡ [] → skipped R ≡ []) → (skipped S′ ≡ [] → skipped R′ ≡ []) → us ++ skipped S′ ≡ [] → skipped R ++ skipped R′ ≡ []
        none [] y y′ e = trans (cong (_++ skipped R′) (y refl)) (y′ e)
        none (_ ∷ _) y y′ ()

      -- A skipped subtree has nothing that has to be found.
      over : (R : Report n A) (m : Nat) (δ : Decisions) (h : Hinted n A) → Dominates R (report [] exhausted (skip m δ h ∷ []) 0 0)
      over R m δ h = dominates (λ ()) (λ ()) tt

      on  : (m : Nat) (δ : Decisions) (s t : Known n) (h : Hinted n A) → Leads (store s) (owed s) (store t) (owed t) → Dominates (P k m δ s h) (P l m δ t h)
      onC : (c : Maybe Bool) (m : Nat) (δ : Decisions) (s t : Known n) (i : ID) (g h : Hinted n A) → Leads (store s) (owed s) (store t) (owed t)
          → Dominates (pruneC n key k c m δ s i g h) (pruneC n key l c m δ t i g h)
      onE : (m : Nat) (δ : Decisions) (s t : Known n) (cs : Problem n) (h : Hinted n A) → Leads (store s) (owed s) (store t) (owed t)
          → Dominates (enter n key k m δ s cs h) (enter n key l m δ t cs h)
      onA : {c d : Checked n} (m : Nat) (δ : Decisions) (h : Hinted n A) → Ahead c d → Dominates (enterC n key k c m δ h) (enterC n key l d m δ h)
      on m δ s t (ret v)        a = dominates (λ e → e) (λ e → e) tt
      on m δ s t (choice i g h) a = visited (onC (decided i δ) m δ s t i g h a)
      on m δ s t fail           a = dominates (λ e → e) (λ e → e) tt
      on m δ s t (under cs h)   a = onE m δ s t cs h a
      onC (just false) m       δ s t i g h a = on m δ s t g a
      onC (just true)  m       δ s t i g h a = on m δ s t h a
      onC nothing      zero    δ s t i g h a = dominates (λ e → e) (λ e → e) tt
      onC nothing      (suc m) δ s t i g h a = together (onE m _ s t (bindings key i false (vars n)) g a) (onE m _ s t (bindings key i true (vars n)) h a)
      onE m δ s t cs h a = looked-at (looks n k (store s) (owed s ++ cs)) (looks n l (store t) (owed t ++ cs))
        (onA m δ h (ahead k l small (store s) (store t) (owed s ++ cs) (owed t ++ cs) (leads-more cs a)))
      onA m δ h refutes     = over _ m δ h
      onA m δ h (both-on a) = on m δ _ _ h a

    smaller-dominates : (m : Nat) (h : Hinted n A) → Dominates (begin n key k m h) (begin n key l m h)
    smaller-dominates m h = on m [] (nothing-known n) (nothing-known n) h here

  ----------------------------------------------------------------------
  -- 3. Without a budget nothing is skipped.

  module _ (key : Var n → ID) {A : Set} where

    private
      append : (us ws : List (Skip n A)) → us ≡ [] → ws ≡ [] → us ++ ws ≡ []
      append .[] ws refl e = e

      none  : (m : Nat) (δ : Decisions) (s : Known n) (h : Hinted n A) → skipped (prune n key 0 m δ s h) ≡ []
      noneC : (c : Maybe Bool) (m : Nat) (δ : Decisions) (s : Known n) (i : ID) (g h : Hinted n A) → skipped (pruneC n key 0 c m δ s i g h) ≡ []
      noneE : (m : Nat) (δ : Decisions) (s : Known n) (cs : Problem n) (h : Hinted n A) → skipped (enter n key 0 m δ s cs h) ≡ []
      none m δ s (ret _)        = refl
      none m δ s (choice i g h) = noneC (decided i δ) m δ s i g h
      none m δ s fail           = refl
      none m δ s (under cs h)   = noneE m δ s cs h
      noneC (just false) m       δ s i g h = none m δ s g
      noneC (just true)  m       δ s i g h = none m δ s h
      noneC nothing      zero    δ s i g h = refl
      noneC nothing      (suc m) δ s i g h = append (skipped (enter n key 0 m _ s (bindings key i false (vars n)) g)) (skipped (enter n key 0 m _ s (bindings key i true (vars n)) h))
        (noneE m _ s (bindings key i false (vars n)) g) (noneE m _ s (bindings key i true (vars n)) h)
      noneE m δ s cs h = by (owed s ++ cs)
        where
        by : (ds : Problem n) → skipped (enterC n key 0 (result (run n 0 (store s) ds)) m δ h) ≡ []
        by []       = none m δ (known (store s) []) h
        by (d ∷ ds) = none m δ (known (store s) (d ∷ ds)) h

    no-budget-no-skip : (m : Nat) (h : Hinted n A) → skipped (begin n key 0 m h) ≡ []
    no-budget-no-skip m h = none m [] (nothing-known n) h
