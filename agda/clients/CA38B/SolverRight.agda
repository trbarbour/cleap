{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA38B: the solver with any pair behind the test has the outcome of the ordinary search: rows, order, repetitions and status, for all
-- numbers, supplies, budgets, fuel and decisions. The pair may read the three draws only. The proof follows CA36B.GuardRight, which has it for one guard.
module CA38B.SolverRight where

open import Kics.Base
open import Kics.Bag using (sym; trans; cong; subst)
open import Kics.Runtime hiding (run)
open import Kics.Types
open import Kics.Examples using (_+ᴸ_)
open import Search.Programs using (numᴸ)
open import CA13H.Language using () renaming (Var to Unknown)
open import CA15E.Prune hiding (settle; settle-one; finish)
open import CA15E.Sound using (Each; each-++; Closed)
open import CA18B.Hints
open import CA18B.Justified
open import CA19F.Program using (Point)
open import CA19F.Right using (plus-covered)
open import CA20F.Enough using (InItem; support-reads)
open import CA20F.Judge using (Sure)
open import CA20F.Right using (covered-ends)
open import CA20F.Support using (support)
open import CA27B.Right using (guard-at)
open import CA35B.Except
open import CA36B.Right using (Dead-right; outcome-right)
open import CA36B.Walk
open import CA38B.Solver
open import CA38B.Two

------------------------------------------------------------------------
-- 1. The tree reads the keys of the sum and no others. So their number is fuel enough for a subtree.

private
  module _ (ks : List ID) where

    down-covered : (s : Supply) (a : Natᴸ) → Coveredᴺ ks a → Coveredᴺ ks (one-downᴸ s a)
    down-covered s zeroᴸ           c = tt
    down-covered s (sucᴸ a)        c = c
    down-covered s (choiceᴺ i l r) (k , cl , cr) = k , down-covered s l cl , down-covered s r cr
    down-covered s failᴺ           c = tt

    less-covered : (s : Supply) (a b : Natᴸ) → Coveredᴺ ks a → Coveredᴺ ks b → Coveredᴺ ks (less-byᴸ s a b)
    less-covered s a zeroᴸ           c d = c
    less-covered s a (sucᴸ b)        c d = down-covered (left s) (less-byᴸ (left (left (right s))) a b) (less-covered (left (left (right s))) a b c d)
    less-covered s a (choiceᴺ i l r) c (k , dl , dr) = k , less-covered s a l c dl , less-covered s a r c dr
    less-covered s a failᴺ           c d = tt

    apart-covered : (s : Supply) (a : Natᴸ) (n : Nat) → Coveredᴺ ks a → Coveredᴺ ks (apartᴸ s a (numᴸ n))
    apart-covered s a n c = plus-covered ks (left s) (less-byᴸ (left (left (right s))) a (numᴸ n)) (less-byᴸ (left (left (right (right s)))) (numᴸ n) a)
      (less-covered (left (left (right s))) a (numᴸ n) c (numeral-covered ks n)) (less-covered (left (left (right (right s)))) (numᴸ n) a (numeral-covered ks n) c)

    unless-covered : (s : Supply) (a : Natᴸ) (p : Pairᴸ) → Coveredᴺ ks a → Coveredᵀ ks (observePair p) → Coveredᵀ ks (observePair (unless-zeroᴸ s a p))
    unless-covered s zeroᴸ           p c d = tt
    unless-covered s (sucᴸ a)        p c d = d
    unless-covered s (choiceᴺ i l r) p (k , cl , cr) d = k , unless-covered s l p cl d , unless-covered s r p cr d
    unless-covered s failᴺ           p c d = tt

    from-closed : {A : Set} (h : Hinted (size ks) A) → Closed (size ks) (key ks) h → Coveredᵀ ks (erase h)
    from-closed (ret _)        c             = tt
    from-closed (choice i l r) (k , cl , cr) = k , from-closed l cl , from-closed r cr
    from-closed fail           c             = tt
    from-closed (under _ h)    c             = from-closed h c

  module _ {A : Set} (js : List ID) (n : Nat) (key′ : Unknown n → ID) (k : Nat) (w : Bool) (dead : Decisions → Bool) where

    open Search n key′ k w dead {A}

    In : Skip n A → Set
    In u = Coveredᵀ js (erase (subtree u))

    parts  : (m : Nat) (δ : Decisions) (s : Known n) (h : Hinted n A) → Coveredᵀ js (erase h) → Each In (skipped (report-of (walk m δ s h)))
    partsC : (c : Maybe Bool) (m : Nat) (δ : Decisions) (s : Known n) (i : ID) (l r : Hinted n A) → Coveredᵀ js (erase l) → Coveredᵀ js (erase r)
           → Each In (skipped (report-of (walkC c m δ s i l r)))
    partsE : (c : Checked n) (m : Nat) (δ : Decisions) (h : Hinted n A) → Coveredᵀ js (erase h) → Each In (skipped (report-of (walkE c m δ h)))
    partsD : (d : Bool) (m : Nat) (δ : Decisions) (s : Known n) (h : Hinted n A) → Coveredᵀ js (erase h) → Each In (skipped (report-of (walkD d m δ s h)))
    of-visit : (M : Made n A) → Each In (skipped (report-of M)) → Each In (skipped (report-of (one-visit M)))
    of-visit (made _ _ _ _ _ _ _) h = h
    of-asked : (M : Made n A) → Each In (skipped (report-of M)) → Each In (skipped (report-of (one-asked M)))
    of-asked (made _ _ _ _ _ _ _) h = h
    of-two : (M N : Made n A) → Each In (skipped (report-of M)) → Each In (skipped (report-of N)) → Each In (skipped (report-of (two M N)))
    of-two (made _ _ us _ _ _ _) (made _ _ _ _ _ _ _) h g = each-++ us h g
    parts m δ s (ret _)        c             = tt
    parts m δ s (choice i l r) (_ , cl , cr) = of-visit (walkC (decided i δ) m δ s i l r) (partsC (decided i δ) m δ s i l r cl cr)
    parts m δ s fail           c             = tt
    parts m δ s (under cs h)   c             = partsE (check n k s cs) m δ h c
    partsC (just false) m       δ s i l r cl cr = parts m δ s l cl
    partsC (just true)  m       δ s i l r cl cr = parts m δ s r cr
    partsC nothing      zero    δ s i l r cl cr = tt
    partsC nothing      (suc m) δ s i l r cl cr = of-two (walkE (check n k s (told n key′ k {A} i false)) m _ l) (walkE (check n k s (told n key′ k {A} i true)) m _ r)
      (partsE (check n k s (told n key′ k {A} i false)) m _ l cl) (partsE (check n k s (told n key′ k {A} i true)) m _ r cr)
    partsE refuted     m δ h c = c , tt
    partsE (open-as s) m δ h c = of-asked (walkD (dead (facts w n key′ (Known.store s) δ)) m δ s h) (partsD (dead (facts w n key′ (Known.store s) δ)) m δ s h c)
    partsD true  m δ s h c = c , tt
    partsD false m δ s h c = parts m δ s h c

  at-most-means : (a b : Nat) → at-most a b ≡ true → a ≤ b
  at-most-means zero    b       e = tt
  at-most-means (suc a) (suc b) e = at-most-means a b e
  at-most-means (suc a) zero    ()

  is-exhausted : (p : Status) → Exhausted p → exhausted ≡ p
  is-exhausted exhausted _ = refl

  each-map : {B : Set} {P Q : B → Set} (us : List B) → ((u : B) → P u → Q u) → Each P us → Each Q us
  each-map []       f _       = tt
  each-map (u ∷ us) f (p , h) = f u p , each-map us f h

------------------------------------------------------------------------
-- 2. Any pair that reads the draws only

module _ (s : Supply) (b t c : Nat) (P : Pairᴸ) where

  Reads-draws : Set
  Reads-draws = (ks : List ID) → Coveredᴺ ks (X s b c) → Coveredᴺ ks (Y s b c) → Coveredᴺ ks (Z s b c) → Coveredᵀ ks (observePair P)

  module _ (reads : Reads-draws) (k m : Nat) (δ : Decisions) where

    private
      p  = the-point s b t c P
      γ  = Point.numbers p
      ks = support p
      H  = with-hints s b t c P ks
      goal = guard-at t p
      M  = solver-made s b t c P k m δ

      never : Dead-right (size ks) (key ks) k false (λ _ → false) goal
      never δ ()

      draws : Coveredᴺ ks (X s b c) × Coveredᴺ ks (Y s b c) × Coveredᴺ ks (Z s b c)
      draws = by (support-reads p)
        where
        by : Each (InItem ks γ) (items (Point.sum p)) → Coveredᴺ ks (X s b c) × Coveredᴺ ks (Y s b c) × Coveredᴺ ks (Z s b c)
        by (x , _ , y , _ , z , _) = x , y , z

      cx = fst draws
      cy = fst (snd draws)
      cz = snd (snd draws)

      covered : Coveredᵀ ks (erase H)
      covered = from-closed ks H (items-closed ks γ (covered-value ks γ (((((( tt , numeral-covered ks b) , numeral-covered ks t) , numeral-covered ks c) , cx) , cy) , cz)) (observePair P) (reads ks cx cy cz) (just t) (items (Point.sum p)))

      sure : Each (Sure (just ks)) (skipped (report-of M))
      sure = each-map (skipped (report-of M)) (λ w i e → is-exhausted _ (covered-ends ks (fuel w) (decisions w) (erase (subtree w)) i (at-most-means (opens (size ks) (key ks) (decisions w)) (fuel w) e)))
        (partsE ks (size ks) (key ks) k false (λ _ → false) (check (size ks) k (nothing-known (size ks)) (bits-given (key ks) δ (vars (size ks)))) m δ H covered)

      all-end : at-most (opens (size ks) (key ks) δ) m ≡ true → exhausted ≡ status (search m δ goal)
      all-end e = subst (λ T → exhausted ≡ status (search m δ T)) (hints-gone s b t c P ks)
        (is-exhausted _ (covered-ends ks m δ (erase H) covered (at-most-means (opens (size ks) (key ks) δ) m e)))

    solver-right : ask-solver s b t c P k m δ ≡ search m δ goal
    solver-right = outcome-right (size ks) (key ks) k false (λ _ → false) goal never m δ H (justified (Point.sum p) t γ P ks) (hints-gone s b t c P ks) (at-most (opens (size ks) (key ks) δ) m) ks all-end sure

------------------------------------------------------------------------
-- 3. Two guards

two-reads : (s : Supply) (b t c u v u′ v′ : Nat) → Reads-draws s b t c (behind-both s b c u v u′ v′)
two-reads s b t c u v u′ v′ ks cx cy cz = one (first-place s) u v (behind-second s b c u′ v′) (one (second-place s) u′ v′ (the-pair s b c)
    (pair-covered ks ((pair-place s +ᴸ X s b c) (Y s b c)) (Z s b c) (plus-covered ks (pair-place s) (X s b c) (Y s b c) cx cy) cz))
  where
  one : (n : Supply) (u v : Nat) (p : Pairᴸ) → Coveredᵀ ks (observePair p) → Coveredᵀ ks (observePair (unless-zeroᴸ (guard-place n) (distance s b c n u v) p))
  one n u v p h = unless-covered ks (guard-place n) (distance s b c n u v) p
    (plus-covered ks (both-place n) (apartᴸ (x-place n) (X s b c) (numᴸ u)) (apartᴸ (y-place n) (Y s b c) (numᴸ v)) (apart-covered ks (x-place n) (X s b c) u cx) (apart-covered ks (y-place n) (Y s b c) v cy)) h

ask-two-right : (k m : Nat) (s : Supply) (b t c u v u′ v′ : Nat) (δ : Decisions) → ask-two k m s b t c u v u′ v′ δ ≡ search m δ (two-at s b t c u v u′ v′)
ask-two-right k m s b t c u v u′ v′ = solver-right s b t c (behind-both s b c u v u′ v′) (two-reads s b t c u v u′ v′) k m
