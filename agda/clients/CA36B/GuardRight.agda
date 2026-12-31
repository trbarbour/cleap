{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA36B: the guarded query with its solver has the outcome of the ordinary guarded search. Rows,
-- order, repetitions and status, for all numbers, supplies, budgets, fuel and decisions, and whoever helps.
module CA36B.GuardRight where

open import Kics.Base
open import Kics.Bag using (sym; trans; cong; subst)
open import Kics.Runtime hiding (run)
open import Kics.Types
open import Kics.Examples using (_+ᴸ_)
open import Link.Read using (Envᴸ; valueᴸ)
open import Meaning.Demand using (Ctx; Var; nat)
open import Search.Programs using (numᴸ)
open import CA13H.Language using () renaming (Var to Unknown)
open import CA15E.Assignments
open import CA15E.Prune hiding (settle; settle-one; finish)
open import CA15E.Sound using (Each; each-++; Closed; nodes; spared; reference)
open import CA18B.Hints
open import CA18B.Justified
open import CA18B.Numbers using (Worth; WorthC)
open import CA19F.Program using (Point)
open import CA19F.Right using (plus-covered)
open import CA20F.Enough using (InItem; support-reads)
open import CA20F.Judge using (Sure)
open import CA20F.Right using (covered-ends)
open import CA20F.Support using (support)
open import CA35A.Settling using (the-test; X; Y; Z)
open import CA35B.Except
open import CA35B.Guarded using (except-at)
open import CA36B.Forced
open import CA36B.Guard
open import CA36B.Right using (Dead-right; rows-right; work-right; outcome-right)
open import CA36B.Walk

------------------------------------------------------------------------
-- 1. Where x is u and y is v, there is no row.

private
  sum-worth : (e : Assignment) (s : Supply) (a b : Natᴸ) (i j : Nat) → Worth e a i → Worth e b j → Worth e ((s +ᴸ a) b) (i + j)
  sum-worth e s zeroᴸ           b i       j p q = subst (λ i → Worth e b (i + j)) p q
  sum-worth e s (sucᴸ a)        b zero    j p q = ⊥-elim p
  sum-worth e s (sucᴸ a)        b (suc i) j p q = sum-worth e (left (left s)) a b i j p q
  sum-worth e s (choiceᴺ x l r) b i       j p q = by (e x) p
    where
    by : (c : Bool) → WorthC c e l r i → WorthC c e ((s +ᴸ l) b) ((s +ᴸ r) b) (i + j)
    by false p = sum-worth e s l b i j p q
    by true  p = sum-worth e s r b i j p q
  sum-worth e s failᴺ           b i       j p q = ⊥-elim p

  down-worth : (e : Assignment) (s : Supply) (a : Natᴸ) (n : Nat) → Worth e a n → Worth e (one-downᴸ s a) (one-down n)
  down-worth e s zeroᴸ           n       p = cong one-down p
  down-worth e s (sucᴸ a)        zero    p = ⊥-elim p
  down-worth e s (sucᴸ a)        (suc n) p = p
  down-worth e s (choiceᴺ x l r) n       p = by (e x) p
    where
    by : (c : Bool) → WorthC c e l r n → WorthC c e (one-downᴸ s l) (one-downᴸ s r) (one-down n)
    by false = down-worth e s l n
    by true  = down-worth e s r n
  down-worth e s failᴺ           n       p = ⊥-elim p

  less-worth : (e : Assignment) (s : Supply) (a b : Natᴸ) (i j : Nat) → Worth e a i → Worth e b j → Worth e (less-byᴸ s a b) (less-by i j)
  less-worth e s a zeroᴸ           i j       p q = subst (λ j → Worth e a (less-by i j)) q p
  less-worth e s a (sucᴸ b)        i zero    p q = ⊥-elim q
  less-worth e s a (sucᴸ b)        i (suc j) p q = down-worth e (left s) (less-byᴸ (left (left (right s))) a b) (less-by i j) (less-worth e (left (left (right s))) a b i j p q)
  less-worth e s a (choiceᴺ x l r) i j       p q = by (e x) q
    where
    by : (c : Bool) → WorthC c e l r j → WorthC c e (less-byᴸ s a l) (less-byᴸ s a r) (less-by i j)
    by false = less-worth e s a l i j p
    by true  = less-worth e s a r i j p
  less-worth e s a failᴺ           i j       p q = ⊥-elim q

  numeral-worth : (e : Assignment) (n : Nat) → Worth e (numᴸ n) n
  numeral-worth e zero    = refl
  numeral-worth e (suc n) = numeral-worth e n

  itself : (n : Nat) → less-by n n ≡ 0
  itself zero    = refl
  itself (suc n) = trans (less-suc n n) (itself n)
    where
    less-suc : (m n : Nat) → less-by (suc m) (suc n) ≡ less-by m n
    less-suc m zero    = refl
    less-suc m (suc n) = cong one-down (less-suc m n)

  no-distance : (e : Assignment) (s : Supply) (a : Natᴸ) (n : Nat) → Worth e a n → Worth e (apartᴸ s a (numᴸ n)) 0
  no-distance e s a n p = subst (Worth e (apartᴸ s a (numᴸ n))) (cong (λ k → k + k) (itself n))
    (sum-worth e (left s) (less-byᴸ (left (left (right s))) a (numᴸ n)) (less-byᴸ (left (left (right (right s)))) (numᴸ n) a) (less-by n n) (less-by n n) (less-worth e (left (left (right s))) a (numᴸ n) n n p (numeral-worth e n)) (less-worth e (left (left (right (right s)))) (numᴸ n) a n n (numeral-worth e n) p))

  guarded-off : (e : Assignment) (s : Supply) (a : Natᴸ) (p : Pairᴸ) (w : Nat × Nat) → Worth e a 0 → Follows e (observePair (unless-zeroᴸ s a p)) w → ⊥
  guarded-off e s zeroᴸ           p w z f = f
  guarded-off e s (sucᴸ a)        p w z f = z
  guarded-off e s (choiceᴺ x l r) p w z f = by (e x) z f
    where
    by : (c : Bool) → WorthC c e l r 0 → FollowsC c e (observePair (unless-zeroᴸ s l p)) (observePair (unless-zeroᴸ s r p)) w → ⊥
    by false = guarded-off e s l p w
    by true  = guarded-off e s r p w
  guarded-off e s failᴺ           p w z f = f

  -- A row of the whole tree is one of what is behind the test.
  module _ {Γ : Ctx} (γ : Envᴸ Γ) (e : Assignment) {A : Set} (ks : List ID) (T : Tree A) (w : A) where

    reaches        : (o : Left) (us : List (Item Γ)) → Follows e (erase (items-tree γ ks T o us)) w → Follows e T w
    reaches-number : (o : Left) (a : Natᴸ) (us : List (Item Γ)) → Follows e (erase (number-tree γ ks T o a us)) w → Follows e T w
    reaches (just zero)    [] f = subst (λ t → Follows e t w) (plain-erased γ ks T T) f
    reaches (just (suc _)) [] f = ⊥-elim f
    reaches nothing        [] f = ⊥-elim f
    reaches o (unit ∷ us) f = reaches (less-one o) us f
    reaches o (at x ∷ us) f = reaches-number o (valueᴸ x γ) us f
    reaches-number o zeroᴸ           us f = reaches o us f
    reaches-number o (sucᴸ a)        us f = reaches-number (less-one o) a us f
    reaches-number o (choiceᴺ i l r) us f = by (e i) f
      where
      by : (c : Bool) → FollowsC c e (erase (number-tree γ ks T o l us)) (erase (number-tree γ ks T o r us)) w → Follows e T w
      by false = reaches-number o l us
      by true  = reaches-number o r us
    reaches-number o failᴺ           us f = ⊥-elim f

module _ (s : Supply) (b t c u v : Nat) where

  private
    P  = the-point s b t c u v
    γ  = Point.numbers P
    ks = support P
    H  = with-hints s b t c u v ks
    goal = except-at s b t c u v

  -- So once the two are forced, no way that agrees has a row.
  forced-off : (δ : Decisions) → forced (X s b t c) (Y s b t c) u v δ ≡ true → (e : Assignment) → Agrees δ e → (w : Nat × Nat) → Follows e goal w → ⊥
  forced-off δ h e a w f = guarded-off e (at-guard s) (distance s b t c u v) (the-pair s b t c u v) w none (reaches γ e ks (observePair (Point.after P)) w (just t) us g)
    where
    us = items (Point.sum P)
    g : Follows e (erase H) w
    g = subst (λ T → Follows e T w) (sym (hints-gone s b t c u v ks)) f
    r = pays γ e ks (observePair (Point.after P)) (just t) us w g
    none : Worth e (distance s b t c u v) 0
    none = by (snd (snd r))
      where
      X′ = X s b t c
      Y′ = Y s b t c
      by : Makes γ e us (fst r) → Worth e (distance s b t c u v) 0
      by (x , _ , px , (_ , (y , _ , py , _) , _) , _) =
        let p , q = forced-right X′ Y′ u v δ h e a x y px py
        in sum-worth e (at-both s) (apartᴸ (at-x s) X′ (numᴸ u)) (apartᴸ (at-y s) Y′ (numᴸ v)) 0 0
             (no-distance e (at-x s) X′ u (subst (Worth e X′) p px)) (no-distance e (at-y s) Y′ v (subst (Worth e Y′) q py))

  help-right : (h : Help) (k : Nat) → Dead-right (size ks) (key ks) k (stored h) (dead-by h (X s b t c) (Y s b t c) u v) goal
  help-right target-only k δ ()
  help-right when-decided k δ = forced-off δ
  help-right when-known   k δ = forced-off δ

------------------------------------------------------------------------
-- 2. The tree reads the keys of the sum and no others. So their number is fuel enough for a subtree.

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

module _ (h : Help) (k m : Nat) (s : Supply) (b t c u v : Nat) (δ : Decisions) where

  private
    P  = the-point s b t c u v
    γ  = Point.numbers P
    ks = support P
    H  = with-hints s b t c u v ks
    goal = except-at s b t c u v
    X′ = X s b t c
    Y′ = Y s b t c
    Z′ = Z s b t c
    d  = dead-by h X′ Y′ u v
    J  = justified (Point.sum P) t γ (Point.after P) ks
    M  = guard-made h k m s b t c u v δ

    draws : Coveredᴺ ks X′ × Coveredᴺ ks Y′ × Coveredᴺ ks Z′
    draws = by (support-reads P)
      where
      by : Each (InItem ks γ) (items (Point.sum P)) → Coveredᴺ ks X′ × Coveredᴺ ks Y′ × Coveredᴺ ks Z′
      by (x , _ , y , _ , z , _) = x , y , z

    covered : Coveredᵀ ks (erase H)
    covered = from-closed ks H (items-closed ks γ (covered-value ks γ (((((( tt , numeral-covered ks b) , numeral-covered ks t) , numeral-covered ks c) , cx) , cy) , cz)) (observePair (Point.after P)) after (just t) (items (Point.sum P)))
      where
      cx = fst draws
      cy = fst (snd draws)
      cz = snd (snd draws)
      after : Coveredᵀ ks (observePair (Point.after P))
      after = unless-covered ks (at-guard s) (distance s b t c u v) (the-pair s b t c u v)
        (plus-covered ks (at-both s) (apartᴸ (at-x s) X′ (numᴸ u)) (apartᴸ (at-y s) Y′ (numᴸ v)) (apart-covered ks (at-x s) X′ u cx) (apart-covered ks (at-y s) Y′ v cy))
        (pair-covered ks ((at-sum s +ᴸ X′) Y′) Z′ (plus-covered ks (at-sum s) X′ Y′ cx cy) cz)

    sure : Each (Sure (just ks)) (skipped (report-of M))
    sure = each-map (skipped (report-of M)) (λ w i e → is-exhausted _ (covered-ends ks (fuel w) (decisions w) (erase (subtree w)) i (at-most-means (opens (size ks) (key ks) (decisions w)) (fuel w) e)))
      (partsE ks (size ks) (key ks) k (stored h) d (check (size ks) k (nothing-known (size ks)) (bits-given (key ks) δ (vars (size ks)))) m δ H covered)

    all-end : at-most (opens (size ks) (key ks) δ) m ≡ true → exhausted ≡ status (search m δ goal)
    all-end e = subst (λ T → exhausted ≡ status (search m δ T)) (hints-gone s b t c u v ks)
      (is-exhausted _ (covered-ends ks m δ (erase H) covered (at-most-means (opens (size ks) (key ks) δ) m e)))

  -- The outcome of the ordinary guarded search
  guard-right : ask-guard h k m s b t c u v δ ≡ search m δ goal
  guard-right = outcome-right (size ks) (key ks) k (stored h) d goal (help-right s b t c u v h k) m δ H J (hints-gone s b t c u v ks) (at-most (opens (size ks) (key ks) δ) m) ks all-end sure

  -- The rows alone need no evidence about the status.
  guard-rows : found (report-of M) ≡ answers (search m δ goal)
  guard-rows = rows-right (size ks) (key ks) k (stored h) d goal (help-right s b t c u v h k) m δ H J (hints-gone s b t c u v ks)

  -- Nodes touched, and those in skipped subtrees, are together the ordinary ones.
  guard-work : visits (report-of M) + spared (skipped (report-of M)) ≡ nodes m δ goal
  guard-work = work-right (size ks) (key ks) k (stored h) d goal (help-right s b t c u v h k) m δ H J (hints-gone s b t c u v ks)
