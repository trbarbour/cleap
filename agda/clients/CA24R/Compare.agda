{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA24R, the theorems. CA23F's lower number is never less than CA22I's, and CA22I's upper
-- number is never more than CA23F's, at every fuel and for every covered plan. CA22I's interval
-- is never strictly inside CA23F's. The other way round it depends on the upper numbers. The
-- final number is between the two better ends. CA23F never starts the solver more often.
module CA24R.Compare where

open import Kics.Base
open import Agda.Builtin.Nat using (_*_)
open import Kics.Bag using (sym ; trans ; cong ; subst)
open import Kics.Runtime using (ID ; Tree ; Decisions ; decided ; ret ; fail ; choice ; search ; status ; Exhausted ; _≤_)
open import CA14C.Program
open import CA14C.Project using (size)
open import CA18D.Word using (need)
open import CA19B.Told using (solved)
open import CA19B.Plan using (Plan ; Route ; block ; split ; tree)
open import CA19B.Table using (follow ; power)
open import CA20C.Assign using (assigned ; result-under ; runs ; runs-tree)
open import CA20C.Ends
open import CA20C.Order using (assignments)
open import CA20C.Partition using (Covers ; CoversC ; Asks-only ; covers)
open import CA20D.Account
open import CA20D.InPlace using (runtime)
open import CA15C.Finite using () renaming (size to size′)
open import CA21E.Fates using (winning ; tally ; count) renaming (two^ to two^′ ; weight to weight′)
open import CA22D.Priced using (Price ; PriceC ; block-price ; owing ; unpaid-ends ; paid-ends ; size-halted ; All-halted)
open import CA22D.Stands using (halted-routes)
open import CA22I.Bounds using (Marked ; sure ; possible ; marked ; later ; some ; feasible ; checked ; checkedC ; plain ; if-true) renaming (least to least-of ; most to most-of ; two^ to two^ᵢ ; weight to weightᵢ)
open import CA22I.Exact using (checked-nested ; tighter ; succeeds) renaming (settled to settledᵢ ; final to finalᵢ ; in-checked to in-checkedᵢ)
open import CA23F.Interval using (Bounds ; _to_ ; least ; most ; _⊕_ ; exactly ; if-some ; asked ; fill ; tagged ; taggedC ; sum ; bounds-of ; all-rows ; per-row)
open import CA23F.Numbers
open import CA23F.Sound using (Inside ; in-interval)
open import CA23F.Truth using (final ; has-result ; block-count)
open import CA24R.Both

private variable
  A : Set

------------------------------------------------------------------------
-- 1. Sums over the two sides of a split

private
  two : {a a′ b b′ : Nat} → a ≡ a′ → b ≡ b′ → (a to b) ≡ (a′ to b′)
  two refl refl = refl

  same-power : (k : Nat) → two^ᵢ k ≡ two^′ k
  same-power zero    = refl
  same-power (suc k) = cong (_* 2) (same-power k)

module _ (m : Nat) (ws : Keys m) where

  private
    S : Nat → Decisions → Route → Plan A → Bounds
    S f δ π p = sum m ws (tagged m ws f δ π p)

    I : Nat → Decisions → Plan A → Bounds
    I f δ p = by-prefix m ws f δ p

    of-marks : Decisions → List (Marked A) → Bounds
    of-marks δ es = least-of m ws δ es to most-of m ws δ es

    sum-++ : (xs ys : List (Item A × Nat)) → sum m ws (xs ++ ys) ≡ sum m ws xs ⊕ sum m ws ys
    sum-++ []       ys = refl
    sum-++ (x ∷ xs) ys = trans (cong (bounds-of m ws x ⊕_) (sum-++ xs ys)) (two (sym (+-assoc (least (bounds-of m ws x)) _ _)) (sym (+-assoc (most (bounds-of m ws x)) _ _)))

    marks-++ : (δ : Decisions) (es fs : List (Marked A)) → of-marks δ (es ++ fs) ≡ of-marks δ es ⊕ of-marks δ fs
    marks-++ δ []             fs = refl
    marks-++ δ ((b , e) ∷ es) fs = trans (cong ((sure (snd e) (weightᵢ m ws δ e) to possible b (snd e) (weightᵢ m ws δ e)) ⊕_) (marks-++ δ es fs))
      (two (sym (+-assoc (sure (snd e) (weightᵢ m ws δ e)) _ _)) (sym (+-assoc (possible b (snd e) (weightᵢ m ws δ e)) _ _)))

    marks-later : (δ : Decisions) (i : ID) (b : Bool) (es : List (Marked A)) → of-marks δ (map (later i b) es) ≡ of-marks ((i , b) ∷ δ) es
    marks-later δ i b []             = refl
    marks-later δ i b ((c , e) ∷ es) = cong ((sure (snd e) (weightᵢ m ws ((i , b) ∷ δ) e) to possible c (snd e) (weightᵢ m ws ((i , b) ∷ δ) e)) ⊕_) (marks-later δ i b es)

    marks-sides : (δ : Decisions) (i : ID) (es fs : List (Marked A)) → of-marks δ (map (later i false) es ++ map (later i true) fs) ≡ of-marks ((i , false) ∷ δ) es ⊕ of-marks ((i , true) ∷ δ) fs
    marks-sides δ i es fs = trans (marks-++ δ (map (later i false) es) _) (join (marks-later δ i false es) (marks-later δ i true fs))
      where
      join : {a b c d : Bounds} → a ≡ b → c ≡ d → a ⊕ c ≡ b ⊕ d
      join refl refl = refl

------------------------------------------------------------------------
-- 2. A stopped block

    -- Without a unit nothing of it is drawn.
    first-stop  : (c : Nat) (δ : Decisions) (t : Tree A) → Price (suc c) δ t → ends 0 δ t ≡ ([] , halted) ∷ []
    first-stopC : (o : Maybe Bool) (c : Nat) (δ : Decisions) (i : ID) (l r : Tree A) → PriceC o (suc c) δ i l r → endsC o 0 δ i l r ≡ ([] , halted) ∷ []
    first-stop c δ (ret v)        ()
    first-stop c δ fail           ()
    first-stop c δ (choice i l r) p = first-stopC (decided i δ) c δ i l r p
    first-stopC (just false) c δ i l r p = first-stop c δ l p
    first-stopC (just true)  c δ i l r p = first-stop c δ r p
    first-stopC nothing      c δ i l r p = refl

    owes : (c f r : Nat) → left-to-pay c f ≡ just r → (owing c f ≡ true) × Σ Nat λ d → c ≡ suc d
    owes zero    f       r ()
    owes (suc c) zero    r e = refl , (c , refl)
    owes (suc c) (suc f) r e = fst (owes c f r e) , (c , refl)

    -- CA22I's upper number without a unit is CA23F's, at any unit.
    unpaid : (δ : Decisions) (n : Nat) (ks : Keys n) (gs : Guards n) (g : Bits n → A) (d : Nat) → need n δ ks ≡ suc d
           → most (I 0 δ (block n ks gs g)) ≡ most (if-some (solved n δ ks gs) (0 to all-rows m ws δ))
    unpaid δ n ks gs g d e = trans (cong (λ es → most-of m ws δ (marked (feasible n ks gs) δ es)) (first-stop d δ (program n ks gs g) (subst (λ c → Price c δ (program n ks gs g)) e (block-price n ks gs g δ))))
      (trans (+-zero _) (trans (cong (if-true (some (solved n δ ks gs))) (same-power (need m δ ws))) (go (solved n δ ks gs))))
      where
      go : (xs : List (Bits n)) → if-true (some xs) (all-rows m ws δ) ≡ most (if-some xs (0 to all-rows m ws δ))
      go []      = refl
      go (_ ∷ _) = refl

    more-paid : (δ : Decisions) (p : Plan A) → Covers m ws δ (tree p) → (f : Nat) → most (I f δ p) ≤ most (I 0 δ p)
    more-paid δ p c zero    = ≤-refl (most (I 0 δ p))
    more-paid δ p c (suc f) = ≤-trans (most (I (suc f) δ p)) (most (I f δ p)) _ (snd (checked-nested m ws f δ p c)) (more-paid δ p c f)

    none-sure : (φ : Decisions → Bool) (δ : Decisions) (es : List (End A)) → All-halted es → least-of m ws δ (marked φ δ es) ≡ 0
    none-sure φ δ []                  h        = refl
    none-sure φ δ ((r , won _) ∷ es)  (() , _)
    none-sure φ δ ((r , lost) ∷ es)   (() , _)
    none-sure φ δ ((r , halted) ∷ es) (_ , h)  = none-sure φ δ es h

    upper-of : {X : Set} (xs : List X) (w w′ r : Nat) → most (if-some xs (w to r)) ≡ most (if-some xs (w′ to r))
    upper-of []      w w′ r = refl
    upper-of (_ ∷ _) w w′ r = refl

    -- CA23F's bounds for a stopped block, and for a finished one
    stopped-is : (f r : Nat) (δ : Decisions) (π : Route) (n : Nat) (ks : Keys n) (gs : Guards n) (g : Bits n → A) → left-to-pay (need n δ ks) f ≡ just r
               → S f δ π (block n ks gs g) ≡ if-some (solved n δ ks gs) (per-row m ws n δ ks to all-rows m ws δ)
    stopped-is f r δ π n ks gs g e = trans (cong (λ o → sum m ws (map (_, per-row m ws n δ ks) (settle o δ π n ks gs g))) e) (two (+-zero _) (+-zero _))

    finished-is : (f : Nat) (δ : Decisions) (π : Route) (n : Nat) (ks : Keys n) (gs : Guards n) (g : Bits n → A) → left-to-pay (need n δ ks) f ≡ nothing
                → S f δ π (block n ks gs g) ≡ exactly (winning (count m ws f δ (program n ks gs g)))
    finished-is f δ π n ks gs g e = trans (cong (λ o → sum m ws (map (_, per-row m ws n δ ks) (settle o δ π n ks gs g))) e) (two same same)
      where
      same : size (map g (solved n δ ks gs)) * per-row m ws n δ ks + 0 ≡ winning (count m ws f δ (program n ks gs g))
      same = trans (+-zero _) (trans (cong (_* per-row m ws n δ ks) (size-map g (solved n δ ks gs))) (sym (block-count m ws n f δ ks gs g e)))

    -- CA22I's lower number is CA21E's count of winners, whatever the marks are.
    winners : (δ : Decisions) (es : List (End A)) → least-of m ws δ (plain es) ≡ winning (tally m ws δ es)
    winners δ []                  = refl
    winners δ ((r , won v) ∷ es)  = plus (same-power (need m (follow δ r) ws)) (winners δ es)
    winners δ ((r , lost) ∷ es)   = winners δ es
    winners δ ((r , halted) ∷ es) = winners δ es

    paid-exhausts : (f : Nat) (δ : Decisions) (n : Nat) (ks : Keys n) (gs : Guards n) (g : Bits n → A) → left-to-pay (need n δ ks) f ≡ nothing → Exhausted (status (search f δ (program n ks gs g)))
    paid-exhausts f δ n ks gs g e = subst (λ o → Exhausted (status o)) (sym (runtime (block n ks gs g) f δ [])) (subst (λ o → Exhausted (status (told-by (settle o δ [] n ks gs g)))) (sym e) tt)

------------------------------------------------------------------------
-- 3. The two comparisons

  -- `b` is below at the lower end, and not above at the upper end.
  Crosses : Bounds → Bounds → Set
  Crosses b c = (least b ≤ least c) × (most b ≤ most c)

  private
    crosses-at : {b b′ c c′ : Bounds} → b ≡ b′ → c ≡ c′ → Crosses b′ c′ → Crosses b c
    crosses-at refl refl h = h

    crosses-⊕ : (b b′ c c′ : Bounds) → Crosses b c → Crosses b′ c′ → Crosses (b ⊕ b′) (c ⊕ c′)
    crosses-⊕ (a to b) (a′ to b′) (c to d) (c′ to d′) (p , q) (p′ , q′) = ≤-plus a c a′ c′ p p′ , ≤-plus b d b′ d′ q q′

  -- The prefixes' interval against the block's
  crossing : (f : Nat) (δ : Decisions) (π : Route) (p : Plan A) → Covers m ws δ (tree p) → Crosses (I f δ p) (S f δ π p)
  crossing f δ π (block n ks gs g) c = go (left-to-pay (need n δ ks) f) refl
    where
    p = block n ks gs g
    go : (o : Maybe Nat) → left-to-pay (need n δ ks) f ≡ o → Crosses (I f δ p) (S f δ π p)
    go nothing  e = crosses-at {b = I f δ p} refl (finished-is f δ π n ks gs g e)
      ( ≤-same (trans (fst (tighter m ws f δ p)) (winners δ (ends f δ (program n ks gs g))))
      , ≤-trans (most (I f δ p)) _ _ (snd (tighter m ws f δ p)) (≤-same (trans (sym (settledᵢ m ws f δ (program n ks gs g) (paid-exhausts f δ n ks gs g e))) (winners δ (ends f δ (program n ks gs g))))) )
    go (just r) e = let o , (d , k) = owes (need n δ ks) f r e in crosses-at {b = I f δ p} refl (stopped-is f r δ π n ks gs g e)
      ( subst (_≤ least (if-some (solved n δ ks gs) (per-row m ws n δ ks to all-rows m ws δ))) (sym (none-sure (feasible n ks gs) δ _ (fst (unpaid-ends (need n δ ks) f δ (program n ks gs g) (block-price n ks gs g δ) o)))) tt
      , ≤-trans (most (I f δ p)) (most (I 0 δ p)) _ (more-paid δ p c f) (≤-same (trans (unpaid δ n ks gs g d k) (upper-of (solved n δ ks gs) 0 (per-row m ws n δ ks) (all-rows m ws δ)))) )
  crossing {A} f δ π (split i p q) c = go (decided i δ) f c
    where
    go : (o : Maybe Bool) (f : Nat) → CoversC o m ws δ i (tree p) (tree q) → Crosses (of-marks δ (checkedC o f δ i p q)) (sum m ws (taggedC m ws o f δ π i p q))
    go (just false) f       c           = crossing f δ _ p c
    go (just true)  f       c           = crossing f δ _ q c
    go nothing      zero    c           = tt , ≤-same (cong (_+ 0) (same-power (need m δ ws)))
    go nothing      (suc f) (n , a , b) = crosses-at (marks-sides δ i (checked f _ p) (checked f _ q)) (sum-++ (tagged m ws f _ _ p) _)
      (crosses-⊕ (I f _ p) (I f _ q) (S f _ (π ▹ (i , false)) p) (S f _ (π ▹ (i , true)) q) (crossing f _ _ p a) (crossing f _ _ q b))

  private
    ≤-both : (a b : Nat) → a ≤ b → b ≤ a → a ≡ b
    ≤-both zero    zero    p q = refl
    ≤-both (suc a) (suc b) p q = cong suc (≤-both a b p q)

    -- If two sums agree and no part is larger, the parts agree.
    parts : (a b c d : Nat) → a ≤ c → b ≤ d → a + b ≡ c + d → (a ≡ c) × (b ≡ d)
    parts a b c d p q e = ≤-both a c p (cancel c a b d q (subst (λ s → c + d ≤ s) (sym e) (≤-refl (c + d))))
                        , ≤-both b d q (cancel d b a c p (subst (λ s → d + c ≤ s) (+-comm a b) (subst (λ s → d + c ≤ s) (sym e) (≤-same (+-comm d c)))))
      where
      cancel : (c a b d : Nat) → b ≤ d → c + d ≤ a + b → c ≤ a
      cancel zero    a       b d q h = tt
      cancel (suc c) (suc a) b d q h = cancel c a b d q h
      cancel (suc c) zero    b d q h = ⊥-elim (too-many (c + d) (≤-trans (suc (c + d)) d (c + d) (≤-trans (suc (c + d)) b d h q) (subst (d ≤_) (+-comm d c) (≤-more d c))))
        where
        too-many : (n : Nat) → suc n ≤ n → ⊥
        too-many (suc n) p = too-many n p

    counts-one : (k : Nat) → 1 ≤ two^′ k
    counts-one zero    = tt
    counts-one (suc k) = go (two^′ k) (counts-one k)
      where
      go : (a : Nat) → 1 ≤ a → 1 ≤ a * 2
      go (suc a) p = tt

    at-one-row : {X : Set} (xs : List X) (b : Bounds) (w r : Nat) → 1 ≤ w → least b ≡ 0 → most b ≤ most (if-some xs (w to r)) → least b ≡ least (if-some xs (w to r)) → b ≡ if-some xs (w to r)
    at-one-row []       b w       r p z q e = two z (≤-both (most b) 0 q tt)
    at-one-row (x ∷ xs) b (suc w) r p z q e = ⊥-elim (off (trans (sym z) e))
      where
      off : 0 ≡ suc w → ⊥
      off ()

  -- CA22I's interval is never strictly inside: if the lower numbers agree, all agrees. A block
  -- whose prefixes lower the upper number has a winner, and this raises CA23F's lower number.
  same-lower : (f : Nat) (δ : Decisions) (π : Route) (p : Plan A) → Covers m ws δ (tree p) → least (I f δ p) ≡ least (S f δ π p) → I f δ p ≡ S f δ π p
  same-lower f δ π (block n ks gs g) c = go (left-to-pay (need n δ ks) f) refl
    where
    p = block n ks gs g
    C = crossing f δ π p c
    go : (o : Maybe Nat) → left-to-pay (need n δ ks) f ≡ o → least (I f δ p) ≡ least (S f δ π p) → I f δ p ≡ S f δ π p
    go nothing  e h = two h (≤-both _ _ (snd C) (≤-trans (most (S f δ π p)) (least (I f δ p)) (most (I f δ p)) (≤-same (trans (cong most (finished-is f δ π n ks gs g e)) (trans (sym (cong least (finished-is f δ π n ks gs g e))) (sym h)))) (ordered f)))
      where
      ordered : (f : Nat) → least (I f δ p) ≤ most (I f δ p)
      ordered f = let a , b = in-checkedᵢ m ws f δ p c in ≤-trans (least (I f δ p)) (finalᵢ m ws δ (tree p)) (most (I f δ p)) a b
    go (just r) e h = let q = stopped-is f r δ π n ks gs g e in
      trans (at-one-row (solved n δ ks gs) (I f δ p) (per-row m ws n δ ks) (all-rows m ws δ) (counts-one (need m (fill n δ ks) ws))
        (none-sure (feasible n ks gs) δ _ (fst (unpaid-ends (need n δ ks) f δ (program n ks gs g) (block-price n ks gs g δ) (fst (owes (need n δ ks) f r e)))))
        (subst (λ b → most (I f δ p) ≤ most b) q (snd C)) (trans h (cong least q))) (sym q)
  same-lower {A} f δ π (split i p q) c = go (decided i δ) f c
    where
    go : (o : Maybe Bool) (f : Nat) → CoversC o m ws δ i (tree p) (tree q) → least (of-marks δ (checkedC o f δ i p q)) ≡ least (sum m ws (taggedC m ws o f δ π i p q)) → of-marks δ (checkedC o f δ i p q) ≡ sum m ws (taggedC m ws o f δ π i p q)
    go (just false) f       c           h = same-lower f δ _ p c h
    go (just true)  f       c           h = same-lower f δ _ q c h
    go nothing      zero    c           h = two refl (cong (_+ 0) (same-power (need m δ ws)))
    go nothing      (suc f) (n , a , b) h =
      let l = marks-sides δ i (checked f _ p) (checked f _ q) ; r = sum-++ (tagged m ws f _ (π ▹ (i , false)) p) (tagged m ws f _ (π ▹ (i , true)) q)
          u , v = parts (least (I f _ p)) (least (I f _ q)) (least (S f _ (π ▹ (i , false)) p)) (least (S f _ (π ▹ (i , true)) q)) (fst (crossing f _ _ p a)) (fst (crossing f _ _ q b)) (trans (sym (cong least l)) (trans h (cong least r)))
      in trans l (trans (join (same-lower f _ _ p a u) (same-lower f _ _ q b v)) (sym r))
      where
      join : {a b c d : Bounds} → a ≡ b → c ≡ d → a ⊕ c ≡ b ⊕ d
      join refl refl = refl

  -- A stopped block with no unit paid: only the lower numbers differ, so CA23F's interval lies inside.
  inside-unpaid : (δ : Decisions) (n : Nat) (ks : Keys n) (gs : Guards n) (g : Bits n → A) (r : Nat) → left-to-pay (need n δ ks) 0 ≡ just r
                → Inside (by-block m ws 0 δ (block n ks gs g)) (by-prefix m ws 0 δ (block n ks gs g))
  inside-unpaid δ n ks gs g r e = let o , (d , k) = owes (need n δ ks) 0 r e in
      ≤-trans (least (I 0 δ (block n ks gs g))) 0 _ (≤-same (none-sure (feasible n ks gs) δ _ (fst (unpaid-ends (need n δ ks) 0 δ (program n ks gs g) (block-price n ks gs g δ) o)))) tt
    , ≤-same (trans (cong most (stopped-is 0 r δ [] n ks gs g e)) (trans (upper-of (solved n δ ks gs) _ 0 (all-rows m ws δ)) (sym (unpaid δ n ks gs g d k))))

  -- So a block with one open key is never a counterexample.
  one-open-key : (f : Nat) (δ : Decisions) (n : Nat) (ks : Keys n) (gs : Guards n) (g : Bits n → A) (r : Nat) → need n δ ks ≡ 1 → left-to-pay (need n δ ks) f ≡ just r
               → Inside (by-block m ws f δ (block n ks gs g)) (by-prefix m ws f δ (block n ks gs g))
  one-open-key zero    δ n ks gs g r k e = inside-unpaid δ n ks gs g r e
  one-open-key (suc f) δ n ks gs g r k e = ⊥-elim (off (trans (sym (cong (λ c → left-to-pay c (suc f)) k)) e))
    where
    off : {r : Nat} → nothing ≡ just r → ⊥
    off ()

------------------------------------------------------------------------
-- 4. For a run

module _ {A : Set} (m : Nat) (ws : Keys m) (δ : Decisions) (p : Plan A) (asks : Asks-only m ws δ p) (f : Nat) where

  private
    c : Covers m ws δ (tree p)
    c = covers m ws δ p asks

  -- The block's lower number is at least as good.
  lower-end : least (by-prefix m ws f δ p) ≤ least (by-block m ws f δ p)
  lower-end = fst (crossing m ws f δ [] p c)

  -- The prefixes' upper number is at least as good.
  upper-end : most (by-prefix m ws f δ p) ≤ most (by-block m ws f δ p)
  upper-end = snd (crossing m ws f δ [] p c)

  -- The block's interval lies in the other one if the upper numbers agree. The prefixes'
  -- interval lies in the other one only if both are the same.
  block-inside : most (by-block m ws f δ p) ≡ most (by-prefix m ws f δ p) → Inside (by-block m ws f δ p) (by-prefix m ws f δ p)
  block-inside e = lower-end , ≤-same e

  prefix-inside : Inside (by-prefix m ws f δ p) (by-block m ws f δ p) → by-prefix m ws f δ p ≡ by-block m ws f δ p
  prefix-inside (a , _) = same-lower m ws f δ [] p c (same (least (by-prefix m ws f δ p)) (least (by-block m ws f δ p)) lower-end a)
    where
    same : (a b : Nat) → a ≤ b → b ≤ a → a ≡ b
    same zero    zero    p q = refl
    same (suc a) (suc b) p q = cong suc (same a b p q)

  -- CA22I's final number is CA23F's.
  same-final : finalᵢ m ws δ (tree p) ≡ final m ws δ p
  same-final = same-size (λ ρ → succeeds (runs (assigned m ws δ ρ) (tree p))) (λ ρ → has-result (result-under (assigned m ws δ ρ) p))
    (λ ρ → trans (cong succeeds (runs-tree (assigned m ws δ ρ) p)) (same-test (result-under (assigned m ws δ ρ) p))) (assignments m ws δ)
    where
    same-test : (r : Maybe A) → succeeds r ≡ has-result r
    same-test (just _) = refl
    same-test nothing  = refl
    same-size : (P Q : Bits m → Bool) → ((ρ : Bits m) → P ρ ≡ Q ρ) → (ρs : List (Bits m)) → size (select P ρs) ≡ size (select Q ρs)
    same-size P Q h []       = refl
    same-size P Q h (ρ ∷ ρs) = trans (cong (λ b → size (keep-if b ρ (select P ρs))) (h ρ)) (go (Q ρ))
      where
      go : (b : Bool) → size (keep-if b ρ (select P ρs)) ≡ size (keep-if b ρ (select Q ρs))
      go true  = cong suc (same-size P Q h ρs)
      go false = same-size P Q h ρs

  -- The final number is between the two better ones, and they lie in both intervals.
  between : Inside (exactly (final m ws δ p)) (together m ws f δ p)
  between = fst (in-interval m ws δ p asks f) , subst (_≤ most (by-prefix m ws f δ p)) same-final (snd (in-checkedᵢ m ws f δ p c))

  in-both : Inside (together m ws f δ p) (by-block m ws f δ p) × Inside (together m ws f δ p) (by-prefix m ws f δ p)
  in-both = (≤-refl (least (by-block m ws f δ p)) , upper-end) , (lower-end , ≤-refl (most (by-prefix m ws f δ p)))

------------------------------------------------------------------------
-- 5. Starts of the solver

private
  -- One start for each halted end, and none for any other
  starts-at : (φ : Decisions → Bool) (δ : Decisions) (es : List (End A)) → starts (at-ends φ δ es) ≡ size′ (halted-routes es)
  starts-at φ δ []                  = refl
  starts-at φ δ ((r , won _) ∷ es)  = starts-at φ δ es
  starts-at φ δ ((r , lost) ∷ es)   = starts-at φ δ es
  starts-at φ δ ((r , halted) ∷ es) = trans (one-start (φ (follow δ r))) (cong suc (starts-at φ δ es))
    where
    one-start : (b : Bool) → starts (question b and-then at-ends φ δ es) ≡ suc (starts (at-ends φ δ es))
    one-start true  = refl
    one-start false = refl

  owing-is : (c f r : Nat) → left-to-pay c f ≡ just r → owing c f ≡ true
  owing-is zero    f       r ()
  owing-is (suc c) zero    r e = refl
  owing-is (suc c) (suc f) r e = owing-is c f r e

  positive : (k : Nat) → 1 ≤ power k
  positive zero    = tt
  positive (suc k) = ≤-trans 1 (power k) (power k + power k) (positive k) (≤-more (power k) (power k))

  one-question : (b : Bool) → starts (question b) ≡ 1
  one-question true  = refl
  one-question false = refl

-- A stopped block with `f` units paid: 2 to the power of `f` for the prefixes, and one for the block
prefix-starts : (f r : Nat) (δ : Decisions) (n : Nat) (ks : Keys n) (gs : Guards n) → left-to-pay (need n δ ks) f ≡ just r → starts (prefix-work f δ n ks gs) ≡ power f
prefix-starts f r δ n ks gs e = let h , s = unpaid-ends (need n δ ks) f δ (program n ks gs λ _ → tt) (block-price n ks gs (λ _ → tt) δ) (owing-is (need n δ ks) f r e) in
  trans (starts-at (feasible n ks gs) δ es) (trans (size-halted es h) s)
  where
  es = ends f δ (program n ks gs λ _ → tt)

-- A finished block asks nothing in either way.
no-starts : (f : Nat) (δ : Decisions) (n : Nat) (ks : Keys n) (gs : Guards n) → left-to-pay (need n δ ks) f ≡ nothing
          → (starts (prefix-work f δ n ks gs) ≡ 0) × (starts (block-work f δ n ks gs) ≡ 0)
no-starts f δ n ks gs e = trans (starts-at (feasible n ks gs) δ (ends f δ t)) (cong size′ (paid-ends (need n δ ks) f δ t (block-price n ks gs (λ _ → tt) δ) (not-owing (need n δ ks) f e)))
                        , cong (λ o → starts (if-stopped o (question (feasible n ks gs δ)))) e
  where
  t = program n ks gs λ _ → tt
  not-owing : (c f : Nat) → left-to-pay c f ≡ nothing → owing c f ≡ false
  not-owing zero    f       e = refl
  not-owing (suc c) zero    ()
  not-owing (suc c) (suc f) e = not-owing c f e

block-starts : (f r : Nat) (δ : Decisions) (n : Nat) (ks : Keys n) (gs : Guards n) → left-to-pay (need n δ ks) f ≡ just r → starts (block-work f δ n ks gs) ≡ 1
block-starts f r δ n ks gs e = trans (cong (λ o → starts (if-stopped o (question (feasible n ks gs δ)))) e) (one-question (feasible n ks gs δ))

fewer-starts : (f : Nat) (δ : Decisions) (p : Plan A) → starts (work-by-block f δ p) ≤ starts (work-by-prefix f δ p)
fewer-starts f δ (block n ks gs g) = go (left-to-pay (need n δ ks) f) refl
  where
  go : (o : Maybe Nat) → left-to-pay (need n δ ks) f ≡ o → starts (if-stopped o (question (feasible n ks gs δ))) ≤ starts (prefix-work f δ n ks gs)
  go nothing  e = tt
  go (just r) e = subst (_≤ starts (prefix-work f δ n ks gs)) (sym (one-question (feasible n ks gs δ))) (subst (1 ≤_) (sym (prefix-starts f r δ n ks gs e)) (positive f))
fewer-starts f δ (split i p q) = go (decided i δ) f
  where
  go : (o : Maybe Bool) (f : Nat) → starts (alongC (λ n f δ ks gs → block-work f δ n ks gs) o f δ i p q) ≤ starts (alongC (λ n f δ ks gs → prefix-work f δ n ks gs) o f δ i p q)
  go (just false) f       = fewer-starts f δ p
  go (just true)  f       = fewer-starts f δ q
  go nothing      zero    = tt
  go nothing      (suc f) = ≤-plus (starts (work-by-block f ((i , false) ∷ δ) p)) (starts (work-by-prefix f ((i , false) ∷ δ) p)) (starts (work-by-block f ((i , true) ∷ δ) q)) (starts (work-by-prefix f ((i , true) ∷ δ) q)) (fewer-starts f _ p) (fewer-starts f _ q)

-- The number for the blocks is the one that CA23F reports.
as-asked : (f : Nat) (δ : Decisions) (π : Route) (p : Plan A) → starts (work-by-block f δ p) ≡ asked (account f δ π p)
as-asked f δ π (block n ks gs g) = go (left-to-pay (need n δ ks) f)
  where
  go : (o : Maybe Nat) → starts (if-stopped o (question (feasible n ks gs δ))) ≡ asked (settle o δ π n ks gs g)
  go nothing  = refl
  go (just _) = one-question (feasible n ks gs δ)
as-asked f δ π (split i p q) = go (decided i δ) f
  where
  asked-++ : (is js : Account _) → asked (is ++ js) ≡ asked is + asked js
  asked-++ []       js = refl
  asked-++ (i ∷ is) js = trans (cong (_ +_) (asked-++ is js)) (sym (+-assoc _ (asked is) (asked js)))
  go : (o : Maybe Bool) (f : Nat) → starts (alongC (λ n f δ ks gs → block-work f δ n ks gs) o f δ i p q) ≡ asked (accountC o f δ π i p q)
  go (just false) f       = as-asked f δ _ p
  go (just true)  f       = as-asked f δ _ q
  go nothing      zero    = refl
  go nothing      (suc f) = trans (plus (as-asked f _ _ p) (as-asked f _ _ q)) (sym (asked-++ (account f _ _ p) _))
