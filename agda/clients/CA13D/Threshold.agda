{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA13D, the procedure: the solutions, and those that a budget pays for, as an interval of
-- the number of coins, found with a fixed number of operations. The coin is worth m + 1 for the
-- solutions, and p + 2 for the affordable ones: at a worth of 1 they needn't be an interval that
-- begins at the first solution (CA13D.Controls).
module CA13D.Threshold where

open import Kics.Base
open import Kics.Bag using (sym; trans; cong; subst)
open import Kics.Runtime using (_≤_; ≤-refl; ≤-suc)
open import CA10E.Budgets using (≤-trans)
open import CA13D.Arithmetic
open import CA13D.Draws using (sign; charge; Solves)

data Span : Set where
  none : Span
  span : (first last count : Nat) → Span

Within : Span → Nat → Set
Within none               y = ⊥
Within (span first last _) y = (first ≤ y) × (y ≤ last)

-- The three numbers agree.
Proper : Span → Set
Proper none                    = ⊤
Proper (span first last count) = (first ≤ last) × (first + count ≡ suc last)

upto : Nat → Nat → Span
upto first last = span first last (suc (last - first))

-- The span up to y if y passes the test, and otherwise the other one.
attempt : (Nat → Bool) → Nat → Nat → Span → Span
attempt good first y other = choose (good y) (upto first y) other

-- The fewest coins: what the ones can't pay, rounded up. The most: no more than there are, nor than t holds.
lowest highest : (m t bound : Nat) → Nat
lowest  m t b = roundup (t - b) m
highest m t c = smaller c (quotient t m)

solutions : (m t b c : Nat) → Span
solutions m t b c = attempt (lowest m t b ≤ᵇ_) (lowest m t b) (highest m t c) none

-- What the solution with y coins costs, with t added.
due : (m t b c y : Nat) → Nat
due m t b c y = charge m b c (t - y * suc m) y

passes : (m t b c fuel y : Nat) → Bool
passes m t b c fuel y = (lowest m t b ≤ᵇ y) && (due m t b c y ≤ᵇ (t + fuel))

-- The most coins whose own share of the price the budget covers. The two signs in the price can
-- only take the last two of them away, so three tests settle the end.
reach : (p t b c fuel : Nat) → Nat
reach p t b c fuel = smaller (highest (suc p) t c) (quotient ((t + fuel) - (b + c)) p)

affordable : (p t b c fuel : Nat) → Span
affordable p t b c fuel = attempt good first r (attempt good first (r - 1) (attempt good first (r - 1 - 1) none))
  where
  first = lowest (suc p) t b
  r     = reach p t b c fuel
  good  = passes (suc p) t b c fuel

------------------------------------------------------------------------
-- Which numbers of coins there are at all

Feasible : (m t b c y : Nat) → Set
Feasible m t b c y = (y ≤ c) × (y * suc m ≤ t) × (t ≤ b + y * suc m)

module _ (m t b c : Nat) where

  feasible-to : (y : Nat) → lowest m t b ≤ y → y ≤ highest m t c → Feasible m t b c y
  feasible-to y l h =
    let k , d = smaller-fits c (quotient t m) y h
    in k , quotient-fits t m y d , difference-covers t b (y * suc m) (roundup-covers (t - b) m y l)

  feasible-low : (y : Nat) → Feasible m t b c y → lowest m t b ≤ y
  feasible-low y (k , d , u) = roundup-least (t - b) m y (difference-least t b (y * suc m) u)

  feasible-high : (y : Nat) → Feasible m t b c y → y ≤ highest m t c
  feasible-high y (k , d , u) = smaller-greatest c (quotient t m) y k (quotient-greatest t m y d)

  -- A feasible number of coins is one solution. The difference is taken below its bound.
  solution : (y : Nat) → Feasible m t b c y → Solves m t b c (t - y * suc m) y
  solution y (k , d , u) = difference-least t (y * suc m) b (subst (t ≤_) (+-comm b (y * suc m)) u) , k
    , trans (+-comm (t - y * suc m) (y * suc m)) (restores t (y * suc m) d)

  feasible : (x y : Nat) → Solves m t b c x y → Feasible m t b c y × (x ≡ t - y * suc m)
  feasible x y (l , k , e) = (k , below , above)
    , +-cancel (y * suc m) (trans (+-comm (y * suc m) x) (trans e (sym (restores t (y * suc m) below))))
    where
    below : y * suc m ≤ t
    below = subst (y * suc m ≤_) e (more x (y * suc m))
    above : t ≤ b + y * suc m
    above = subst (_≤ b + y * suc m) e (+-mono x b (y * suc m) (y * suc m) l (≤-refl (y * suc m)))

  -- Every step up from the fewest to the most is a solution, and nothing else is.
  solutions-to : (y : Nat) → Within (solutions m t b c) y → Feasible m t b c y
  solutions-to y = by (lowest m t b ≤ᵇ highest m t c)
    where
    by : (d : Bool) → Within (choose d (upto (lowest m t b) (highest m t c)) none) y → Feasible m t b c y
    by true  (l , h) = feasible-to y l h
    by false ()

  solutions-from : (y : Nat) → Feasible m t b c y → Within (solutions m t b c) y
  solutions-from y f = by (lowest m t b ≤ᵇ highest m t c) (tested (lowest m t b) (highest m t c))
    where
    by : (d : Bool) → Means (lowest m t b) (highest m t c) d → Within (choose d (upto (lowest m t b) (highest m t c)) none) y
    by true  _ = feasible-low y f , feasible-high y f
    by false n = never (highest m t c) (≤-trans (suc (highest m t c)) (lowest m t b) (highest m t c) n
      (≤-trans (lowest m t b) y (highest m t c) (feasible-low y f) (feasible-high y f)))

------------------------------------------------------------------------
-- The price never falls as coins are added, for a coin worth 2 or more

sign-one : (n : Nat) → sign n ≤ 1
sign-one zero    = tt
sign-one (suc n) = tt

sign-mono : (y z : Nat) → y ≤ z → sign y ≤ sign z
sign-mono zero    z       l = tt
sign-mono (suc y) (suc z) l = tt

module _ (p t b c : Nat) where

  -- One coin more adds p + 1 ≥ 1 to the first part, and the ones can take back 1 when they run out.
  due-mono : (y z : Nat) → y ≤ z → due (suc p) t b c y ≤ due (suc p) t b c z
  due-mono y z l = by (splits y z l)
    where
    q = suc (suc p)
    by : (y ≡ z) ⊎ (suc y ≤ z) → due (suc p) t b c y ≤ due (suc p) t b c z
    by (inl e) = reflexive (cong (due (suc p) t b c) e)
    by (inr s) = +-mono (b + c) (b + c) _ _ (≤-refl (b + c))
      (≤-trans (y * suc p + (sign (t - y * q) + sign y)) (y * suc p + (1 + sign z)) _
        (+-mono (y * suc p) (y * suc p) _ _ (≤-refl (y * suc p)) (+-mono (sign (t - y * q)) 1 (sign y) (sign z) (sign-one (t - y * q)) (sign-mono y z l)))
        (subst (_≤ z * suc p + (sign (t - z * q) + sign z)) (arrange (y * suc p ∷ 1 ∷ sign z ∷ []) (# 1 ⊕ # 0 ⊕ # 2) (# 0 ⊕ (# 1 ⊕ # 2)) refl)
          (+-mono (1 + y * suc p) (z * suc p) (sign z) _
            (≤-trans (1 + y * suc p) (suc y * suc p) (z * suc p) (+-mono 1 (suc p) (y * suc p) (y * suc p) tt (≤-refl (y * suc p))) (*-mono (suc p) (suc y) z s))
            (more (sign (t - z * q)) (sign z)))))

------------------------------------------------------------------------
-- The procedure is right: the span holds the affordable solutions and nothing else

Affordable : (m t b c fuel y : Nat) → Set
Affordable m t b c fuel y = Feasible m t b c y × (due m t b c y ≤ t + fuel)

module _ (p t b c fuel : Nat) where
  private
    m = suc p
    low = lowest m t b
    r = reach p t b c fuel

    Judged : Nat → Bool → Set
    Judged y true  = (low ≤ y) × (due m t b c y ≤ t + fuel)
    Judged y false = low ≤ y → due m t b c y ≤ t + fuel → ⊥

    judged : (y : Nat) → Judged y (passes m t b c fuel y)
    judged y = by (low ≤ᵇ y) (due m t b c y ≤ᵇ (t + fuel)) (tested low y) (tested (due m t b c y) (t + fuel))
      where
      by : (d e : Bool) → Means low y d → Means (due m t b c y) (t + fuel) e → Judged y (d && e)
      by true  true  l h = l , h
      by true  false l h = λ _ h′ → never (t + fuel) (≤-trans (suc (t + fuel)) (due m t b c y) (t + fuel) h h′)
      by false _     l h = λ l′ _ → never y (≤-trans (suc y) low y l l′)

    reach-high : r ≤ highest m t c
    reach-high = fst (smaller-fits (highest m t c) (quotient ((t + fuel) - (b + c)) p) r (≤-refl r))

    -- Soundness of one attempt: below an affordable number of coins all others are affordable.
    attempt-to : (y : Nat) (o : Span) → y ≤ r → (z : Nat) → (Within o z → Affordable m t b c fuel z)
               → Within (attempt (passes m t b c fuel) low y o) z → Affordable m t b c fuel z
    attempt-to y o k z other = by (passes m t b c fuel y) (judged y)
      where
      by : (d : Bool) → Judged y d → Within (choose d (upto low y) o) z → Affordable m t b c fuel z
      by true  (l , h) (l′ , u) = feasible-to m t b c z l′ (≤-trans z y _ u (≤-trans y r _ k reach-high))
        , ≤-trans (due m t b c z) (due m t b c y) (t + fuel) (due-mono p t b c z y u) h
      by false n       i        = other i

    -- Completeness of one attempt: if y fails, whatever is affordable lies below it.
    attempt-from : (y : Nat) (o : Span) (z : Nat) → Affordable m t b c fuel z → z ≤ y → (suc z ≤ y → Within o z)
                 → Within (attempt (passes m t b c fuel) low y o) z
    attempt-from y o z (f , a) k other = by (passes m t b c fuel y) (judged y)
      where
      by : (d : Bool) → Judged y d → Within (choose d (upto low y) o) z
      by true  _ = feasible-low m t b c z f , k
      by false n = next (splits z y k)
        where
        next : (z ≡ y) ⊎ (suc z ≤ y) → Within o z
        next (inl e) = ⊥-elim (subst (λ w → low ≤ w → due m t b c w ≤ t + fuel → ⊥) (sym e) n (feasible-low m t b c z f) a)
        next (inr s) = other s

    before : (z y : Nat) → suc z ≤ y → z ≤ y - 1
    before z (suc y) l = l

    lower : (y : Nat) → y - 1 ≤ y
    lower zero    = tt
    lower (suc y) = ≤-suc y y (≤-refl y)

    -- What is affordable leaves the budget no smaller than the bounds; only then is their difference used.
    share : (z : Nat) → Affordable m t b c fuel z → z * suc p ≤ (t + fuel) - (b + c)
    share z (f , a) = ≤-cancel (b + c) (z * suc p) _ (subst ((b + c) + z * suc p ≤_) (sym (restores (t + fuel) (b + c) bounds)) paid)
      where
      signs = sign (t - z * suc m) + sign z
      paid : (b + c) + z * suc p ≤ t + fuel
      paid = ≤-trans ((b + c) + z * suc p) (due m t b c z) (t + fuel)
        (+-mono (b + c) (b + c) (z * suc p) _ (≤-refl (b + c)) (subst (z * suc p ≤_) (+-comm signs (z * suc p)) (more signs (z * suc p)))) a
      bounds : b + c ≤ t + fuel
      bounds = ≤-trans (b + c) ((b + c) + z * suc p) (t + fuel) (subst (b + c ≤_) (+-comm (z * suc p) (b + c)) (more (z * suc p) (b + c))) paid

    within-reach : (z : Nat) → Affordable m t b c fuel z → z ≤ r
    within-reach z a = smaller-greatest (highest m t c) _ z (feasible-high m t b c z (fst a)) (quotient-greatest _ p z (share z a))

    -- Two below the reach the signs are paid for by the two coins that are missing.
    two-below : (z : Nat) → Affordable m t b c fuel z → suc (suc z) ≤ r → due m t b c (r - 1 - 1) ≤ t + fuel
    two-below z a s = by r s (quotient-fits ((t + fuel) - (b + c)) p r
        (snd (smaller-fits (highest m t c) (quotient ((t + fuel) - (b + c)) p) r (≤-refl r))))
      where
      bounds : b + c ≤ t + fuel
      bounds = ≤-trans (b + c) (due m t b c z) (t + fuel)
        (subst (b + c ≤_) (+-comm (z * suc p + (sign (t - z * suc m) + sign z)) (b + c)) (more (z * suc p + (sign (t - z * suc m) + sign z)) (b + c))) (snd a)
      by : (r : Nat) → suc (suc z) ≤ r → r * suc p ≤ (t + fuel) - (b + c) → due m t b c (r - 1 - 1) ≤ t + fuel
      by (suc (suc w)) _ h = subst (due m t b c w ≤_) (restores (t + fuel) (b + c) bounds)
        (+-mono (b + c) (b + c) _ _ (≤-refl (b + c)) (≤-trans (w * suc p + (sign (t - w * suc m) + sign w)) (suc (suc w) * suc p) _
          (subst (_≤ suc (suc w) * suc p) (arrange (w * suc p ∷ sign (t - w * suc m) ∷ sign w ∷ []) (# 1 ⊕ (# 2 ⊕ # 0)) (# 0 ⊕ (# 1 ⊕ # 2)) refl)
            (+-mono (sign (t - w * suc m)) (suc p) (sign w + w * suc p) (suc p + w * suc p) (≤-trans (sign (t - w * suc m)) 1 (suc p) (sign-one (t - w * suc m)) tt)
              (+-mono (sign w) (suc p) (w * suc p) (w * suc p) (≤-trans (sign w) 1 (suc p) (sign-one w) tt) (≤-refl (w * suc p)))))
          h))

  sound : (y : Nat) → Within (affordable p t b c fuel) y → Affordable m t b c fuel y
  sound y = attempt-to r _ (≤-refl r) y (attempt-to (r - 1) _ (lower r) y (attempt-to (r - 1 - 1) none (≤-trans (r - 1 - 1) (r - 1) r (lower (r - 1)) (lower r)) y λ ()))

  complete : (y : Nat) → Affordable m t b c fuel y → Within (affordable p t b c fuel) y
  complete y a = attempt-from r _ y a (within-reach y a) λ s →
    attempt-from (r - 1) _ y a (before y r s) λ s′ → last (before y (r - 1) s′) (twice-before r s′)
    where
    twice-before : (r : Nat) → suc y ≤ r - 1 → suc (suc y) ≤ r
    twice-before (suc r) l = l
    last : y ≤ r - 1 - 1 → suc (suc y) ≤ r → Within (attempt (passes m t b c fuel) low (r - 1 - 1) none) y
    last l s = by (passes m t b c fuel (r - 1 - 1)) (judged (r - 1 - 1))
      where
      from-low : low ≤ y
      from-low = feasible-low m t b c y (fst a)
      by : (d : Bool) → Judged (r - 1 - 1) d → Within (choose d (upto low (r - 1 - 1)) none) y
      by true  _ = from-low , l
      by false n = n (≤-trans low y (r - 1 - 1) from-low l) (two-below y a s)

  -- Two solutions of one price are both in or both out.
  ties : (y z : Nat) → Within (affordable p t b c fuel) y → Feasible m t b c z → due m t b c y ≡ due m t b c z → Within (affordable p t b c fuel) z
  ties y z i f e = complete z (f , subst (_≤ t + fuel) e (snd (sound y i)))

  -- The number of solutions is the count that is reported.
  proper : Proper (affordable p t b c fuel)
  proper = step r _ (step (r - 1) _ (step (r - 1 - 1) none tt))
    where
    step : (y : Nat) (o : Span) → Proper o → Proper (attempt (passes m t b c fuel) low y o)
    step y o w = by (passes m t b c fuel y) (judged y)
      where
      by : (d : Bool) → Judged y d → Proper (choose d (upto low y) o)
      by true  (l , _) = l , trans (+-suc low (y - low)) (cong suc (restores y low l))
      by false _       = w
