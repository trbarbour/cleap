{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA28B, two searches for the first budget at which a status is lost. `knows k` says
-- whether the reply with the budget k tells the status. The reference asks 0, 1, 2 and so on
-- up to a limit. The other one halves.
--
-- For its first loss the reference needs one fact: nothing changes above the limit. That what
-- is lost stays lost is needed for all larger budgets, and for halving.
module CA28B.Search where

open import Kics.Base
open import Kics.Bag using (sym; trans; cong; subst)
open import Kics.Runtime using (_≤_; ≤-refl; ≤-suc)
open import CA15E.Prune using (at-most)
open import CA25A.Twins using (count-of)

data Loss : Set where
  never : Loss
  from  : Nat → Loss

-- What an answer means, for all budgets
First : (Nat → Bool) → Loss → Set
First knows never    = (k : Nat) → knows k ≡ true
First knows (from j) = ((k : Nat) → suc k ≤ j → knows k ≡ true) × ((k : Nat) → j ≤ k → knows k ≡ false)

------------------------------------------------------------------------
-- 1. The programs

module _ (knows : Nat → Bool) where

  private
    pick : {A : Set} → Bool → A → A → A
    pick true  x y = x
    pick false x y = y

  -- `steps` more budgets after this one
  scan-on : (steps j : Nat) → Loss
  scan-on zero    j = pick (knows j) never (from j)
  scan-on (suc n) j = pick (knows j) (scan-on n (suc j)) (from j)

  scan : (limit : Nat) → Loss
  scan limit = scan-on limit 0

  power : Nat → Nat
  power zero    = 1
  power (suc d) = power d + power d

  -- The least d from here on with `limit ≤ power d`. The first number is only there to end.
  levels-from : (more d limit : Nat) → Nat
  levels-from zero       d limit = d
  levels-from (suc more) d limit = pick (at-most limit (power d)) d (levels-from more (suc d) limit)

  levels : Nat → Nat
  levels limit = levels-from limit 0 limit

  -- It is known at `low`, and lost `power d` later.
  bisect : (d low : Nat) → Nat
  bisect zero    low = suc low
  bisect (suc d) low = pick (knows (low + power d)) (bisect d (low + power d)) (bisect d low)

  halve : (limit : Nat) → Loss
  halve limit = pick (knows limit) never (from (bisect (levels limit) 0))

  -- The budgets that `bisect` asks about, for the count
  asks : (d low : Nat) → List Nat
  asks zero    low = []
  asks (suc d) low = (low + power d) ∷ pick (knows (low + power d)) (asks d (low + power d)) (asks d low)

  one-each : (d low : Nat) → count-of (asks d low) ≡ d
  one-each zero    low = refl
  one-each (suc d) low = cong suc (by (knows (low + power d)))
    where
    by : (b : Bool) → count-of (pick b (asks d (low + power d)) (asks d low)) ≡ d
    by true  = one-each d (low + power d)
    by false = one-each d low

------------------------------------------------------------------------
-- 2. What makes them right

  Stays : Nat → Set
  Stays limit = (k : Nat) → limit ≤ k → knows k ≡ knows limit

  Falls : Set
  Falls = (k l : Nat) → k ≤ l → knows l ≡ true → knows k ≡ true

  private
    ≤-trans : (a b c : Nat) → a ≤ b → b ≤ c → a ≤ c
    ≤-trans zero    b       c       p q = tt
    ≤-trans (suc a) (suc b) (suc c) p q = ≤-trans a b c p q

    absurd : {A : Set} {b : Bool} → b ≡ true → b ≡ false → A
    absurd refl ()

    under : (j k : Nat) → (suc k ≤ j) ⊎ (j ≤ k)
    under zero    k       = inr tt
    under (suc j) zero    = inl tt
    under (suc j) (suc k) = under j k

    next : (j k : Nat) → suc k ≤ suc j → (suc k ≤ j) ⊎ (k ≡ j)
    next zero    zero    p = inr refl
    next (suc j) zero    p = inl tt
    next (suc j) (suc k) p = by (next j k p)
      where
      by : (suc k ≤ j) ⊎ (k ≡ j) → (suc (suc k) ≤ suc j) ⊎ (suc k ≡ suc j)
      by (inl q) = inl q
      by (inr q) = inr (cong suc q)

    -- Lost once, lost for ever.
    lost-on : Falls → (j k : Nat) → j ≤ k → knows j ≡ false → knows k ≡ false
    lost-on f j k p e = by (knows k) refl
      where
      by : (b : Bool) → knows k ≡ b → knows k ≡ false
      by false x = x
      by true  x = absurd (f j k p x) e

    plus-suc : (a b : Nat) → a + suc b ≡ suc (a + b)
    plus-suc zero    b = refl
    plus-suc (suc a) b = cong suc (plus-suc a b)

    plus-zero : (a : Nat) → a + 0 ≡ a
    plus-zero zero    = refl
    plus-zero (suc a) = cong suc (plus-zero a)

    plus-assoc : (a b c : Nat) → (a + b) + c ≡ a + (b + c)
    plus-assoc zero    b c = refl
    plus-assoc (suc a) b c = cong suc (plus-assoc a b c)

  module _ (limit : Nat) (stays : Stays limit) (falls : Falls) where

    private
      scanned : (n j : Nat) → n + j ≡ limit → ((k : Nat) → suc k ≤ j → knows k ≡ true) → First knows (scan-on n j)
      one-more : (j : Nat) → ((k : Nat) → suc k ≤ j → knows k ≡ true) → knows j ≡ true → (k : Nat) → suc k ≤ suc j → knows k ≡ true
      one-more j h e k p = by (next j k p)
        where
        by : (suc k ≤ j) ⊎ (k ≡ j) → knows k ≡ true
        by (inl q) = h k q
        by (inr q) = trans (cong knows q) e
      scanned zero j e h = by (knows j) refl
        where
        by : (b : Bool) → knows j ≡ b → First knows (pick b never (from j))
        by false x = h , λ k p → lost-on falls j k p x
        by true  x k = at (under j k)
          where
          at : (suc k ≤ j) ⊎ (j ≤ k) → knows k ≡ true
          at (inl p) = h k p
          at (inr p) = trans (stays k (subst (_≤ k) e p)) (trans (cong knows (sym e)) x)
      scanned (suc n) j e h = by (knows j) refl
        where
        by : (b : Bool) → knows j ≡ b → First knows (pick b (scan-on n (suc j)) (from j))
        by false x = h , λ k p → lost-on falls j k p x
        by true  x = scanned n (suc j) (trans (plus-suc n j) e) (one-more j h x)

    scan-right : First knows (scan limit)
    scan-right = scanned limit 0 (plus-zero limit) λ k ()

    private
      halved : (d low : Nat) → knows low ≡ true → knows (low + power d) ≡ false → First knows (from (bisect d low))
      halved zero low e x = (λ k p → falls k low p e) , λ k p → lost-on falls (low + 1) k (subst (_≤ k) (sym (trans (plus-suc low 0) (cong suc (plus-zero low)))) p) x
      halved (suc d) low e x = by (knows (low + power d)) refl
        where
        by : (b : Bool) → knows (low + power d) ≡ b → First knows (from (pick b (bisect d (low + power d)) (bisect d low)))
        by true  y = halved d (low + power d) y (trans (cong knows (plus-assoc low (power d) (power d))) x)
        by false y = halved d low e y

      at-most-means : (a b : Nat) → at-most a b ≡ true → a ≤ b
      at-most-means zero    b       e = tt
      at-most-means (suc a) (suc b) e = at-most-means a b e
      at-most-means (suc a) zero    ()

      ≤-plus-mono : (a b c d : Nat) → a ≤ b → c ≤ d → (a + c) ≤ (b + d)
      ≤-plus-mono zero    zero    c d p q = q
      ≤-plus-mono zero    (suc b) c d p q = ≤-suc c (b + d) (≤-plus-mono zero b c d tt q)
      ≤-plus-mono (suc a) (suc b) c d p q = ≤-plus-mono a b c d p q

      positive : (d : Nat) → 1 ≤ power d
      positive zero    = tt
      positive (suc d) = ≤-trans 1 (power d) (power d + power d) (positive d) (more (power d) (power d))
        where
        more : (a b : Nat) → a ≤ (a + b)
        more zero    b = tt
        more (suc a) b = more a b

      large : (d : Nat) → d ≤ power d
      large zero    = tt
      large (suc d) = ≤-plus-mono 1 (power d) d (power d) (positive d) (large d)

      enough : (more d : Nat) → limit ≤ (more + d) → limit ≤ power (levels-from more d limit)
      enough zero       d p = ≤-trans limit d (power d) p (large d)
      enough (suc more) d p = by (at-most limit (power d)) refl
        where
        by : (b : Bool) → at-most limit (power d) ≡ b → limit ≤ power (pick b d (levels-from more (suc d) limit))
        by true  e = at-most-means limit (power d) e
        by false e = enough more (suc d) (subst (limit ≤_) (sym (plus-suc more d)) p)

    halve-right : knows 0 ≡ true → First knows (halve limit)
    halve-right zero-knows = by (knows limit) refl
      where
      by : (b : Bool) → knows limit ≡ b → First knows (pick b never (from (bisect (levels limit) 0)))
      by true  e k = at (under limit k)
        where
        at : (suc k ≤ limit) ⊎ (limit ≤ k) → knows k ≡ true
        at (inl p) = falls k limit (≤-trans k (suc k) limit (≤-suc k k (≤-refl k)) p) e
        at (inr p) = trans (stays k p) e
      by false e = halved (levels limit) 0 zero-knows (lost-on falls limit (power (levels limit)) (enough limit 0 (subst (limit ≤_) (sym (plus-zero limit)) (≤-refl limit))) e)

  ----------------------------------------------------------------------
  -- 3. There is one right answer, so both searches give it.

  one-answer : (a b : Loss) → First knows a → First knows b → a ≡ b
  one-answer never    never    f g = refl
  one-answer never    (from j) f g = absurd (f j) (snd g j (≤-refl j))
  one-answer (from i) never    f g = absurd (g i) (snd f i (≤-refl i))
  one-answer (from i) (from j) f g = cong from (by (under j i) (under i j))
    where
    equal : (i j : Nat) → i ≤ j → j ≤ i → i ≡ j
    equal zero    zero    p q = refl
    equal (suc i) (suc j) p q = cong suc (equal i j p q)
    by : (suc i ≤ j) ⊎ (j ≤ i) → (suc j ≤ i) ⊎ (i ≤ j) → i ≡ j
    by (inl p) _       = absurd (fst g i p) (snd f i (≤-refl i))
    by _       (inl q) = absurd (fst f j q) (snd g j (≤-refl j))
    by (inr p) (inr q) = equal i j q p

  same-search : (limit : Nat) → Stays limit → Falls → knows 0 ≡ true → halve limit ≡ scan limit
  same-search limit s f z = one-answer (halve limit) (scan limit) (halve-right limit s f z) (scan-right limit s f)

  -- And the limit doesn't matter, if it is one.
  any-limit : (a b : Nat) → Stays a → Stays b → Falls → knows 0 ≡ true → halve a ≡ halve b
  any-limit a b s u f z = one-answer (halve a) (halve b) (halve-right a s f z) (halve-right b u f z)
