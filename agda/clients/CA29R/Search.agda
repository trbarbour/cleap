{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA29R, a search for the first lost budget that starts at the small ones: 1, 2, 4 and so
-- on, until the status is lost or the limit is reached. Then CA28B's halving looks between the
-- last budget that knows and the first that doesn't. No budget is tried twice, and with a loss
-- at j only budgets below 2 j are tried.
module CA29R.Search where

open import Kics.Base
open import Kics.Bag using (sym; trans; cong; subst)
open import Kics.Runtime using (_≤_; ≤-refl; ≤-suc)
open import CA15E.Prune using (at-most)
open import CA25A.Twins using (count-of)
open import CA28B.Search hiding (one-answer)
import CA28B.Search as Landed
open import Agda.Builtin.Nat using (_-_)

------------------------------------------------------------------------
-- 1. The program

private
  pick : {A : Set} → Bool → A → A → A
  pick true  x y = x
  pick false x y = y

-- `j` budgets after `low`
after : Nat → Loss → Loss
after low never    = never
after low (from j) = from (low + j)

module _ (knows : Nat → Bool) where

  -- What is known `k` budgets after `low`. At `high` it is lost, so from there on nobody asks.
  within : (low high : Nat) → Nat → Bool
  within low high k = pick (at-most high (low + k)) false (knows (low + k))

  between : (low high : Nat) → Loss
  between low high = after low (halve (within low high) (high - low))

  module _ (limit : Nat) where

    finish : (low : Nat) → Loss
    finish low = pick (knows limit) never (between low limit)

    -- It is known at `low`. The first number is only there to end.
    climb : (more low high : Nat) → Loss
    climb zero       low high = finish low
    climb (suc more) low high = pick (at-most limit high) (finish low) (pick (knows high) (climb more high (high + high)) (between low high))

  -- Budget 0 always knows, so nothing is asked if the limit is 0.
  double : (limit : Nat) → Loss
  double zero    = never
  double (suc l) = climb (suc l) (suc l) 0 1

  ----------------------------------------------------------------------
  -- The budgets that are tried, in this order

  kept : (low high : Nat) → List Nat → List Nat
  kept low high []       = []
  kept low high (k ∷ ks) = pick (at-most high (low + k)) (kept low high ks) ((low + k) ∷ kept low high ks)

  tried-between : (low high : Nat) → List Nat
  tried-between low high = kept low high (asks (within low high) (levels (within low high) (high - low)) 0)

  module _ (limit : Nat) where

    tried-last : (low : Nat) → List Nat
    tried-last low = limit ∷ pick (knows limit) [] (tried-between low limit)

    tried-from : (more low high : Nat) → List Nat
    tried-from zero       low high = tried-last low
    tried-from (suc more) low high = pick (at-most limit high) (tried-last low) (high ∷ pick (knows high) (tried-from more high (high + high)) (tried-between low high))

  tried : (limit : Nat) → List Nat
  tried zero    = []
  tried (suc l) = tried-from (suc l) (suc l) 0 1

------------------------------------------------------------------------
-- 2. Numbers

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

  irreflexive : (a : Nat) → suc a ≤ a → ⊥
  irreflexive (suc a) p = irreflexive a p

  below : (a b : Nat) → suc a ≤ b → a ≤ b
  below a b p = ≤-trans a (suc a) b (≤-suc a a (≤-refl a)) p

  is-at-most : (a b : Nat) → at-most a b ≡ true → a ≤ b
  is-at-most zero    b       e = tt
  is-at-most (suc a) (suc b) e = is-at-most a b e
  is-at-most (suc a) zero    ()

  is-more : (a b : Nat) → at-most a b ≡ false → suc b ≤ a
  is-more zero    b       ()
  is-more (suc a) zero    e = tt
  is-more (suc a) (suc b) e = is-more a b e

  says-at-most : (a b : Nat) → a ≤ b → at-most a b ≡ true
  says-at-most zero    b       p = refl
  says-at-most (suc a) (suc b) p = says-at-most a b p

  says-more : (a b : Nat) → suc b ≤ a → at-most a b ≡ false
  says-more (suc a) zero    p = refl
  says-more (suc a) (suc b) p = says-more a b p

  more : (a b : Nat) → a ≤ (a + b)
  more zero    b = tt
  more (suc a) b = more a b

  shift : (a b c : Nat) → b ≤ c → (a + b) ≤ (a + c)
  shift zero    b c p = p
  shift (suc a) b c p = shift a b c p

  unshift : (a b c : Nat) → (a + b) ≤ (a + c) → b ≤ c
  unshift zero    b c p = p
  unshift (suc a) b c p = unshift a b c p

  up-to : (a b : Nat) → a ≤ b → a + (b - a) ≡ b
  up-to zero    b       p = refl
  up-to (suc a) (suc b) p = cong suc (up-to a b p)

  plus-suc : (a b : Nat) → a + suc b ≡ suc (a + b)
  plus-suc zero    b = refl
  plus-suc (suc a) b = cong suc (plus-suc a b)

  plus-zero : (a : Nat) → a + 0 ≡ a
  plus-zero zero    = refl
  plus-zero (suc a) = cong suc (plus-zero a)

  both : (a b c d : Nat) → a ≤ b → c ≤ d → (a + c) ≤ (b + d)
  both a b c d p q = ≤-trans (a + c) (a + d) (b + d) (shift a c d q) (left a b p)
    where
    left : (a b : Nat) → a ≤ b → (a + d) ≤ (b + d)
    left zero    zero    p = ≤-refl d
    left zero    (suc b) p = ≤-suc d (b + d) (left zero b tt)
    left (suc a) (suc b) p = left a b p

------------------------------------------------------------------------
-- 3. The answer is right.

module _ (knows : Nat → Bool) (falls : Falls knows) where

  private
    lost-on : (j k : Nat) → j ≤ k → knows j ≡ false → knows k ≡ false
    lost-on j k p e = by (knows k) refl
      where
      by : (b : Bool) → knows k ≡ b → knows k ≡ false
      by false x = x
      by true  x = absurd (falls j k p x) e

    -- What is lost comes later than what is known.
    apart : (low high : Nat) → knows low ≡ true → knows high ≡ false → suc low ≤ high
    apart low high e x = by (under high low)
      where
      by : (suc low ≤ high) ⊎ (high ≤ low) → suc low ≤ high
      by (inl p) = p
      by (inr p) = absurd (falls high low p e) x

  -- The two ends are known, so between them halving has all that it needs.
  between-right : (low high : Nat) → knows low ≡ true → knows high ≡ false → First knows (between knows low high)
  between-right low high e x = back (halve f gap) (halve-right f gap f-stays f-falls f-zero)
    where
    f   = within knows low high
    gap = high - low
    meets : low + gap ≡ high
    meets = up-to low high (below low high (apart low high e x))

    outside : (k : Nat) → high ≤ (low + k) → f k ≡ false
    outside k p = cong (λ b → pick b false (knows (low + k))) (says-at-most high (low + k) p)
    inside : (k : Nat) → suc (low + k) ≤ high → f k ≡ knows (low + k)
    inside k p = cong (λ b → pick b false (knows (low + k))) (says-more high (low + k) p)

    -- The cached end hides nothing.
    same : (k : Nat) → f k ≡ knows (low + k)
    same k = by (under high (low + k))
      where
      by : (suc (low + k) ≤ high) ⊎ (high ≤ (low + k)) → f k ≡ knows (low + k)
      by (inl p) = inside k p
      by (inr p) = trans (outside k p) (sym (lost-on high (low + k) p x))

    lost-at-gap : f gap ≡ false
    lost-at-gap = trans (same gap) (trans (cong knows meets) x)

    f-falls : Falls f
    f-falls k l p y = trans (same k) (falls (low + k) (low + l) (shift low k l p) (trans (sym (same l)) y))
    f-stays : Stays f gap
    f-stays k p = trans (trans (same k) (lost-on high (low + k) (subst (_≤ (low + k)) meets (shift low gap k p)) x)) (sym lost-at-gap)
    f-zero : f 0 ≡ true
    f-zero = trans (same 0) (trans (cong knows (plus-zero low)) e)

    back : (a : Loss) → First f a → First knows (after low a)
    back never    h       = absurd (h gap) lost-at-gap
    back (from j) (h , g) = early , late
      where
      early : (k : Nat) → suc k ≤ (low + j) → knows k ≡ true
      early k p = by (under low k)
        where
        by : (suc k ≤ low) ⊎ (low ≤ k) → knows k ≡ true
        by (inl q) = falls k low (below k low q) e
        by (inr q) = trans (cong knows (sym there)) (trans (sym (same (k - low))) (h (k - low) (unshift low (suc (k - low)) j (subst (_≤ (low + j)) (sym (trans (plus-suc low (k - low)) (cong suc there))) p))))
          where
          there : low + (k - low) ≡ k
          there = up-to low k q
      late : (k : Nat) → (low + j) ≤ k → knows k ≡ false
      late k p = trans (cong knows (sym there)) (trans (sym (same (k - low))) (g (k - low) (unshift low j (k - low) (subst ((low + j) ≤_) (sym there) p))))
        where
        there : low + (k - low) ≡ k
        there = up-to low k (≤-trans low (low + j) k (more low j) p)

  module _ (limit : Nat) (stays : Stays knows limit) where

    private
      finish-right : (low : Nat) → knows low ≡ true → First knows (finish knows limit low)
      finish-right low e = by (knows limit) refl
        where
        by : (b : Bool) → knows limit ≡ b → First knows (pick b never (between knows low limit))
        by false x = between-right low limit e x
        by true  x k = at (under limit k)
          where
          at : (suc k ≤ limit) ⊎ (limit ≤ k) → knows k ≡ true
          at (inl p) = falls k limit (below k limit p) x
          at (inr p) = trans (stays k p) x

    -- However long it climbs, and whatever the next budget is
    climb-right : (more low high : Nat) → knows low ≡ true → First knows (climb knows limit more low high)
    climb-right zero       low high e = finish-right low e
    climb-right (suc more) low high e = by (at-most limit high)
      where
      by : (b : Bool) → First knows (pick b (finish knows limit low) (pick (knows high) (climb knows limit more high (high + high)) (between knows low high)))
      by true  = finish-right low e
      by false = at (knows high) refl
        where
        at : (b : Bool) → knows high ≡ b → First knows (pick b (climb knows limit more high (high + high)) (between knows low high))
        at true  x = climb-right more high (high + high) x
        at false x = between-right low high e x

  double-right : (limit : Nat) → Stays knows limit → knows 0 ≡ true → First knows (double knows limit)
  double-right zero    stays z = λ k → trans (stays k tt) z
  double-right (suc l) stays z = climb-right (suc l) stays (suc l) 0 1 z

  same-as-scan : (limit : Nat) → Stays knows limit → knows 0 ≡ true → double knows limit ≡ scan knows limit
  same-as-scan limit s z = Landed.one-answer knows _ _ (double-right limit s z) (scan-right knows limit s falls)

------------------------------------------------------------------------
-- 4. What is tried. Both statements hold for every `knows`, also if something lost comes back.

Each : (Nat → Set) → List Nat → Set
Each P []       = ⊤
Each P (k ∷ ks) = P k × Each P ks

-- No budget twice
Distinct : List Nat → Set
Distinct []       = ⊤
Distinct (k ∷ ks) = Each (λ j → k ≡ j → ⊥) ks × Distinct ks

private
  each-map : {P Q : Nat → Set} → ((k : Nat) → P k → Q k) → (ks : List Nat) → Each P ks → Each Q ks
  each-map f []       _       = tt
  each-map f (k ∷ ks) (p , h) = f k p , each-map f ks h

  less : (a b : Nat) → suc a ≤ b → a ≡ b → ⊥
  less a .a p refl = irreflexive a p
  greater-than : (a b : Nat) → suc b ≤ a → a ≡ b → ⊥
  greater-than a .a p refl = irreflexive a p

  Strictly : (low high : Nat) → Nat → Set
  Strictly low high k = (suc low ≤ k) × (suc k ≤ high)

private
  module _ (knows : Nat → Bool) where

    positive : (d : Nat) → 1 ≤ power knows d
    positive zero    = tt
    positive (suc d) = ≤-trans 1 (power knows d) (power knows d + power knows d) (positive d) (more (power knows d) (power knows d))

    -- The two steps of `asks`, whose own case distinction isn't exported
    asks-high : (d low : Nat) → knows (low + power knows d) ≡ true → asks knows (suc d) low ≡ (low + power knows d) ∷ asks knows d (low + power knows d)
    asks-high d low e with knows (low + power knows d)
    asks-high d low e  | true  = refl
    asks-high d low () | false
    asks-low : (d low : Nat) → knows (low + power knows d) ≡ false → asks knows (suc d) low ≡ (low + power knows d) ∷ asks knows d low
    asks-low d low e with knows (low + power knows d)
    asks-low d low e  | false = refl
    asks-low d low () | true

    asks-right : (d low : Nat) → Each (Strictly low (low + power knows d)) (asks knows d low) × Distinct (asks knows d low)
    asks-right zero    low = tt , tt
    asks-right (suc d) low = by (knows mid) refl
      where
      p   = power knows d
      mid = low + p
      end = low + (p + p)
      low<mid : suc low ≤ mid
      low<mid = subst (_≤ mid) (trans (plus-suc low 0) (cong suc (plus-zero low))) (shift low 1 p (positive d))
      mid+p : mid + p ≡ end
      mid+p = assoc low p p
        where
        assoc : (a b c : Nat) → (a + b) + c ≡ a + (b + c)
        assoc zero    b c = refl
        assoc (suc a) b c = cong suc (assoc a b c)
      mid<end : suc mid ≤ end
      mid<end = subst (suc mid ≤_) mid+p (subst (_≤ (mid + p)) (trans (plus-suc mid 0) (cong suc (plus-zero mid))) (shift mid 1 p (positive d)))
      upper = asks-right d mid
      lower = asks-right d low
      Right : List Nat → Set
      Right ks = Each (Strictly low end) ks × Distinct ks
      by : (b : Bool) → knows mid ≡ b → Right (asks knows (suc d) low)
      by true  e = subst Right (sym (asks-high d low e))
        ( ((low<mid , mid<end) , each-map (λ k (a , b) → ≤-trans (suc low) mid k low<mid (below mid k a) , subst (suc k ≤_) mid+p b) (asks knows d mid) (fst upper))
        , each-map (λ k (a , b) → less mid k a) (asks knows d mid) (fst upper) , snd upper )
      by false e = subst Right (sym (asks-low d low e))
        ( ((low<mid , mid<end) , each-map (λ k (a , b) → a , ≤-trans (suc k) mid end b (below mid end mid<end)) (asks knows d low) (fst lower))
        , each-map (λ k (a , b) → greater-than mid k b) (asks knows d low) (fst lower) , snd lower )

module _ (knows : Nat → Bool) where

  private
    -- The cached end takes away some of the list, and moves the rest.
    kept-each : (low high top : Nat) (ks : List Nat) → Each (Strictly 0 top) ks → Each (Strictly low high) (kept knows low high ks)
    kept-each low high top []       h             = tt
    kept-each low high top (k ∷ ks) ((a , _) , h) = by (at-most high (low + k)) refl
      where
      by : (b : Bool) → at-most high (low + k) ≡ b → Each (Strictly low high) (pick b (kept knows low high ks) ((low + k) ∷ kept knows low high ks))
      by true  e = kept-each low high top ks h
      by false e = (subst (_≤ (low + k)) (trans (plus-suc low 0) (cong suc (plus-zero low))) (shift low 1 k a) , is-more high (low + k) e) , kept-each low high top ks h

    kept-new : (low high k : Nat) (ks : List Nat) → Each (λ j → k ≡ j → ⊥) ks → Each (λ j → low + k ≡ j → ⊥) (kept knows low high ks)
    kept-new low high k []       h       = tt
    kept-new low high k (j ∷ ks) (n , h) = by (at-most high (low + j))
      where
      cancel : (a : Nat) → a + k ≡ a + j → k ≡ j
      cancel zero    e = e
      cancel (suc a) e = cancel a (cong (λ x → x - 1) e)
      by : (b : Bool) → Each (λ i → low + k ≡ i → ⊥) (pick b (kept knows low high ks) ((low + j) ∷ kept knows low high ks))
      by true  = kept-new low high k ks h
      by false = (λ e → n (cancel low e)) , kept-new low high k ks h

    kept-distinct : (low high : Nat) (ks : List Nat) → Distinct ks → Distinct (kept knows low high ks)
    kept-distinct low high []       d       = tt
    kept-distinct low high (k ∷ ks) (n , d) = by (at-most high (low + k))
      where
      by : (b : Bool) → Distinct (pick b (kept knows low high ks) ((low + k) ∷ kept knows low high ks))
      by true  = kept-distinct low high ks d
      by false = kept-new low high k ks n , kept-distinct low high ks d

    fewer : (low high : Nat) (ks : List Nat) → count-of (kept knows low high ks) ≤ count-of ks
    fewer low high []       = tt
    fewer low high (k ∷ ks) = by (at-most high (low + k))
      where
      by : (b : Bool) → count-of (pick b (kept knows low high ks) ((low + k) ∷ kept knows low high ks)) ≤ suc (count-of ks)
      by true  = ≤-suc (count-of (kept knows low high ks)) (count-of ks) (fewer low high ks)
      by false = fewer low high ks

  -- Between two ends neither end is tried, and nothing twice.
  strictly-between : (low high : Nat) → Each (Strictly low high) (tried-between knows low high)
  strictly-between low high = kept-each low high (power (within knows low high) (levels (within knows low high) (high - low))) _ (fst (asks-right (within knows low high) (levels (within knows low high) (high - low)) 0))
  between-distinct : (low high : Nat) → Distinct (tried-between knows low high)
  between-distinct low high = kept-distinct low high _ (snd (asks-right (within knows low high) (levels (within knows low high) (high - low)) 0))

  -- And no more than one for each doubling from 1 to their distance
  between-count : (low high : Nat) → count-of (tried-between knows low high) ≤ levels (within knows low high) (high - low)
  between-count low high = subst (count-of (tried-between knows low high) ≤_) (one-each f (levels f gap) 0) (fewer low high (asks f (levels f gap) 0))
    where
    f   = within knows low high
    gap = high - low

  private module _ (limit : Nat) where

      Later : Nat → Nat → Set
      Later low k = (suc low ≤ k) × (k ≤ limit)

      Good : Nat → List Nat → Set
      Good low ks = Each (Later low) ks × Distinct ks

      finish-good : (low : Nat) → suc low ≤ limit → Good low (tried-last knows limit low)
      finish-good low p = by (knows limit)
        where
        inner = strictly-between low limit
        by : (b : Bool) → Good low (limit ∷ pick b [] (tried-between knows low limit))
        by true  = ((p , ≤-refl limit) , tt) , tt , tt
        by false = ((p , ≤-refl limit) , each-map (λ k (a , b) → a , below k limit b) _ inner) , each-map (λ k (a , b) → greater-than limit k b) _ inner , between-distinct low limit

      climb-good : (more low high : Nat) → suc low ≤ limit → suc low ≤ high → Good low (tried-from knows limit more low high)
      climb-good zero       low high p q = finish-good low p
      climb-good (suc more) low high p q = by (at-most limit high) refl
        where
        rest : Bool → List Nat
        rest b = pick b (tried-from knows limit more high (high + high)) (tried-between knows low high)
        by : (b : Bool) → at-most limit high ≡ b → Good low (pick b (tried-last knows limit low) (high ∷ rest (knows high)))
        by true  e = finish-good low p
        by false e = at (knows high)
          where
          r = is-more limit high e
          grows : suc high ≤ (high + high)
          grows = subst (_≤ (high + high)) (trans (plus-suc high 0) (cong suc (plus-zero high))) (shift high 1 high (≤-trans 1 (suc low) high tt q))
          next = climb-good more high (high + high) r grows
          at : (b : Bool) → Good low (high ∷ rest b)
          at true  = ((q , below high limit r) , each-map (λ k (a , b) → ≤-trans (suc low) high k q (below high k a) , b) _ (fst next)) , each-map (λ k (a , b) → less high k a) _ (fst next) , snd next
          at false = ((q , below high limit r) , each-map (λ k (a , b) → a , ≤-trans k high limit (below k high b) (below high limit r)) _ (strictly-between low high))
                   , each-map (λ k (a , b) → greater-than high k b) _ (strictly-between low high) , between-distinct low high

  tried-distinct : (limit : Nat) → Distinct (tried knows limit)
  tried-distinct zero    = tt
  tried-distinct (suc l) = snd (climb-good (suc l) (suc l) 0 1 tt tt)

  -- From 1 to the limit
  tried-within : (limit : Nat) → Each (λ k → (1 ≤ k) × (k ≤ limit)) (tried knows limit)
  tried-within zero    = tt
  tried-within (suc l) = fst (climb-good (suc l) (suc l) 0 1 tt tt)

------------------------------------------------------------------------
-- 5. An early loss is found among small budgets: with a loss at j each budget is below 2 j.

module _ (knows : Nat → Bool) (falls : Falls knows) (j : Nat) (first : First knows (from j)) where

  private
    -- What is known is before the loss.
    before : (low : Nat) → knows low ≡ true → suc low ≤ j
    before low e = by (under j low)
      where
      by : (suc low ≤ j) ⊎ (j ≤ low) → suc low ≤ j
      by (inl p) = p
      by (inr p) = absurd e (snd first low p)

    Small : Nat → Set
    Small k = suc k ≤ (j + j)

    -- The next budget is at most one more than the double of the last one.
    small : (low high : Nat) → knows low ≡ true → high ≤ suc (low + low) → (k : Nat) → k ≤ high → Small k
    small low high e p k q = ≤-trans (suc k) (suc (suc (low + low))) (j + j) (≤-trans k high (suc (low + low)) q p)
      (subst (_≤ (j + j)) (cong suc (plus-suc low low)) (both (suc low) j (suc low) j (before low e) (before low e)))

    inner : (low high : Nat) → knows low ≡ true → high ≤ suc (low + low) → Each Small (tried-between knows low high)
    inner low high e p = each-map (λ k (_ , b) → small low high e p k (below k high b)) _ (strictly-between knows low high)

    finish-small : (limit low : Nat) → knows low ≡ true → limit ≤ suc (low + low) → Each Small (tried-last knows limit low)
    finish-small limit low e p = small low limit e p limit (≤-refl limit) , by (knows limit)
      where
      by : (b : Bool) → Each Small (pick b [] (tried-between knows low limit))
      by true  = tt
      by false = inner low limit e p

    climb-small : (limit more low high : Nat) → knows low ≡ true → high ≤ suc (low + low) → 1 ≤ high → limit ≤ (more + high) → Each Small (tried-from knows limit more low high)
    climb-small limit zero       low high e p o q = finish-small limit low e (≤-trans limit high (suc (low + low)) q p)
    climb-small limit (suc more) low high e p o q = by (at-most limit high) refl
      where
      rest : Bool → List Nat
      rest b = pick b (tried-from knows limit more high (high + high)) (tried-between knows low high)
      by : (b : Bool) → at-most limit high ≡ b → Each Small (pick b (tried-last knows limit low) (high ∷ rest (knows high)))
      by true  x = finish-small limit low e (≤-trans limit high (suc (low + low)) (is-at-most limit high x) p)
      by false _ = small low high e p high (≤-refl high) , at (knows high) refl
        where
        at : (b : Bool) → knows high ≡ b → Each Small (rest b)
        at false x = inner low high e p
        at true  x = climb-small limit more high (high + high) x (≤-suc (high + high) (high + high) (≤-refl (high + high))) (≤-trans 1 high (high + high) o (more-of high high))
          (≤-trans limit (suc (more + high)) (more + (high + high)) q (subst (_≤ (more + (high + high))) (plus-suc more high) (shift more (suc high) (high + high) (both 1 high high high o (≤-refl high)))))
          where
          more-of : (a b : Nat) → a ≤ (a + b)
          more-of zero    b = tt
          more-of (suc a) b = more-of a b

  tried-small : (limit : Nat) → knows 0 ≡ true → Each (λ k → suc k ≤ (j + j)) (tried knows limit)
  tried-small zero    z = tt
  tried-small (suc l) z = climb-small (suc l) (suc l) 0 1 z tt tt (≤-trans l (suc l) (l + 1) (≤-suc l l (≤-refl l)) (subst (suc l ≤_) (sym (trans (plus-suc l 0) (cong suc (plus-zero l)))) (≤-refl l)))
