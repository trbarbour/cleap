{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA25E, the theorems for plans. The walk is CA22I's own, and so are the upper number and the
-- status. The lower number is at most the final one, never falls with fuel, is CA22I's own lower
-- number plus h times w for a block with h feasible prefixes, and isn't below CA23F's.
module CA25E.Exact where

open import Kics.Base
open import Agda.Builtin.Nat using (_*_)
open import Kics.Bag using (sym ; trans ; cong ; subst ; from)
open import Kics.Runtime using (ID ; Decisions ; decided ; Exhausted ; status ; search ; answers ; height ; exhausts ; _≤_)
open import CA14C.Contract using (≤-or-more ; at-fuel)
open import CA14C.Program using (Keys ; Bits ; Guards ; program ; map)
open import CA18D.Word using (need)
open import CA19B.Plan using (Plan ; block ; split ; tree ; Route)
open import CA19B.Table using (follow)
open import CA19B.Told using (solved ; fixed-word)
open import CA20C.Ends
open import CA20C.Partition using (Covers ; CoversC)
open import CA22I.Bounds using (Marked ; least ; most ; possible ; weight ; two^ ; if-true ; feasible ; marked ; later ; checked ; checkedC ; checked-interval)
open import CA22I.Exact using (final ; in-checked ; checked-nested ; same-ends ; same-status)
open import CA23F.Interval using (Bounds ; _to_ ; exactly ; per-row) renaming (least to low-end ; most to high-end)
open import CA23F.Numbers
open import CA23F.Sound using (Inside)
open import CA25E.Prefixes
open import CA25E.Trees

private variable
  A : Set

private
  two : {B C D : Set} (f : B → C → D) {b b′ : B} {c c′ : C} → b ≡ b′ → c ≡ c′ → f b c ≡ f b′ c′
  two f refl refl = refl

  map-++ : {B C : Set} (h : B → C) (xs ys : List B) → map h (xs ++ ys) ≡ map h xs ++ map h ys
  map-++ h []       ys = refl
  map-++ h (x ∷ xs) ys = cong (h x ∷_) (map-++ h xs ys)

------------------------------------------------------------------------
-- 1. The walk is CA22I's. So no other question goes to the solver.

module _ (m : Nat) (ws : Keys m) where

  private
    unweighted : {B C : Set} (c : C) (xs : List B) → map fst (map (_, c) xs) ≡ xs
    unweighted c []       = refl
    unweighted c (x ∷ xs) = cong (x ∷_) (unweighted c xs)

  onward-later : (i : ID) (b : Bool) (xs : List (Weighted A)) → map fst (map (onward i b) xs) ≡ map (later i b) (map fst xs)
  onward-later i b []       = refl
  onward-later i b (x ∷ xs) = cong (later i b (fst x) ∷_) (onward-later i b xs)

  same-walk : (f : Nat) (δ : Decisions) (p : Plan A) → map fst (walk m ws f δ p) ≡ checked f δ p
  same-walk f δ (block n ks gs g) = unweighted _ (checked f δ (block n ks gs g))
  same-walk f δ (split i p q)     = go (decided i δ) f
    where
    go : (c : Maybe Bool) (f : Nat) → map fst (walkC m ws c f δ i p q) ≡ checkedC c f δ i p q
    go (just false) f       = same-walk f δ p
    go (just true)  f       = same-walk f δ q
    go nothing      zero    = refl
    go nothing      (suc f) = trans (map-++ fst (map (onward i false) (walk m ws f _ p)) _)
      (two _++_ (trans (onward-later i false (walk m ws f _ p)) (cong (map (later i false)) (same-walk f _ p))) (trans (onward-later i true (walk m ws f _ q)) (cong (map (later i true)) (same-walk f _ q))))

  same-upper : (f : Nat) (δ : Decisions) (p : Plan A) → upper m ws δ (walk m ws f δ p) ≡ snd (checked-interval m ws f δ p)
  same-upper f δ p = cong (most m ws δ) (same-walk f δ p)

  same-state : (f : Nat) (δ : Decisions) (p : Plan A) → state (estimated m ws f δ p) ≡ status (search f δ (tree p))
  same-state f δ p = trans (cong (λ es → ends-status (map snd es)) (same-walk f δ p)) (same-status f δ p)

------------------------------------------------------------------------
-- 2. One block: CA22I's lower number, and h times w

  private
    swap-in : (a b c d : Nat) → (a + b) + (c + d) ≡ (a + c) + (b + d)
    swap-in a b c d = trans (+-assoc a b (c + d)) (trans (cong (a +_) (trans (sym (+-assoc b c d)) (trans (cong (_+ d) (+-comm b c)) (+-assoc c b d)))) (sym (+-assoc a c (b + d))))

  by-prefixes : (w : Nat) (δ : Decisions) (es : List (Marked A)) → let xs = map (_, just w) es in lower m ws δ xs ≡ least m ws δ es + feasible-prefixes m ws xs * w
  by-prefixes w δ []                       = refl
  by-prefixes w δ ((b , r , won v) ∷ es)   = trans (cong (weight m ws δ (r , won v) +_) (by-prefixes w δ es)) (sym (+-assoc (weight m ws δ (r , won v)) _ _))
  by-prefixes w δ ((b , r , lost) ∷ es)    = by-prefixes w δ es
  by-prefixes w δ ((b , r , halted) ∷ es)  = trans (plus (one b) (by-prefixes w δ es)) (trans (swap-in 0 (if-true b 1 * w) (least m ws δ es) _)
    (cong (least m ws δ es +_) (sym (*-plus (if-true b 1) (feasible-prefixes m ws (map (_, just w) es)) w))))
    where
    one : (b : Bool) → if-true b w ≡ if-true b 1 * w
    one true  = sym (+-zero w)
    one false = refl

  -- For any fuel. CA22I's part are the wins of a block that is paid.
  block-lower : (f n : Nat) (δ : Decisions) (ks : Keys n) (gs : Guards n) (g : Bits n → A) → let xs = walk m ws f δ (block n ks gs g) in
    lower m ws δ xs ≡ fst (checked-interval m ws f δ (block n ks gs g)) + feasible-prefixes m ws xs * per-row m ws n δ ks
  block-lower f n δ ks gs g = by-prefixes (per-row m ws n δ ks) δ (checked f δ (block n ks gs g))

  -- A block that isn't paid has no win yet, so h times w is all.
  stopped-lower : (f n : Nat) (δ : Decisions) (ks : Keys n) (gs : Guards n) (g : Bits n → A) → suc f ≤ need n δ ks → let xs = walk m ws f δ (block n ks gs g) in
    lower m ws δ xs ≡ feasible-prefixes m ws xs * per-row m ws n δ ks
  stopped-lower f n δ ks gs g short = trans (block-lower f n δ ks gs g) (cong (_+ feasible-prefixes m ws (walk m ws f δ (block n ks gs g)) * per-row m ws n δ ks) (no-win (ends f δ t) λ q v i → none q v (from (occurrences f δ t) ((q , won v) , i , refl))))
    where
    t = program n ks gs g
    φ = feasible n ks gs
    no-win : (es : List (End _)) → ((q : Route) (v : _) → (q , won v) ∈ es → ⊥) → least m ws δ (marked φ δ es) ≡ 0
    no-win []                  h = refl
    no-win ((r , won v) ∷ es)  h = ⊥-elim (h r v (inl refl))
    no-win ((r , lost) ∷ es)   h = no-win es λ q v i → h q v (inr i)
    no-win ((r , halted) ∷ es) h = no-win es λ q v i → h q v (inr i)
    none : (q : Route) (v : _) → v ∈ answers (search f δ t) → ⊥
    none q v i = go (≤-or-more (need n δ ks) f) (subst (v ∈_) (cong answers (fixed-word n f δ ks gs g)) i)
      where
      never : (a b : Nat) → a ≤ b → suc b ≤ a → ⊥
      never (suc a) (suc b) p q = never a b p q
      never (suc a) zero    () q
      go : (c : (need n δ ks ≤ f) ⊎ (suc f ≤ need n δ ks)) → v ∈ answers (at-fuel {n = need n δ ks} {f} c (map g (solved n δ ks gs))) → ⊥
      go (inl p) _ = never (need n δ ks) f p short
      go (inr _) ()

------------------------------------------------------------------------
-- 3. Sums over the two sides of a split

  private
    lower-++ : (δ : Decisions) (xs ys : List (Weighted A)) → lower m ws δ (xs ++ ys) ≡ lower m ws δ xs + lower m ws δ ys
    lower-++ δ []                   ys = refl
    lower-++ δ (((b , e) , w) ∷ xs) ys = trans (cong (sure m ws (snd e) b w (weight m ws δ e) +_) (lower-++ δ xs ys)) (sym (+-assoc (sure m ws (snd e) b w (weight m ws δ e)) _ _))

    lower-step : (δ : Decisions) (i : ID) (b : Bool) (xs : List (Weighted A)) → lower m ws δ (map (onward i b) xs) ≡ lower m ws ((i , b) ∷ δ) xs
    lower-step δ i b []                   = refl
    lower-step δ i b (((c , e) , w) ∷ xs) = cong (sure m ws (snd e) c w (weight m ws ((i , b) ∷ δ) e) +_) (lower-step δ i b xs)

    most-++ : (δ : Decisions) (xs ys : List (Marked A)) → most m ws δ (xs ++ ys) ≡ most m ws δ xs + most m ws δ ys
    most-++ δ []             ys = refl
    most-++ δ ((b , e) ∷ xs) ys = trans (cong (possible b (snd e) (weight m ws δ e) +_) (most-++ δ xs ys)) (sym (+-assoc (possible b (snd e) (weight m ws δ e)) _ _))

    most-step : (δ : Decisions) (i : ID) (b : Bool) (xs : List (Marked A)) → most m ws δ (map (later i b) xs) ≡ most m ws ((i , b) ∷ δ) xs
    most-step δ i b []             = refl
    most-step δ i b ((c , e) ∷ xs) = cong (possible c (snd e) (weight m ws ((i , b) ∷ δ) e) +_) (most-step δ i b xs)

  lower-sides : (δ : Decisions) (i : ID) (xs ys : List (Weighted A)) → lower m ws δ (map (onward i false) xs ++ map (onward i true) ys) ≡ lower m ws ((i , false) ∷ δ) xs + lower m ws ((i , true) ∷ δ) ys
  lower-sides δ i xs ys = trans (lower-++ δ (map (onward i false) xs) _) (plus (lower-step δ i false xs) (lower-step δ i true ys))

  most-sides : (δ : Decisions) (i : ID) (xs ys : List (Marked A)) → most m ws δ (map (later i false) xs ++ map (later i true) ys) ≡ most m ws ((i , false) ∷ δ) xs + most m ws ((i , true) ∷ δ) ys
  most-sides δ i xs ys = trans (most-++ δ (map (later i false) xs) _) (plus (most-step δ i false xs) (most-step δ i true ys))

  -- The two numbers of a block, as sums over its ends
  as-low : (φ : Decisions → Bool) (w : Nat) (δ : Decisions) (es : List (End A)) → lower m ws δ (map (_, just w) (marked φ δ es)) ≡ total (low m ws φ w) δ es
  as-low φ w δ []                  = refl
  as-low φ w δ ((r , won _) ∷ es)  = cong (two^ (need m (follow δ r) ws) +_) (as-low φ w δ es)
  as-low φ w δ ((r , lost) ∷ es)   = as-low φ w δ es
  as-low φ w δ ((r , halted) ∷ es) = cong (if-true (φ (follow δ r)) w +_) (as-low φ w δ es)

  as-high : (φ : Decisions → Bool) (δ : Decisions) (es : List (End A)) → most m ws δ (marked φ δ es) ≡ total (high m ws φ) δ es
  as-high φ δ []                  = refl
  as-high φ δ ((r , won _) ∷ es)  = cong (two^ (need m (follow δ r) ws) +_) (as-high φ δ es)
  as-high φ δ ((r , lost) ∷ es)   = as-high φ δ es
  as-high φ δ ((r , halted) ∷ es) = cong (if-true (φ (follow δ r)) (two^ (need m (follow δ r) ws)) +_) (as-high φ δ es)

  LOW : Nat → Decisions → Plan A → Nat
  LOW f δ p = lower m ws δ (walk m ws f δ p)

------------------------------------------------------------------------
-- 4. More fuel never lowers the lower number. No request is needed for that.

  rises : (f : Nat) (δ : Decisions) (p : Plan A) → LOW f δ p ≤ LOW (suc f) δ p
  rises f δ (block n ks gs g) = subst (_≤ LOW (suc f) δ (block n ks gs g)) (sym (as-low φ w δ (ends f δ t))) (subst (total (low m ws φ w) δ (ends f δ t) ≤_) (sym (as-low φ w δ (ends (suc f) δ t)))
    (grows m ws φ w f δ t (λ ε _ → asked-right n ks gs g ε) (block-wins-weigh m ws φ n δ ks gs g)))
    where
    φ = feasible n ks gs
    w = per-row m ws n δ ks
    t = program n ks gs g
  rises f δ (split i p q) = go (decided i δ) f
    where
    go : (c : Maybe Bool) (f : Nat) → lower m ws δ (walkC m ws c f δ i p q) ≤ lower m ws δ (walkC m ws c (suc f) δ i p q)
    go (just false) f       = rises f δ p
    go (just true)  f       = rises f δ q
    go nothing      zero    = tt
    go nothing      (suc f) = subst (_≤ lower m ws δ (walkC m ws nothing (suc (suc f)) δ i p q)) (sym (lower-sides δ i (walk m ws f _ p) _))
      (subst (LOW f ((i , false) ∷ δ) p + LOW f ((i , true) ∷ δ) q ≤_) (sym (lower-sides δ i (walk m ws (suc f) _ p) _))
        (≤-plus (LOW f ((i , false) ∷ δ) p) (LOW (suc f) ((i , false) ∷ δ) p) (LOW f ((i , true) ∷ δ) q) (LOW (suc f) ((i , true) ∷ δ) q) (rises f _ p) (rises f _ q)))

  rises-by : (f g : Nat) (δ : Decisions) (p : Plan A) → LOW f δ p ≤ LOW (g + f) δ p
  rises-by f zero    δ p = ≤-refl (LOW f δ p)
  rises-by f (suc g) δ p = ≤-trans (LOW f δ p) (LOW (g + f) δ p) (LOW (suc (g + f)) δ p) (rises-by f g δ p) (rises (g + f) δ p)

------------------------------------------------------------------------
-- 5. An exhausted search: both numbers are the final one.

  private
    done-low : (δ : Decisions) (xs : List (Weighted A)) → Exhausted (ends-status (map snd (map fst xs))) → lower m ws δ xs ≡ least m ws δ (map fst xs)
    done-low δ []                          x = refl
    done-low δ (((b , r , won _) , w) ∷ xs)  x = cong (two^ (need m (follow δ r) ws) +_) (done-low δ xs x)
    done-low δ (((b , r , lost) , w) ∷ xs)   x = done-low δ xs x
    done-low δ (((b , r , halted) , w) ∷ xs) ()

    done-high : (δ : Decisions) (xs : List (Marked A)) → Exhausted (ends-status (map snd xs)) → most m ws δ xs ≡ least m ws δ xs
    done-high δ []                      x = refl
    done-high δ ((b , r , won _) ∷ xs)  x = cong (two^ (need m (follow δ r) ws) +_) (done-high δ xs x)
    done-high δ ((b , r , lost) ∷ xs)   x = done-high δ xs x
    done-high δ ((b , r , halted) ∷ xs) ()

    squeeze : (a b : Nat) → a ≤ b → b ≤ a → a ≡ b
    squeeze zero    zero    p q = refl
    squeeze (suc a) (suc b) p q = cong suc (squeeze a b p q)
    squeeze zero    (suc b) p ()
    squeeze (suc a) zero    () q

  low-is-least : (f : Nat) (δ : Decisions) (p : Plan A) → Exhausted (status (search f δ (tree p))) → LOW f δ p ≡ fst (checked-interval m ws f δ p)
  low-is-least f δ p x = trans (done-low δ (walk m ws f δ p) (subst Exhausted (sym (same-state f δ p)) x)) (cong (least m ws δ) (same-walk f δ p))

  most-is-least : (f : Nat) (δ : Decisions) (p : Plan A) → Exhausted (status (search f δ (tree p))) → snd (checked-interval m ws f δ p) ≡ fst (checked-interval m ws f δ p)
  most-is-least f δ p x = done-high δ (checked f δ p) (subst Exhausted (sym (same-status f δ p)) x)

------------------------------------------------------------------------
-- 6. What a caller has. The request covers the plan.

module _ (m : Nat) (ws : Keys m) (δ : Decisions) (p : Plan A) (h : Covers m ws δ (tree p)) where

  settles : (f : Nat) → Exhausted (status (search f δ (tree p))) → interval m ws f δ p ≡ exactly (final m ws δ (tree p))
  settles f x = two _to_ low-one (trans (same-upper m ws f δ p) (trans (most-is-least m ws f δ p x) (trans (sym (low-is-least m ws f δ p x)) low-one)))
    where
    L = fst (checked-interval m ws f δ p)
    one : (a b c : Nat) → a ≤ b → b ≤ c → c ≡ a → a ≡ b
    one zero    zero    c       _ _ _ = refl
    one zero    (suc b) zero    _ () _
    one zero    (suc b) (suc c) _ _ ()
    one (suc a) zero    c       () _ _
    one (suc a) (suc b) zero    _ () _
    one (suc a) (suc b) (suc c) p q e = cong suc (one a b c p q (cong pred e))
      where
      pred : Nat → Nat
      pred zero    = zero
      pred (suc n) = n
    low-one : lower m ws δ (walk m ws f δ p) ≡ final m ws δ (tree p)
    low-one = trans (low-is-least m ws f δ p x) (let a , b = in-checked m ws f δ p h in one L (final m ws δ (tree p)) _ a b (most-is-least m ws f δ p x))

  sound : (f : Nat) → Inside (exactly (final m ws δ (tree p))) (interval m ws f δ p)
  sound f = subst (lower m ws δ (walk m ws f δ p) ≤_) (cong low-end (settles (H + f) (exhausts (H + f) δ (tree p) (≤-more H f)))) (rises-by m ws f H δ p)
          , subst (final m ws δ (tree p) ≤_) (sym (same-upper m ws f δ p)) (snd (in-checked m ws f δ p h))
    where H = height (tree p)

  refines : (f : Nat) → Inside (interval m ws (suc f) δ p) (interval m ws f δ p)
  refines f = rises m ws f δ p , subst (upper m ws δ (walk m ws (suc f) δ p) ≤_) (sym (same-upper m ws f δ p)) (subst (_≤ snd (checked-interval m ws f δ p)) (sym (same-upper m ws (suc f) δ p)) (snd (checked-nested m ws f δ p h)))

  refines-by : (f g : Nat) → Inside (interval m ws (g + f) δ p) (interval m ws f δ p)
  refines-by f zero    = ≤-refl (low-end (interval m ws f δ p)) , ≤-refl (high-end (interval m ws f δ p))
  refines-by f (suc g) = let a , b = refines (g + f) ; c , d = refines-by f g in
      ≤-trans (low-end (interval m ws f δ p)) (low-end (interval m ws (g + f) δ p)) (low-end (interval m ws (suc (g + f)) δ p)) c a
    , ≤-trans (high-end (interval m ws (suc (g + f)) δ p)) (high-end (interval m ws (g + f) δ p)) (high-end (interval m ws f δ p)) b d

  -- Bounds that meet are the final number.
  known : (f k : Nat) → interval m ws f δ p ≡ exactly k → final m ws δ (tree p) ≡ k
  known f k e = meet (subst (Inside (exactly (final m ws δ (tree p)))) e (sound f))
    where
    meet : (k ≤ final m ws δ (tree p)) × (final m ws δ (tree p) ≤ k) → final m ws δ (tree p) ≡ k
    meet (a , b) = go (final m ws δ (tree p)) k b a
      where
      go : (a b : Nat) → a ≤ b → b ≤ a → a ≡ b
      go zero    zero    p q = refl
      go (suc a) (suc b) p q = cong suc (go a b p q)
      go zero    (suc b) p ()
      go (suc a) zero    () q
