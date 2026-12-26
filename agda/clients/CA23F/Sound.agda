{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA23F, the theorems. The numbers belong to CA20D's own account. The final number of
-- winning assignments lies between them at every fuel. More fuel never widens the interval,
-- and an exhausted search closes it. The request covers the plan.
module CA23F.Sound where

open import Kics.Base
open import Agda.Builtin.Nat using (_*_)
open import Kics.Bag using (sym ; trans ; cong ; subst)
open import Kics.Runtime hiding (≤-refl)
open import CA14C.Program
open import CA14C.Project using (size)
open import CA18D.Word using (need ; length)
open import CA19B.Told using (solved)
open import CA19B.Plan using (Plan ; block ; split ; tree ; Route)
open import CA20C.Assign using (Named)
open import CA20C.Partition using (Covers ; CoversC ; Asks-only ; covers)
open import CA20D.Account
open import CA20D.InPlace using (in-two-parts ; pay-on ; runtime ; told-++)
open import CA21E.Fates using (two^ ; winning ; losing ; halting ; tally ; count)
open import CA21E.Exact using (whole-power)
open import CA20C.Ends using (endsC)
open import CA23F.Interval
open import CA23F.Numbers
open import CA23F.Truth

private variable
  A : Set

------------------------------------------------------------------------
-- 1. The account is CA20D's, and so is the status.

private
  map-++ : {B C : Set} (h : B → C) (xs ys : List B) → map h (xs ++ ys) ≡ map h xs ++ map h ys
  map-++ h []       ys = refl
  map-++ h (x ∷ xs) ys = cong (h x ∷_) (map-++ h xs ys)

  untag : {B C : Set} (c : C) (xs : List B) → map fst (map (_, c) xs) ≡ xs
  untag c []       = refl
  untag c (x ∷ xs) = cong (x ∷_) (untag c xs)

  two : {B C D : Set} (f : B → C → D) {b b′ : B} {c c′ : C} → b ≡ b′ → c ≡ c′ → f b c ≡ f b′ c′
  two f refl refl = refl

module _ (m : Nat) (ws : Keys m) where

  actual : (f : Nat) (δ : Decisions) (π : Route) (p : Plan A) → map fst (tagged m ws f δ π p) ≡ account f δ π p
  actual f δ π (block n ks gs g) = untag _ (settle (left-to-pay (need n δ ks) f) δ π n ks gs g)
  actual f δ π (split i p q)     = go (decided i δ) f
    where
    go : (c : Maybe Bool) (f : Nat) → map fst (taggedC m ws c f δ π i p q) ≡ accountC c f δ π i p q
    go (just false) f       = actual f δ _ p
    go (just true)  f       = actual f δ _ q
    go nothing      zero    = refl
    go nothing      (suc f) = trans (map-++ fst (tagged m ws f _ _ p) _) (two _++_ (actual f _ _ p) (actual f _ _ q))

  same-state : (f : Nat) (δ : Decisions) (p : Plan A) → state (reported m ws f δ p) ≡ status (search f δ (tree p))
  same-state f δ p = cong status (trans (cong told-by (actual f δ [] p)) (sym (runtime p f δ [])))

------------------------------------------------------------------------
-- 2. Bounds in bounds

-- `b` lies inside `c`.
Inside : Bounds → Bounds → Set
Inside b c = (least c ≤ least b) × (most b ≤ most c)

private
  inside-refl : (b : Bounds) → Inside b b
  inside-refl (a to b) = ≤-refl a , ≤-refl b

  inside-at : {b b′ c c′ : Bounds} → b′ ≡ b → c′ ≡ c → Inside b c → Inside b′ c′
  inside-at refl refl h = h

  inside-⊕ : (b b′ c c′ : Bounds) → Inside b c → Inside b′ c′ → Inside (b ⊕ b′) (c ⊕ c′)
  inside-⊕ (a to b) (a′ to b′) (c to d) (c′ to d′) (p , q) (p′ , q′) = ≤-plus c a c′ a′ p p′ , ≤-plus b d b′ d′ q q′

module _ (m : Nat) (ws : Keys m) where

  private
    sum-++ : (xs ys : List (Item A × Nat)) → sum m ws (xs ++ ys) ≡ sum m ws xs ⊕ sum m ws ys
    sum-++ []       ys = refl
    sum-++ (x ∷ xs) ys = trans (cong (bounds-of m ws x ⊕_) (sum-++ xs ys)) (two _to_ (sym (+-assoc (least (bounds-of m ws x)) _ _)) (sym (+-assoc (most (bounds-of m ws x)) _ _)))

    sum-one : (x : Item A × Nat) → sum m ws (x ∷ []) ≡ bounds-of m ws x
    sum-one x = two _to_ (+-zero _) (+-zero _)

    -- The two sides of an open requested key share the rows.
    halves : (δ : Decisions) (i : ID) → decided i δ ≡ nothing → Named m ws i → all-rows m ws ((i , false) ∷ δ) + all-rows m ws ((i , true) ∷ δ) ≡ all-rows m ws δ
    halves δ i u n = trans (cong (all-rows m ws ((i , false) ∷ δ) +_) (sym (+-zero _))) (trans (sym (+-zero _)) (go nothing u (n , tt , tt)))
      where
      go : (c : Maybe Bool) → decided i δ ≡ c → CoversC {A = Nat} c m ws δ i fail fail → let t = tally m ws δ (endsC {A = Nat} c 1 δ i fail fail) in winning t + (losing t + halting t) ≡ all-rows m ws δ
      go c refl h = whole-power m ws δ (choice i fail fail) h 1

  -- A block's solutions, with their weights, are among the rows.
  block-fits : (n : Nat) (δ : Decisions) (ks : Keys n) (gs : Guards n) (g : Bits n → A) → Covers m ws δ (tree (block n ks gs g))
             → size (solved n δ ks gs) * per-row m ws n δ ks ≤ all-rows m ws δ
  block-fits n δ ks gs g h = subst (_≤ all-rows m ws δ) (block-count m ws n F δ ks gs g (enough (need n δ ks)))
    (≤-trans (winning (count m ws F δ t)) _ _ (≤-more (winning (count m ws F δ t)) _) (≤-same (whole-power m ws δ t h F)))
    where
    F = need n δ ks
    t = tree (block n ks gs g)
    enough : (k : Nat) → left-to-pay k k ≡ nothing
    enough zero    = refl
    enough (suc k) = enough k

  private
    -- One question to the solver bounds the block from both sides.
    asked-right : {X : Set} (xs : List X) (w r : Nat) → size xs * w ≤ r → Inside (exactly (size xs * w)) (if-some xs (w to r))
    asked-right []       w r h = tt , tt
    asked-right (x ∷ xs) w r h = ≤-more w (size xs * w) , h

    -- And the bounds of a stopped item don't leave the item's rows.
    asked-below : {X : Set} (xs : List X) (w r : Nat) → most (if-some xs (w to r)) ≤ r
    asked-below []      w r = tt
    asked-below (_ ∷ _) w r = ≤-refl r

  capped : (f : Nat) (δ : Decisions) (π : Route) (p : Plan A) → Covers m ws δ (tree p) → most (sum m ws (tagged m ws f δ π p)) ≤ all-rows m ws δ
  capped f δ π (block n ks gs g) h = go (left-to-pay (need n δ ks) f)
    where
    go : (o : Maybe Nat) → most (sum m ws (map (_, per-row m ws n δ ks) (settle o δ π n ks gs g))) ≤ all-rows m ws δ
    go nothing  = subst (_≤ all-rows m ws δ) (sym (trans (+-zero (size (map g (solved n δ ks gs)) * per-row m ws n δ ks)) (cong (_* per-row m ws n δ ks) (size-map g (solved n δ ks gs))))) (block-fits n δ ks gs g h)
    go (just _) = subst (_≤ all-rows m ws δ) (sym (+-zero (most (if-some (solved n δ ks gs) (per-row m ws n δ ks to all-rows m ws δ))))) (asked-below (solved n δ ks gs) (per-row m ws n δ ks) (all-rows m ws δ))
  capped f δ π (split i p q)     h = go (decided i δ) refl f h
    where
    go : (c : Maybe Bool) → decided i δ ≡ c → (f : Nat) → CoversC c m ws δ i (tree p) (tree q) → most (sum m ws (taggedC m ws c f δ π i p q)) ≤ all-rows m ws δ
    go (just false) u f       h           = capped f δ _ p h
    go (just true)  u f       h           = capped f δ _ q h
    go nothing      u zero    h           = ≤-same (+-zero (all-rows m ws δ))
    go nothing      u (suc f) (n , a , b) = subst (_≤ all-rows m ws δ) (sym (cong most (sum-++ (tagged m ws f ((i , false) ∷ δ) _ p) _)))
      (≤-trans (most (sum m ws (tagged m ws f ((i , false) ∷ δ) (π ▹ (i , false)) p)) + most (sum m ws (tagged m ws f ((i , true) ∷ δ) (π ▹ (i , true)) q))) (all-rows m ws ((i , false) ∷ δ) + all-rows m ws ((i , true) ∷ δ)) _ (≤-plus (most (sum m ws (tagged m ws f ((i , false) ∷ δ) (π ▹ (i , false)) p))) (all-rows m ws ((i , false) ∷ δ)) (most (sum m ws (tagged m ws f ((i , true) ∷ δ) (π ▹ (i , true)) q))) (all-rows m ws ((i , true) ∷ δ)) (capped f _ _ p a) (capped f _ _ q b)) (≤-same (halves δ i u n)))

------------------------------------------------------------------------
-- 3. More fuel never widens the interval.

  narrows : (f g : Nat) (δ : Decisions) (π : Route) (p : Plan A) → Covers m ws δ (tree p) → Inside (sum m ws (tagged m ws (f + g) δ π p)) (sum m ws (tagged m ws f δ π p))
  narrows f g δ π (block n ks gs h) c = subst (λ o → Inside (at o) (at (left-to-pay (need n δ ks) f))) (in-two-parts (need n δ ks) f g) (go (left-to-pay (need n δ ks) f))
    where
    w = per-row m ws n δ ks
    at : Maybe Nat → Bounds
    at o = sum m ws (map (_, w) (settle o δ π n ks gs h))
    later : (r : Nat) (o : Maybe Nat) → Inside (at o) (at (just r))
    later r nothing  = inside-at (trans (sum-one (have (map h (solved n δ ks gs)) , w)) (cong (λ k → exactly (k * w)) (size-map h (solved n δ ks gs)))) (sum-one (wait (held δ π (part n ks gs h r)) , w))
      (asked-right (solved n δ ks gs) w (all-rows m ws δ) (block-fits n δ ks gs h c))
    later r (just _) = inside-refl (at (just r))
    go : (o : Maybe Nat) → Inside (at (pay-on o g)) (at o)
    go nothing  = inside-refl (at nothing)
    go (just r) = later r (left-to-pay (suc r) g)
  narrows f g δ π (split i p q)     c = go (decided i δ) refl f c
    where
    go : (d : Maybe Bool) → decided i δ ≡ d → (f : Nat) → CoversC d m ws δ i (tree p) (tree q) → Inside (sum m ws (taggedC m ws d (f + g) δ π i p q)) (sum m ws (taggedC m ws d f δ π i p q))
    go (just false) u f       c           = narrows f g δ _ p c
    go (just true)  u f       c           = narrows f g δ _ q c
    go nothing      u zero    c           = tt , ≤-trans (most (sum m ws (taggedC m ws nothing g δ π i p q))) (all-rows m ws δ) (all-rows m ws δ + 0) (ran g) (≤-same (sym (+-zero (all-rows m ws δ))))
      where
      ran : (g : Nat) → most (sum m ws (taggedC m ws nothing g δ π i p q)) ≤ all-rows m ws δ
      ran g = subst (λ d → most (sum m ws (taggedC m ws d g δ π i p q)) ≤ all-rows m ws δ) u (capped g δ π (split i p q) (subst (λ d → CoversC d m ws δ i (tree p) (tree q)) (sym u) c))
    go nothing      u (suc f) (n , a , b) = inside-at (sum-++ (now p false) (now q true)) (sum-++ (old p false) (old q true))
      (inside-⊕ (sum m ws (now p false)) (sum m ws (now q true)) (sum m ws (old p false)) (sum m ws (old q true)) (narrows f g ((i , false) ∷ δ) _ p a) (narrows f g ((i , true) ∷ δ) _ q b))
      where
      now old : Plan _ → Bool → List (Item _ × Nat)
      now p b = tagged m ws (f + g) ((i , b) ∷ δ) (π ▹ (i , b)) p
      old p b = tagged m ws f ((i , b) ∷ δ) (π ▹ (i , b)) p

------------------------------------------------------------------------
-- 4. An exhausted search closes it, at the sum over the blocks.

  private
    split-done : (p q : Status) → Exhausted (both p q) → Exhausted p × Exhausted q
    split-done exhausted q e = tt , e

  closes : (f : Nat) (δ : Decisions) (π : Route) (p : Plan A) → Exhausted (status (told-by (account f δ π p))) → sum m ws (tagged m ws f δ π p) ≡ exactly (by-blocks m ws δ p)
  closes f δ π (block n ks gs g) x = go (left-to-pay (need n δ ks) f) x
    where
    go : (o : Maybe Nat) → Exhausted (status (told-by (settle o δ π n ks gs g))) → sum m ws (map (_, per-row m ws n δ ks) (settle o δ π n ks gs g)) ≡ exactly (size (solved n δ ks gs) * per-row m ws n δ ks)
    go nothing  x = trans (sum-one (have (map g (solved n δ ks gs)) , per-row m ws n δ ks)) (cong (λ k → exactly (k * per-row m ws n δ ks)) (size-map g (solved n δ ks gs)))
    go (just _) ()
  closes f δ π (split i p q)     x = go (decided i δ) f x
    where
    go : (d : Maybe Bool) (f : Nat) → Exhausted (status (told-by (accountC d f δ π i p q))) → sum m ws (taggedC m ws d f δ π i p q) ≡ exactly (by-blocksC d m ws δ i p q)
    go (just false) f       x = closes f δ _ p x
    go (just true)  f       x = closes f δ _ q x
    go nothing      zero    ()
    go nothing      (suc f) x = let a , b = split-done (status (told-by l)) _ (subst (λ o → Exhausted (status o)) (told-++ l _) x) in
      trans (sum-++ (tagged m ws f _ _ p) _) (two _⊕_ (closes f _ _ p a) (closes f _ _ q b))
      where l = account f ((i , false) ∷ δ) _ p

------------------------------------------------------------------------
-- 5. What a caller has

module _ (m : Nat) (ws : Keys m) (δ : Decisions) (p : Plan A) (asks : Asks-only m ws δ p) where

  nested : (f g : Nat) → Inside (interval m ws (f + g) δ p) (interval m ws f δ p)
  nested f g = narrows m ws f g δ [] p (covers m ws δ p asks)

  settled : (f : Nat) → Exhausted (status (search f δ (tree p))) → interval m ws f δ p ≡ exactly (final m ws δ p)
  settled f x = trans (closes m ws f δ [] p (subst (λ o → Exhausted (status o)) (runtime p f δ []) x)) (cong exactly (sym (by-blocks-final m ws δ p asks)))

  in-interval : (f : Nat) → Inside (exactly (final m ws δ p)) (interval m ws f δ p)
  in-interval f = subst (λ b → Inside b (interval m ws f δ p)) (settled (f + H) (exhausts (f + H) δ (tree p) (subst (H ≤_) (+-comm H f) (≤-more H f)))) (nested f H)
    where H = height (tree p)

------------------------------------------------------------------------
-- 6. The number of questions: at most one for each item that waits

few-questions : (is : Account A) → asked is ≤ length (waiting is)
few-questions []                                       = tt
few-questions (have _ ∷ is)                            = few-questions is
few-questions (wait (held _ _ (unsplit _ _ _)) ∷ is)   = ≤-trans (asked is) (length (waiting is)) (suc (length (waiting is))) (few-questions is) (≤-plus 0 1 (length (waiting is)) (length (waiting is)) tt (≤-refl (length (waiting is))))
few-questions (wait (held _ _ (part _ _ _ _ _)) ∷ is)  = few-questions is
