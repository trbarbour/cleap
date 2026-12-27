{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA25D, the theorems. The number of free positions gives the number of solutions, and with
-- the weight of one solution the number of assignments that win a block, whatever is paid of it.
-- For a plan the bounds are sound, never widen with fuel, lie inside CA23F's, and meet as soon as
-- the splits are paid. The request covers the plan.
module CA25D.Exact where

open import Kics.Base
open import Agda.Builtin.Nat using (_*_)
open import Kics.Bag using (sym ; trans ; cong ; subst)
open import Kics.Runtime using (Decisions ; ID ; decided ; Exhausted ; Status ; status ; search ; _≤_)
open import CA13H.Store using (Store)
open import CA13H.Enumerate using (listed ; listed? ; models ; listed-count) renaming (count to how-many)
open import CA14C.Program hiding (models)
open import CA14C.Project using (size)
open import CA15A.Solve using (store)
open import CA15A.Translate using (row)
open import CA18D.Word using (need)
open import CA19B.Told using (told ; solved)
open import CA19B.Plan using (Plan ; block ; split ; tree ; Route)
open import CA20C.Assign using (Named)
open import CA20C.Partition using (Covers ; CoversC ; Asks-only ; covers)
open import CA20D.Account
open import CA21E.Fates using (two^)
open import CA23F.Interval using (Bounds ; _to_ ; least ; most ; _⊕_ ; exactly ; all-rows ; per-row ; if-some ; tagged ; taggedC ; bounds-of ; sum ; state)
  renaming (interval to asking ; reported to asking-reported)
open import CA23F.Numbers
open import CA23F.Sound using (actual ; Inside ; block-fits ; capped ; same-state)
open import CA23F.Truth using (final ; by-blocks ; by-blocksC ; by-blocks-final)
open import CA25D.Direct

private variable
  A : Set

------------------------------------------------------------------------
-- 1. The number of solutions, without a list

private
  doubled : (a : Nat) → a + a ≡ a * 2
  doubled zero    = refl
  doubled (suc a) = cong suc (trans (+-suc a a) (cong suc (doubled a)))

models-free : (n : Nat) (σ : Store n) → models n σ ≡ two^ (free n σ)
models-free zero    σ             = refl
models-free (suc n) (σ , nothing) = trans (plus (models-free n σ) (models-free n σ)) (doubled (two^ (free n σ)))
models-free (suc n) (σ , just _)  = models-free n σ

private
  same-length : (xs : List A) → size xs ≡ how-many xs
  same-length []       = refl
  same-length (_ ∷ xs) = cong suc (same-length xs)

  in-store : (n : Nat) (r : Maybe (Store n)) → size (listed? n r) ≡ power (classes-in n r)
  in-store n nothing  = refl
  in-store n (just σ) = trans (same-length (listed n σ)) (trans (listed-count n σ) (models-free n σ))

counts : (n : Nat) (δ : Decisions) (ks : Keys n) (gs : Guards n) → size (solved n δ ks gs) ≡ solutions n δ ks gs
counts n δ ks gs = trans (size-map (row n) (listed? n r)) (in-store n r)
  where r = store n (told n δ ks ++ gs)

------------------------------------------------------------------------
-- 2. A block. No fuel is in the statement.

module _ (m : Nat) (ws : Keys m) where

  weighted : (n : Nat) (δ : Decisions) (ks : Keys n) (gs : Guards n) → size (solved n δ ks gs) * per-row m ws n δ ks ≡ winners m ws n δ ks gs
  weighted n δ ks gs = cong (_* per-row m ws n δ ks) (counts n δ ks gs)

  block-wins : (n : Nat) (δ : Decisions) (ks : Keys n) (gs : Guards n) (g : Bits n → A) → Asks-only m ws δ (block n ks gs g)
             → final m ws δ (block n ks gs g) ≡ winners m ws n δ ks gs
  block-wins n δ ks gs g asks = trans (by-blocks-final m ws δ (block n ks gs g) asks) (weighted n δ ks gs)

------------------------------------------------------------------------
-- 3. Plans: inside CA23F's bounds

private
  two : {B C D : Set} (f : B → C → D) {b b′ : B} {c c′ : C} → b ≡ b′ → c ≡ c′ → f b c ≡ f b′ c′
  two f refl refl = refl

  map-++ : {B C : Set} (h : B → C) (xs ys : List B) → map h (xs ++ ys) ≡ map h xs ++ map h ys
  map-++ h []       ys = refl
  map-++ h (x ∷ xs) ys = cong (h x ∷_) (map-++ h xs ys)

  inside-refl : (b : Bounds) → Inside b b
  inside-refl (a to b) = ≤-refl a , ≤-refl b

  inside-trans : (b c d : Bounds) → Inside b c → Inside c d → Inside b d
  inside-trans (a to b) (a′ to b′) (a″ to b″) (p , q) (p′ , q′) = ≤-trans a″ a′ a p′ p , ≤-trans b b′ b″ q q′

  inside-⊕ : (b b′ c c′ : Bounds) → Inside b c → Inside b′ c′ → Inside (b ⊕ b′) (c ⊕ c′)
  inside-⊕ (a to b) (a′ to b′) (c to d) (c′ to d′) (p , q) (p′ , q′) = ≤-plus c a c′ a′ p p′ , ≤-plus b d b′ d′ q q′

  asked-right : {X : Set} (xs : List X) (w r : Nat) → size xs * w ≤ r → Inside (exactly (size xs * w)) (if-some xs (w to r))
  asked-right []       w r h = tt , tt
  asked-right (_ ∷ xs) w r h = ≤-more w (size xs * w) , h

module _ (m : Nat) (ws : Keys m) where

  private
    sum-++ : (xs ys : List (Item A × Nat)) → sum m ws (xs ++ ys) ≡ sum m ws xs ⊕ sum m ws ys
    sum-++ []       ys = refl
    sum-++ (x ∷ xs) ys = trans (cong (bounds-of m ws x ⊕_) (sum-++ xs ys)) (two _to_ (sym (+-assoc (least (bounds-of m ws x)) _ _)) (sym (+-assoc (most (bounds-of m ws x)) _ _)))

    sum-one : (x : Item A × Nat) → sum m ws (x ∷ []) ≡ bounds-of m ws x
    sum-one x = two _to_ (+-zero _) (+-zero _)

  sharper-at : (f : Nat) (δ : Decisions) (π : Route) (p : Plan A) → Covers m ws δ (tree p) → Inside (interval m ws f δ p) (sum m ws (tagged m ws f δ π p))
  sharper-at f δ π (block n ks gs g) c = subst (λ k → Inside (exactly k) (at (left-to-pay (need n δ ks) f))) (weighted m ws n δ ks gs) (go (left-to-pay (need n δ ks) f))
    where
    w = per-row m ws n δ ks
    N = size (solved n δ ks gs) * w
    at : Maybe Nat → Bounds
    at o = sum m ws (map (_, w) (settle o δ π n ks gs g))
    go : (o : Maybe Nat) → Inside (exactly N) (at o)
    go nothing  = subst (Inside (exactly N)) (sym (trans (sum-one (have (map g (solved n δ ks gs)) , w)) (cong (λ k → exactly (k * w)) (size-map g (solved n δ ks gs))))) (inside-refl (exactly N))
    go (just r) = subst (Inside (exactly N)) (sym (sum-one (wait (held δ π (part n ks gs g r)) , w))) (asked-right (solved n δ ks gs) w (all-rows m ws δ) (block-fits m ws n δ ks gs g c))
  sharper-at f δ π (split i p q) c = go (decided i δ) f c
    where
    go : (d : Maybe Bool) (f : Nat) → CoversC d m ws δ i (tree p) (tree q) → Inside (intervalC m ws d f δ i p q) (sum m ws (taggedC m ws d f δ π i p q))
    go (just false) f       c           = sharper-at f δ _ p c
    go (just true)  f       c           = sharper-at f δ _ q c
    go nothing      zero    c           = tt , ≤-same (sym (+-zero (all-rows m ws δ)))
    go nothing      (suc f) (_ , a , b) = subst (Inside (interval m ws f ((i , false) ∷ δ) p ⊕ interval m ws f ((i , true) ∷ δ) q)) (sym (sum-++ (old p false) (old q true)))
      (inside-⊕ (interval m ws f ((i , false) ∷ δ) p) (interval m ws f ((i , true) ∷ δ) q) (sum m ws (old p false)) (sum m ws (old q true)) (sharper-at f _ _ p a) (sharper-at f _ _ q b))
      where
      old : Plan _ → Bool → List (Item _ × Nat)
      old p b = tagged m ws f ((i , b) ∷ δ) (π ▹ (i , b)) p

------------------------------------------------------------------------
-- 4. More fuel never widens them.

  narrows : (f g : Nat) (δ : Decisions) (p : Plan A) → Covers m ws δ (tree p) → Inside (interval m ws (f + g) δ p) (interval m ws f δ p)
  narrows f g δ (block n ks gs h) c = inside-refl (exactly (winners m ws n δ ks gs))
  narrows f g δ (split i p q)     c = go (decided i δ) refl f c
    where
    go : (d : Maybe Bool) → decided i δ ≡ d → (f : Nat) → CoversC d m ws δ i (tree p) (tree q) → Inside (intervalC m ws d (f + g) δ i p q) (intervalC m ws d f δ i p q)
    go (just false) u f       c           = narrows f g δ p c
    go (just true)  u f       c           = narrows f g δ q c
    go nothing      u zero    c           = tt , subst (λ d → most (intervalC m ws d g δ i p q) ≤ all-rows m ws δ) u
      (≤-trans (most (interval m ws g δ s)) (most (sum m ws (tagged m ws g δ [] s))) (all-rows m ws δ) (snd (sharper-at g δ [] s whole)) (capped m ws g δ [] s whole))
      where
      s = split i p q
      whole = subst (λ d → CoversC d m ws δ i (tree p) (tree q)) (sym u) c
    go nothing      u (suc f) (_ , a , b) = inside-⊕ (interval m ws (f + g) ((i , false) ∷ δ) p) (interval m ws (f + g) ((i , true) ∷ δ) q) (interval m ws f ((i , false) ∷ δ) p) (interval m ws f ((i , true) ∷ δ) q)
      (narrows f g _ p a) (narrows f g _ q b)

------------------------------------------------------------------------
-- 5. Fuel for the splits is enough. The draws of the blocks need none.

greater : Nat → Nat → Nat
greater zero    b       = b
greater (suc a) zero    = suc a
greater (suc a) (suc b) = suc (greater a b)

splits : Plan A → Nat
splits (block _ _ _ _) = 0
splits (split _ p q)   = suc (greater (splits p) (splits q))

private
  left-in : (a b : Nat) → a ≤ greater a b
  left-in zero    b       = tt
  left-in (suc a) zero    = ≤-refl a
  left-in (suc a) (suc b) = left-in a b

  right-in : (a b : Nat) → b ≤ greater a b
  right-in zero    b       = ≤-refl b
  right-in (suc a) zero    = tt
  right-in (suc a) (suc b) = right-in a b

  up : (a : Nat) → a ≤ suc a
  up zero    = tt
  up (suc a) = up a

module _ (m : Nat) (ws : Keys m) where

  complete : (f : Nat) (δ : Decisions) (p : Plan A) → splits p ≤ f → interval m ws f δ p ≡ exactly (by-blocks m ws δ p)
  complete f δ (block n ks gs g) h = cong exactly (sym (weighted m ws n δ ks gs))
  complete f δ (split i p q)     h = go (decided i δ) f h
    where
    l = splits p
    r = splits q
    go : (d : Maybe Bool) (f : Nat) → suc (greater l r) ≤ f → intervalC m ws d f δ i p q ≡ exactly (by-blocksC d m ws δ i p q)
    go d            zero    ()
    go (just false) (suc f) h = complete (suc f) δ p (≤-trans l (greater l r) (suc f) (left-in l r) (≤-trans (greater l r) f (suc f) h (up f)))
    go (just true)  (suc f) h = complete (suc f) δ q (≤-trans r (greater l r) (suc f) (right-in l r) (≤-trans (greater l r) f (suc f) h (up f)))
    go nothing      (suc f) h = two _⊕_ (complete f _ p (≤-trans l (greater l r) f (left-in l r) h)) (complete f _ q (≤-trans r (greater l r) f (right-in l r) h))

------------------------------------------------------------------------
-- 6. What a caller has

module _ (m : Nat) (ws : Keys m) (δ : Decisions) (p : Plan A) (asks : Asks-only m ws δ p) where

  private c = covers m ws δ p asks

  sharper : (f : Nat) → Inside (interval m ws f δ p) (asking m ws f δ p)
  sharper f = sharper-at m ws f δ [] p c

  refines : (f g : Nat) → Inside (interval m ws (f + g) δ p) (interval m ws f δ p)
  refines f g = narrows m ws f g δ p c

  splits-paid : (f : Nat) → splits p ≤ f → interval m ws f δ p ≡ exactly (final m ws δ p)
  splits-paid f h = trans (complete m ws f δ p h) (cong exactly (sym (by-blocks-final m ws δ p asks)))

  sound : (f : Nat) → Inside (exactly (final m ws δ p)) (interval m ws f δ p)
  sound f = subst (λ b → Inside b (interval m ws f δ p)) (splits-paid (f + S) (subst (S ≤_) (+-comm S f) (≤-more S f))) (refines f S)
    where S = splits p

  -- Bounds that meet are the final number. It says nothing about the status.
  known : (f k : Nat) → interval m ws f δ p ≡ exactly k → final m ws δ p ≡ k
  known f k e = squeeze (final m ws δ p) k (subst (Inside (exactly (final m ws δ p))) e (sound f))
    where
    squeeze : (a b : Nat) → (b ≤ a) × (a ≤ b) → a ≡ b
    squeeze zero    zero    h = refl
    squeeze (suc a) (suc b) h = cong suc (squeeze a b h)
    squeeze zero    (suc b) (() , _)
    squeeze (suc a) zero    (_ , ())

-- The status is CA23F's, which is the search's own.
search-state : (m : Nat) (ws : Keys m) (f : Nat) (δ : Decisions) (p : Plan A) → state (reported m ws f δ p) ≡ status (search f δ (tree p))
search-state m ws f δ p = trans (sym (same m ws f δ p)) (same-state m ws f δ p)
  where
  same : (m : Nat) (ws : Keys m) (f : Nat) (δ : Decisions) (p : Plan _) → state (asking-reported m ws f δ p) ≡ state (reported m ws f δ p)
  same m ws f δ p = cong (λ is → status (told-by is)) (actual m ws f δ [] p)
