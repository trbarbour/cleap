{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA32Q, the theorem about the credit. CA32C's hunt has a cost, which depends on
-- neither credit nor luck. If the credit is enough for all of it, the hunt says what CA32C's
-- hunt says, and the rest of the credit is left. Otherwise it is interrupted. In both cases
-- it passes no more choices than it has credit.
module CA32Q.Credit where

open import Agda.Builtin.Nat using (_<_; _-_)
open import Kics.Base
open import Kics.Bag using (sym; trans; cong)
open import Kics.Runtime using (ID; Tree; ret; choice; fail; _≤_; ≤-refl; ≤-suc)
open import CA10E.Budgets using (≤-trans)
open import CA15E.Assignments using (Assignment)
open import CA19G.Index using (Index; none; node; insert)
open import CA32C.Cost using (long; find-reads; over; over-by; passes; passes-by; passes-to; spent; spent-by; spent-to)
open import CA32C.Indexed as Free using (Place; place; Come; to-path; past; Says; path; stopped; and-other; known)
open import CA32Q.Metered

private variable
  A X Y : Set

------------------------------------------------------------------------
-- 1. To pay a sum and go on, or not to be able to

after : Nat → Nat → (Nat → X) → X → X
after zero    c       go-on short = go-on c
after (suc s) zero    go-on short = short
after (suc s) (suc c) go-on short = after s c go-on short

-- One sum after the other is their sum.
after-both : (a b c : Nat) (f : Nat → X) (z : X) → after a c (λ d → after b d f z) z ≡ after (a + b) c f z
after-both zero    b c       f z = refl
after-both (suc a) b zero    f z = refl
after-both (suc a) b (suc c) f z = after-both a b c f z

after-same : (a c : Nat) (f g : Nat → X) (z : X) → ((d : Nat) → f d ≡ g d) → after a c f z ≡ after a c g z
after-same zero    c       f g z h = h c
after-same (suc a) zero    f g z h = refl
after-same (suc a) (suc c) f g z h = after-same a c f g z h

-- A function of the result
after-of : (h : X → Y) (a c : Nat) (f : Nat → X) (z : X) → h (after a c f z) ≡ after a c (λ d → h (f d)) (h z)
after-of h zero    c       f z = refl
after-of h (suc a) zero    f z = refl
after-of h (suc a) (suc c) f z = after-of h a c f z

pays : (s c : Nat) (f : Nat → Within X) → pay s c f ≡ after s c f out
pays zero    zero    f = refl
pays zero    (suc c) f = refl
pays (suc s) zero    f = refl
pays (suc s) (suc c) f = pays s c f

-- Enough, or not
after-enough : (s d : Nat) (f : Nat → X) (z : X) → after s (s + d) f z ≡ f d
after-enough zero    d f z = refl
after-enough (suc s) d f z = after-enough s d f z

after-short : (s c : Nat) (f : Nat → X) (z : X) → suc c ≤ s → after s c f z ≡ z
after-short (suc s) zero    f z h = refl
after-short (suc s) (suc c) f z h = after-short s c f z h

after-either : (s c : Nat) (f : Nat → X) (z : X) → (Σ Nat λ d → after s c f z ≡ f d) ⊎ (after s c f z ≡ z)
after-either zero    c       f z = inl (c , refl)
after-either (suc s) zero    f z = inr refl
after-either (suc s) (suc c) f z = after-either s c f z

------------------------------------------------------------------------
-- 2. One lookup

look-is : (i : ID) (t : Index Bool) (c : Nat) → look-with i t c ≡ after (find-reads i t) c (within (known i t)) out
look-is []          none         c       = refl
look-is []          (node _ _ _) c       = refl
look-is (false ∷ i) none         c       = refl
look-is (true ∷ i)  none         c       = refl
look-is (false ∷ i) (node _ l r) zero    = refl
look-is (true ∷ i)  (node _ l r) zero    = refl
look-is (false ∷ i) (node _ l r) (suc c) = look-is i l c
look-is (true ∷ i)  (node _ l r) (suc c) = look-is i r c

------------------------------------------------------------------------
-- 3. What a hunt costs: the choices that CA32C's hunt passes, and the bits that it reads

module _ (g : Assignment) where

  cost    : Index Bool → Tree A → Nat → Nat
  cost-by : Maybe Bool → Index Bool → ID → Tree A → Tree A → Nat → Nat
  cost-to : Bool → Index Bool → ID → Tree A → Tree A → Nat → Nat
  cost t T              zero    = 0
  cost t (ret _)        (suc m) = 0
  cost t fail           (suc m) = 0
  cost t (choice i l r) (suc m) = suc (find-reads i t + cost-by (known i t) t i l r m)
  cost-by (just false) t i l r m = cost t l (suc m)
  cost-by (just true)  t i l r m = cost t r (suc m)
  cost-by nothing      t i l r m = (long i + long i) + cost-to (g i) t i l r m
  cost-to false t i l r m = cost (insert i false t) l m
  cost-to true  t i l r m = cost (insert i true t) r m

  probe-is  : (t : Index Bool) (T : Tree A) (p c : Nat) → probe g t T p c ≡ after (cost t T p) c (within (Free.probe g t T p)) out
  chosen-is : (b : Maybe Bool) (t : Index Bool) (i : ID) (l r : Tree A) (m c : Nat) → chosen g (within b c) t i l r m ≡ after (cost-by b t i l r m) c (within (Free.chosen g b t i l r m)) out
  guided-is : (b : Bool) (t : Index Bool) (i : ID) (l r : Tree A) (m c : Nat) → guided g b t i l r m c ≡ after (cost-to b t i l r m) c (within (Free.guided g b t i l r m)) out
  probe-is t T              zero    c       = refl
  probe-is t (ret _)        (suc m) c       = refl
  probe-is t fail           (suc m) c       = refl
  probe-is t (choice i l r) (suc m) zero    = refl
  probe-is t (choice i l r) (suc m) (suc c) =
    trans (cong (λ x → chosen g x t i l r m) (look-is i t c))
    (trans (after-of (λ x → chosen g x t i l r m) (find-reads i t) c (within (known i t)) out)
    (trans (after-same (find-reads i t) c _ _ out (chosen-is (known i t) t i l r m))
           (after-both (find-reads i t) (cost-by (known i t) t i l r m) c _ out)))
  chosen-is (just false) t i l r m c = probe-is t l (suc m) c
  chosen-is (just true)  t i l r m c = probe-is t r (suc m) c
  chosen-is nothing      t i l r m c =
    trans (pays (long i + long i) c (guided g (g i) t i l r m))
    (trans (after-same (long i + long i) c _ _ out (guided-is (g i) t i l r m))
           (after-both (long i + long i) (cost-to (g i) t i l r m) c _ out))
  guided-is false t i l r m c = trans (cong (and-other-within g _) (probe-is (insert i false t) l m c)) (after-of (and-other-within g _) (cost (insert i false t) l m) c _ out)
  guided-is true  t i l r m c = trans (cong (and-other-within g _) (probe-is (insert i true t) r m c)) (after-of (and-other-within g _) (cost (insert i true t) r m) c _ out)

  -- THE HUNT: all of it, or an interruption
  hunt-is : (n : Nat) (os : List (Place A)) (c : Nat) → hunt g n os c ≡ after (over g cost n os) c (λ d → Free.hunt g n os , d) (stopped , 0)
  next-is : (n : Nat) (os : List (Place A)) (x : Come A) (c : Nat) → next g n os (within x c) ≡ after (over-by g cost n os x) c (λ d → Free.next g n os x , d) (stopped , 0)
  hunt-is n       []                 c = refl
  hunt-is zero    (_ ∷ _)            c = refl
  hunt-is (suc n) (place t T p ∷ os) c =
    trans (cong (next g n os) (probe-is t T p c))
    (trans (after-of (next g n os) (cost t T p) c _ out)
    (trans (after-same (cost t T p) c _ _ _ (next-is n os (Free.probe g t T p)))
           (after-both (cost t T p) (over-by g cost n os (Free.probe g t T p)) c _ _)))
  next-is n os (to-path t) c = refl
  next-is n os (past left) c = hunt-is n (os ++ left) c

  -- With enough credit it is CA32C's hunt, and the rest is left.
  enough-credit : (n : Nat) (os : List (Place A)) (d : Nat) → hunt g n os (over g cost n os + d) ≡ (Free.hunt g n os , d)
  enough-credit n os d = trans (hunt-is n os _) (after-enough (over g cost n os) d _ _)

  -- With less it is interrupted.
  short-credit : (n : Nat) (os : List (Place A)) (c : Nat) → suc c ≤ over g cost n os → hunt g n os c ≡ (stopped , 0)
  short-credit n os c h = trans (hunt-is n os c) (after-short (over g cost n os) c _ _ h)

  full-or-stopped : (n : Nat) (os : List (Place A)) (c : Nat) → (fst (hunt g n os c) ≡ Free.hunt g n os) ⊎ (fst (hunt g n os c) ≡ stopped)
  full-or-stopped n os c = by (after-either (over g cost n os) c (λ d → Free.hunt g n os , d) (stopped , 0))
    where
    by : _ → _
    by (inl (d , e)) = inl (cong fst (trans (hunt-is n os c) e))
    by (inr e)       = inr (cong fst (trans (hunt-is n os c) e))

  ------------------------------------------------------------------------
  -- 4. The cost is CA32C's two counts together.

  private
    past-suc : (a b : Nat) → a + suc b ≡ suc (a + b)
    past-suc zero    b = refl
    past-suc (suc a) b = cong suc (past-suc a b)

    moved : (a b c : Nat) → (a + b) + c ≡ a + (b + c)
    moved zero    b c = refl
    moved (suc a) b c = cong suc (moved a b c)

    -- a + (p + s) is p + (a + s).
    swapped : (a p s : Nat) → a + (p + s) ≡ p + (a + s)
    swapped a zero    s = refl
    swapped a (suc p) s = trans (past-suc a (p + s)) (cong suc (swapped a p s))

  cost-both : (t : Index Bool) (T : Tree A) (p : Nat) → cost t T p ≡ passes g t T p + spent g t T p
  by-both   : (b : Maybe Bool) (t : Index Bool) (i : ID) (l r : Tree A) (m : Nat) → cost-by b t i l r m ≡ passes-by g b t i l r m + spent-by g b t i l r m
  to-both   : (b : Bool) (t : Index Bool) (i : ID) (l r : Tree A) (m : Nat) → cost-to b t i l r m ≡ passes-to g b t i l r m + spent-to g b t i l r m
  cost-both t T              zero    = refl
  cost-both t (ret _)        (suc m) = refl
  cost-both t fail           (suc m) = refl
  cost-both t (choice i l r) (suc m) = cong suc (trans (cong (find-reads i t +_) (by-both (known i t) t i l r m)) (swapped (find-reads i t) (passes-by g (known i t) t i l r m) _))
  by-both (just false) t i l r m = cost-both t l (suc m)
  by-both (just true)  t i l r m = cost-both t r (suc m)
  by-both nothing      t i l r m = trans (cong ((long i + long i) +_) (to-both (g i) t i l r m)) (swapped (long i + long i) (passes-to g (g i) t i l r m) _)
  to-both false t i l r m = cost-both (insert i false t) l m
  to-both true  t i l r m = cost-both (insert i true t) r m

  over-both : (n : Nat) (os : List (Place A)) → over g cost n os ≡ over g (passes g) n os + over g (spent g) n os
  over-both n       []                 = refl
  over-both zero    (_ ∷ _)            = refl
  over-both (suc n) (place t T p ∷ os) =
    trans (cong (_+ over-by g cost n os x) (cost-both t T p)) (trans (cong ((passes g t T p + spent g t T p) +_) (by x)) (mixed (passes g t T p) (spent g t T p) _ _))
    where
    x = Free.probe g t T p
    by : (x : Come _) → over-by g cost n os x ≡ over-by g (passes g) n os x + over-by g (spent g) n os x
    by (to-path _) = refl
    by (past left) = over-both n (os ++ left)
    mixed : (a b c d : Nat) → (a + b) + (c + d) ≡ (a + c) + (b + d)
    mixed a b c d = trans (moved a b (c + d)) (trans (cong (a +_) (swapped b c d)) (sym (moved a c (b + d))))

  ------------------------------------------------------------------------
  -- 5. The choices that are really passed, also in a hunt that is interrupted. This goes the way
  -- of `probe`. Each of them has paid.

  walks    : Index Bool → Tree A → Nat → Nat → Nat
  walks-by : Within (Maybe Bool) → Index Bool → ID → Tree A → Tree A → Nat → Nat
  walks-to : Bool → Index Bool → ID → Tree A → Tree A → Nat → Within ⊤ → Nat
  walks t T              zero    c       = 0
  walks t (ret _)        (suc m) c       = 0
  walks t fail           (suc m) c       = 0
  walks t (choice i l r) (suc m) zero    = 0
  walks t (choice i l r) (suc m) (suc c) = suc (walks-by (look-with i t c) t i l r m)
  walks-by out                     t i l r m = 0
  walks-by (within (just false) c) t i l r m = walks t l (suc m) c
  walks-by (within (just true)  c) t i l r m = walks t r (suc m) c
  walks-by (within nothing      c) t i l r m = walks-to (g i) t i l r m (pay (long i + long i) c (within tt))
  walks-to b     t i l r m out          = 0
  walks-to false t i l r m (within _ c) = walks (insert i false t) l m c
  walks-to true  t i l r m (within _ c) = walks (insert i true t) r m c

  hunt-walks : Nat → List (Place A) → Nat → Nat
  next-walks : Nat → List (Place A) → Within (Come A) → Nat
  hunt-walks n       []                 c = 0
  hunt-walks zero    (_ ∷ _)            c = 0
  hunt-walks (suc n) (place t T p ∷ os) c = walks t T p c + next-walks n os (probe g t T p c)
  next-walks n os out                    = 0
  next-walks n os (within (to-path _) _) = 0
  next-walks n os (within (past left) c) = hunt-walks n (os ++ left) c

  -- The choices and the credit that is left are at most the credit.
  Fits-in : Nat → Nat → Within X → Set
  Fits-in w c (within _ d) = w + d ≤ c
  Fits-in w c out          = w ≤ c

  private
    look-fits : (i : ID) (t : Index Bool) (c : Nat) → Fits-in 0 c (look-with i t c)
    look-fits []          none         c       = ≤-refl c
    look-fits []          (node _ _ _) c       = ≤-refl c
    look-fits (false ∷ i) none         c       = ≤-refl c
    look-fits (true ∷ i)  none         c       = ≤-refl c
    look-fits (false ∷ i) (node _ l r) zero    = tt
    look-fits (true ∷ i)  (node _ l r) zero    = tt
    look-fits (false ∷ i) (node _ l r) (suc c) = less (look-with i l c) (look-fits i l c)
      where
      less : (x : Within (Maybe Bool)) → Fits-in 0 c x → Fits-in 0 (suc c) x
      less (within _ d) h = ≤-suc d c h
      less out          h = tt
    look-fits (true ∷ i)  (node _ l r) (suc c) = less (look-with i r c) (look-fits i r c)
      where
      less : (x : Within (Maybe Bool)) → Fits-in 0 c x → Fits-in 0 (suc c) x
      less (within _ d) h = ≤-suc d c h
      less out          h = tt

    minus-low : (c s : Nat) → c - s ≤ c
    minus-low c       zero    = ≤-refl c
    minus-low zero    (suc s) = tt
    minus-low (suc c) (suc s) = ≤-suc (c - s) c (minus-low c s)

    more : (w c c′ : Nat) (x : Within X) → c ≤ c′ → Fits-in w c x → Fits-in w c′ x
    more w c c′ (within _ d) h k = ≤-trans (w + d) c c′ k h
    more w c c′ out          h k = ≤-trans w c c′ k h

    with-other : (o : Place A) (w c : Nat) (x : Within (Come A)) → Fits-in w c x → Fits-in w c (and-other-within g o x)
    with-other o w c (within _ _) h = h
    with-other o w c out          h = h

  walks-low : (t : Index Bool) (T : Tree A) (p c : Nat) → Fits-in (walks t T p c) c (probe g t T p c)
  by-low    : (x : Within (Maybe Bool)) (c : Nat) → Fits-in 0 c x → (t : Index Bool) (i : ID) (l r : Tree A) (m : Nat) → Fits-in (walks-by x t i l r m) c (chosen g x t i l r m)
  to-low    : (b : Bool) (t : Index Bool) (i : ID) (l r : Tree A) (m c : Nat) → Fits-in (walks-to b t i l r m (within tt c)) c (guided g b t i l r m c)
  walks-low t T              zero    c       = ≤-refl c
  walks-low t (ret _)        (suc m) c       = ≤-refl c
  walks-low t fail           (suc m) c       = ≤-refl c
  walks-low t (choice i l r) (suc m) zero    = tt
  walks-low t (choice i l r) (suc m) (suc c) = one-more (chosen g (look-with i t c) t i l r m) (by-low (look-with i t c) c (look-fits i t c) t i l r m)
    where
    one-more : (x : Within (Come _)) {w : Nat} → Fits-in w c x → Fits-in (suc w) (suc c) x
    one-more (within _ _) h = h
    one-more out          h = h
  by-low out                     c h t i l r m = tt
  by-low (within (just false) d) c h t i l r m = more _ d c (probe g t l (suc m) d) h (walks-low t l (suc m) d)
  by-low (within (just true)  d) c h t i l r m = more _ d c (probe g t r (suc m) d) h (walks-low t r (suc m) d)
  by-low (within nothing      d) c h t i l r m = paid
    where
    s = long i + long i
    paid : Fits-in (walks-to (g i) t i l r m (pay s d (within tt))) c (pay s d (guided g (g i) t i l r m))
    paid with d < s
    ... | true  = tt
    ... | false = more _ (d - s) c (guided g (g i) t i l r m (d - s)) (≤-trans (d - s) d c (minus-low d s) h) (to-low (g i) t i l r m (d - s))
  to-low false t i l r m c = with-other _ _ c (probe g (insert i false t) l m c) (walks-low (insert i false t) l m c)
  to-low true  t i l r m c = with-other _ _ c (probe g (insert i true t) r m c) (walks-low (insert i true t) r m c)

  -- WHATEVER THE NUMBER OF PROBES AND THE TREE ARE
  hunt-walks-low : (n : Nat) (os : List (Place A)) (c : Nat) → hunt-walks n os c ≤ c
  hunt-walks-low n       []                 c = tt
  hunt-walks-low zero    (_ ∷ _)            c = tt
  hunt-walks-low (suc n) (place t T p ∷ os) c = by (probe g t T p c) (walks-low t T p c)
    where
    w = walks t T p c
    add : (a b d : Nat) → b ≤ d → a + b ≤ a + d
    add zero    b d h = h
    add (suc a) b d h = add a b d h
    nil : (a : Nat) → a + 0 ≡ a
    nil zero    = refl
    nil (suc a) = cong suc (nil a)
    at-end : (d : Nat) → w + d ≤ c → w + 0 ≤ c
    at-end d h = ≤-trans (w + 0) (w + d) c (add w 0 d tt) h
    by : (x : Within (Come _)) → Fits-in w c x → w + next-walks n os x ≤ c
    by out                    h = low (w + 0) (nil w) h
      where
      low : (a : Nat) → a ≡ w → w ≤ c → a ≤ c
      low a refl h = h
    by (within (to-path _) d) h = at-end d h
    by (within (past left) d) h = ≤-trans (w + hunt-walks n (os ++ left) d) (w + d) c (add w _ d (hunt-walks-low n (os ++ left) d)) h
