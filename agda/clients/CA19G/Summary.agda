{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA19G, the second change: a lifted number with the range of each branch kept at its
-- choices, computed once. The bits that a number needs are found without entering a branch
-- whose range has no value that passes. They are proved to be CA18B's bits. A decision goes
-- to a branch, and the range that is kept there holds every value that is then possible.
module CA19G.Summary where

open import Kics.Base
open import Kics.Bag using (trans; sym; cong; subst)
open import Kics.Runtime using (ID; _≤_; ≤-refl; ≤-suc)
open import Kics.Types using (Natᴸ; zeroᴸ; sucᴸ; choiceᴺ; failᴺ)
open import Agda.Builtin.Nat using () renaming (_<_ to _<ᵇ_)
open import CA15E.Assignments using (Assignment)
open import CA15E.Prune using (at-most)
open import CA18B.Numbers
open import CA18B.Hints using (times; fits)

data Summed : Set where
  zeroˢ   : Summed
  sucˢ    : Summed → Summed
  choiceˢ : ID → Range → Summed → Range → Summed → Summed
  failˢ   : Summed

kept : Summed → Range
kept zeroˢ               = just (0 , 0)
kept (sucˢ a)            = shift (kept a)
kept (choiceˢ _ p _ q _) = either p q
kept failˢ               = nothing

-- The branches are arguments, so that each is summed once.
branches : ID → Summed → Summed → Summed
branches i l r = choiceˢ i (kept l) l (kept r) r

summed : Natᴸ → Summed
summed zeroᴸ           = zeroˢ
summed (sucᴸ a)        = sucˢ (summed a)
summed (choiceᴺ i l r) = branches i (summed l) (summed r)
summed failᴺ           = failˢ

private
  two : {A B C : Set} (f : A → B → C) {a a′ : A} {b b′ : B} → a ≡ a′ → b ≡ b′ → f a b ≡ f a′ b′
  two f refl refl = refl

  ≤-trans : (a b c : Nat) → a ≤ b → b ≤ c → a ≤ c
  ≤-trans zero    b       c       p q = tt
  ≤-trans (suc a) (suc b) (suc c) p q = ≤-trans a b c p q

kept-right : (a : Natᴸ) → kept (summed a) ≡ range a
kept-right zeroᴸ           = refl
kept-right (sucᴸ a)        = cong shift (kept-right a)
kept-right (choiceᴺ i l r) = two either (kept-right l) (kept-right r)
kept-right failᴺ           = refl

------------------------------------------------------------------------
-- What a kept range is good for after a decision. Whoever has decided `i` and gets the
-- value `v` finds it in the range that is kept for this branch.

branch-of : Bool → Summed → Range
branch-of _     zeroˢ               = nothing
branch-of _     (sucˢ _)            = nothing
branch-of false (choiceˢ _ p _ _ _) = p
branch-of true  (choiceˢ _ _ _ q _) = q
branch-of _     failˢ               = nothing

after-decision : (e : Assignment) (i : ID) (l r : Natᴸ) (v : Nat) → Worth e (choiceᴺ i l r) v → Within (branch-of (e i) (summed (choiceᴺ i l r))) v
after-decision e i l r v w = by (e i) w
  where
  by : (b : Bool) → WorthC b e l r v → Within (branch-of b (summed (choiceᴺ i l r))) v
  by false w = subst (λ p → Within p v) (sym (kept-right l)) (in-range e l v w)
  by true  w = subst (λ p → Within p v) (sym (kept-right r)) (in-range e r v w)

-- The range of the whole number stays good too, under every later decision.
still-good : (e : Assignment) (a : Natᴸ) (v : Nat) → Worth e a v → Within (kept (summed a)) v
still-good e a v w = subst (λ p → Within p v) (sym (kept-right a)) (in-range e a v w)

------------------------------------------------------------------------
-- The bits. `d` successors have been read. `misses lo hi` says that no value from `lo` to
-- `hi` passes.

module _ (ok : Nat → Bool) (misses : Nat → Nat → Bool) where

  outside : Nat → Range → Bool
  outside d nothing          = true
  outside d (just (lo , hi)) = misses (d + lo) (d + hi)

  bits-at : Nat → Summed → Bits
  unless  : Bool → Nat → Summed → Bits
  bits-at d zeroˢ               = when-true (ok d)
  bits-at d (sucˢ a)            = bits-at (suc d) a
  bits-at d (choiceˢ i p l q r) = turn i (unless (outside d p) d l) (unless (outside d q) d r)
  bits-at d failˢ               = nothing
  unless true  d a = nothing
  unless false d a = bits-at d a

  bits-of : Summed → Bits
  bits-of a = unless (outside 0 (kept a)) 0 a

  module _ (sound : (lo hi v : Nat) → misses lo hi ≡ true → lo ≤ v → v ≤ hi → ok v ≡ false) where

    private
      +-suc : (a b : Nat) → a + suc b ≡ suc (a + b)
      +-suc zero    b = refl
      +-suc (suc a) b = cong suc (+-suc a b)

      +-zero : (a : Nat) → a + 0 ≡ a
      +-zero zero    = refl
      +-zero (suc a) = cong suc (+-zero a)

      above : (d : Nat) {a b : Nat} → a ≤ b → (d + a) ≤ (d + b)
      above zero    p = p
      above (suc d) p = above d p

      -- `needed` looks at the values of its test and nothing else.
      alike : (f g : Nat → Bool) (a : Natᴸ) → ((v : Nat) → f v ≡ g v) → needed f a ≡ needed g a
      alike f g zeroᴸ           h = cong when-true (h 0)
      alike f g (sucᴸ a)        h = alike (λ v → f (suc v)) (λ v → g (suc v)) a (λ v → h (suc v))
      alike f g (choiceᴺ i l r) h = two (turn i) (alike f g l h) (alike f g r h)
      alike f g failᴺ           h = refl

      -- Without a value that passes, there is no way.
      hopeless : (f : Nat → Bool) (a : Natᴸ) → ((v : Nat) → Within (range a) v → f v ≡ false) → needed f a ≡ nothing
      hopeless f zeroᴸ    h = cong when-true (h 0 (tt , tt))
      hopeless f (sucᴸ a) h = hopeless (λ v → f (suc v)) a (λ v w → h (suc v) (shifted (range a) v w))
        where
        shifted : (p : Range) (v : Nat) → Within p v → Within (shift p) (suc v)
        shifted (just _) v w = w
      hopeless f (choiceᴺ i l r) h = two (turn i)
        (hopeless f l λ v w → h v (either-left  (range l) (range r) v w))
        (hopeless f r λ v w → h v (either-right (range l) (range r) v w))
        where
        least-l : (a c : Nat) → lesser a c ≤ a
        least-l zero    c       = tt
        least-l (suc a) zero    = tt
        least-l (suc a) (suc c) = least-l a c
        least-r : (a c : Nat) → lesser a c ≤ c
        least-r zero    c       = tt
        least-r (suc a) zero    = tt
        least-r (suc a) (suc c) = least-r a c
        most-l : (b d : Nat) → b ≤ greater b d
        most-l zero    d       = tt
        most-l (suc b) zero    = ≤-refl b
        most-l (suc b) (suc d) = most-l b d
        most-r : (b d : Nat) → d ≤ greater b d
        most-r zero    d       = ≤-refl d
        most-r (suc b) zero    = tt
        most-r (suc b) (suc d) = most-r b d
        either-left : (p q : Range) (v : Nat) → Within p v → Within (either p q) v
        either-left (just _)       nothing        v w       = w
        either-left (just (a , b)) (just (c , d)) v (x , y) = ≤-trans (lesser a c) a v (least-l a c) x , ≤-trans v b (greater b d) y (most-l b d)
        either-right : (p q : Range) (v : Nat) → Within q v → Within (either p q) v
        either-right nothing        q              v w       = w
        either-right (just (a , b)) (just (c , d)) v (x , y) = ≤-trans (lesser a c) c v (least-r a c) x , ≤-trans v d (greater b d) y (most-r b d)
      hopeless f failᴺ h = refl

      outside-right : (d : Nat) (p : Range) → outside d p ≡ true → (v : Nat) → Within p v → ok (d + v) ≡ false
      outside-right d nothing          e v ()
      outside-right d (just (lo , hi)) e v (x , y) = sound (d + lo) (d + hi) (d + v) e (above d x) (above d y)

      at-right     : (d : Nat) (a : Natᴸ) → bits-at d (summed a) ≡ needed (λ v → ok (d + v)) a
      unless-right : (b : Bool) (d : Nat) (a : Natᴸ) → (b ≡ true → (v : Nat) → Within (kept (summed a)) v → ok (d + v) ≡ false)
                   → unless b d (summed a) ≡ needed (λ v → ok (d + v)) a
      at-right d zeroᴸ           = cong (λ n → when-true (ok n)) (sym (+-zero d))
      at-right d (sucᴸ a)        = trans (at-right (suc d) a) (alike _ _ a λ v → cong ok (sym (+-suc d v)))
      at-right d (choiceᴺ i l r) = two (turn i) (unless-right _ d l (outside-right d (kept (summed l)))) (unless-right _ d r (outside-right d (kept (summed r))))
      at-right d failᴺ           = refl
      unless-right true  d a h = sym (hopeless _ a λ v w → h refl v (subst (λ p → Within p v) (sym (kept-right a)) w))
      unless-right false d a h = at-right d a

    bits-right : (a : Natᴸ) → bits-of (summed a) ≡ needed ok a
    bits-right a = unless-right _ 0 a (outside-right 0 (kept (summed a)))

------------------------------------------------------------------------
-- The test of CA18B: `v` times `c` and something in the range `p` can be `r`.

fits-misses : Range → Nat → Nat → Nat → Nat → Bool
fits-misses nothing        c r lo hi = true
fits-misses (just (a , b)) c r lo hi = (r <ᵇ (a + times c lo)) || ((b + times c hi) <ᵇ r)

private
  too-large : (r n : Nat) → (r <ᵇ n) ≡ true → suc r ≤ n
  too-large zero    (suc n) e = tt
  too-large (suc r) (suc n) e = too-large r n e

  not-most : (m r : Nat) → suc r ≤ m → at-most m r ≡ false
  not-most (suc m) zero    p = refl
  not-most (suc m) (suc r) p = not-most m r p

  plus : (a : Nat) {b c : Nat} → b ≤ c → (a + b) ≤ (a + c)
  plus zero    p = p
  plus (suc a) p = plus a p

  more-left : (a b c : Nat) → a ≤ b → (a + c) ≤ (b + c)
  more-left zero    zero    c p = ≤-refl c
  more-left zero    (suc b) c p = ≤-suc c (b + c) (more-left zero b c tt)
  more-left (suc a) (suc b) c p = more-left a b c p

  times-more : (c : Nat) {v w : Nat} → v ≤ w → times c v ≤ times c w
  times-more zero    p = tt
  times-more (suc c) {v} {w} p = ≤-trans (v + times c v) (v + times c w) (w + times c w) (plus v (times-more c p)) (more-left v w (times c w) p)

  or : (a b : Bool) → (a || b) ≡ true → (a ≡ true) ⊎ (b ≡ true)
  or true  b e = inl refl
  or false b e = inr e

  and-false : (a b : Bool) → (a ≡ false) ⊎ (b ≡ false) → (a && b) ≡ false
  and-false true  b (inr e) = e
  and-false false b _       = refl

fits-misses-right : (p : Range) (c r lo hi v : Nat) → fits-misses p c r lo hi ≡ true → lo ≤ v → v ≤ hi → fits p c r v ≡ false
fits-misses-right nothing        c r lo hi v e x y = refl
fits-misses-right (just (a , b)) c r lo hi v e x y = and-false _ _ (by (or _ _ e))
  where
  by : ((r <ᵇ (a + times c lo)) ≡ true) ⊎ (((b + times c hi) <ᵇ r) ≡ true) → (at-most (a + times c v) r ≡ false) ⊎ (at-most r (b + times c v) ≡ false)
  by (inl e) = inl (not-most (a + times c v) r (≤-trans (suc r) (a + times c lo) (a + times c v) (too-large r (a + times c lo) e) (plus a (times-more c x))))
  by (inr e) = inr (not-most r (b + times c v) (≤-trans (suc (b + times c v)) (suc (b + times c hi)) r (plus b (times-more c y)) (too-large (b + times c hi) r e)))
