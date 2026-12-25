{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA18B, generated numbers. A lifted number holds choices with their keys. Here its
-- value under a total assignment of bits, its least and greatest value, and the bits that
-- a test of the value forces. Nothing depends on the program that made the number.
module CA18B.Numbers where

open import Kics.Base
open import Kics.Bag using (sym; trans; cong; subst)
open import Kics.Runtime using (ID; _≤_; ≤-refl; ≤-suc)
open import Kics.Types using (Natᴸ; zeroᴸ; sucᴸ; choiceᴺ; failᴺ)
open import CA15E.Assignments using (Assignment)
open import CA15E.Prune using (at-most)
open import CA15E.Sound using (Each)

------------------------------------------------------------------------
-- What runs

-- The least and the greatest value, or nothing if every way fails
Range : Set
Range = Maybe (Nat × Nat)

lesser greater : Nat → Nat → Nat
lesser zero    n       = zero
lesser (suc m) zero    = zero
lesser (suc m) (suc n) = suc (lesser m n)
greater zero    n       = n
greater (suc m) zero    = suc m
greater (suc m) (suc n) = suc (greater m n)

either : Range → Range → Range
either nothing        q              = q
either (just p)       nothing        = just p
either (just (a , b)) (just (c , d)) = just (lesser a c , greater b d)

shift : Range → Range
shift nothing        = nothing
shift (just (a , b)) = just (suc a , suc b)

range : Natᴸ → Range
range zeroᴸ           = just (0 , 0)
range (sucᴸ a)        = shift (range a)
range (choiceᴺ _ l r) = either (range l) (range r)
range failᴺ           = nothing

-- Bits that keys must have, or nothing if no way is left
Bits : Set
Bits = Maybe (List (ID × Bool))

with-bit : ID → Bool → List (ID × Bool) → List (ID × Bool)
with-bit i b bs = (i , b) ∷ bs

-- If one branch is out, the choice goes to the other. If both are possible, nothing is
-- said, not even what the two have in common.
turn : ID → Bits → Bits → Bits
turn i nothing   nothing   = nothing
turn i nothing   (just bs) = just (with-bit i true bs)
turn i (just bs) nothing   = just (with-bit i false bs)
turn i (just _)  (just _)  = just []

when-true : Bool → Bits
when-true true  = just []
when-true false = nothing

-- The bits that every way to a value with `ok` has
needed : (Nat → Bool) → Natᴸ → Bits
needed ok zeroᴸ           = when-true (ok 0)
needed ok (sucᴸ a)        = needed (λ v → ok (suc v)) a
needed ok (choiceᴺ i l r) = turn i (needed ok l) (needed ok r)
needed ok failᴺ           = nothing

------------------------------------------------------------------------
-- The value under an assignment

Worth  : Assignment → Natᴸ → Nat → Set
WorthC : Bool → Assignment → Natᴸ → Natᴸ → Nat → Set
Worth e zeroᴸ           v       = zero ≡ v
Worth e (sucᴸ a)        zero    = ⊥
Worth e (sucᴸ a)        (suc v) = Worth e a v
Worth e (choiceᴺ i l r) v       = WorthC (e i) e l r v
Worth e failᴺ           v       = ⊥
WorthC false e l r v = Worth e l v
WorthC true  e l r v = Worth e r v

worth-once : (e : Assignment) (a : Natᴸ) (v w : Nat) → Worth e a v → Worth e a w → v ≡ w
worth-once e zeroᴸ    v       w       p q = trans (sym p) q
worth-once e (sucᴸ a) (suc v) (suc w) p q = cong suc (worth-once e a v w p q)
worth-once e (choiceᴺ i l r) v w p q = by (e i) p q
  where
  by : (b : Bool) → WorthC b e l r v → WorthC b e l r w → v ≡ w
  by false = worth-once e l v w
  by true  = worth-once e r v w

------------------------------------------------------------------------
-- The range holds every value

Within : Range → Nat → Set
Within nothing        v = ⊥
Within (just (a , b)) v = (a ≤ v) × (v ≤ b)

private
  lesser-left : (a c v : Nat) → a ≤ v → lesser a c ≤ v
  lesser-left zero    c       v       p = tt
  lesser-left (suc a) zero    v       p = tt
  lesser-left (suc a) (suc c) (suc v) p = lesser-left a c v p
  lesser-right : (a c v : Nat) → c ≤ v → lesser a c ≤ v
  lesser-right zero    c       v       p = tt
  lesser-right (suc a) zero    v       p = tt
  lesser-right (suc a) (suc c) (suc v) p = lesser-right a c v p
  greater-left : (v b d : Nat) → v ≤ b → v ≤ greater b d
  greater-left zero    b       d       p = tt
  greater-left (suc v) (suc b) zero    p = p
  greater-left (suc v) (suc b) (suc d) p = greater-left v b d p
  greater-right : (v b d : Nat) → v ≤ d → v ≤ greater b d
  greater-right zero    b       d       p = tt
  greater-right (suc v) zero    (suc d) p = p
  greater-right (suc v) (suc b) (suc d) p = greater-right v b d p

  either-left : (p q : Range) (v : Nat) → Within p v → Within (either p q) v
  either-left (just _)       nothing        v w       = w
  either-left (just (a , b)) (just (c , d)) v (x , y) = lesser-left a c v x , greater-left v b d y
  either-right : (p q : Range) (v : Nat) → Within q v → Within (either p q) v
  either-right nothing        q              v w       = w
  either-right (just (a , b)) (just (c , d)) v (x , y) = lesser-right a c v x , greater-right v b d y

  shift-within : (p : Range) (v : Nat) → Within p v → Within (shift p) (suc v)
  shift-within (just _) v w = w

in-range : (e : Assignment) (a : Natᴸ) (v : Nat) → Worth e a v → Within (range a) v
in-range e zeroᴸ    zero    p = tt , tt
in-range e (sucᴸ a) (suc v) p = shift-within (range a) v (in-range e a v p)
in-range e (choiceᴺ i l r) v p = by (e i) p
  where
  by : (b : Bool) → WorthC b e l r v → Within (either (range l) (range r)) v
  by false w = either-left (range l) (range r) v (in-range e l v w)
  by true  w = either-right (range l) (range r) v (in-range e r v w)

------------------------------------------------------------------------
-- The bits are needed

Has : Assignment → ID × Bool → Set
Has e (i , b) = e i ≡ b

Agree : Assignment → Bits → Set
Agree e nothing   = ⊥
Agree e (just bs) = Each (Has e) bs

-- Whoever reaches a value that passes has the bits. So with no bits left, nobody does.
needed-right : (e : Assignment) (ok : Nat → Bool) (a : Natᴸ) (v : Nat) → Worth e a v → ok v ≡ true → Agree e (needed ok a)
needed-right e ok zeroᴸ v p t = passed (ok 0) (trans (cong ok p) t)
  where
  passed : (b : Bool) → b ≡ true → Agree e (when-true b)
  passed true  _ = tt
  passed false ()
needed-right e ok (sucᴸ a) (suc v) p t = needed-right e (λ w → ok (suc w)) a v p t
needed-right e ok (choiceᴺ i l r) v p t = by (e i) refl p
  where
  to-left : (b c : Bits) → e i ≡ false → Agree e b → Agree e (turn i b c)
  to-left (just _) nothing  x h = x , h
  to-left (just _) (just _) x h = tt
  to-right : (b c : Bits) → e i ≡ true → Agree e c → Agree e (turn i b c)
  to-right nothing  (just _) x h = x , h
  to-right (just _) (just _) x h = tt
  by : (b : Bool) → e i ≡ b → WorthC b e l r v → Agree e (turn i (needed ok l) (needed ok r))
  by false x w = to-left (needed ok l) (needed ok r) x (needed-right e ok l v w t)
  by true  x w = to-right (needed ok l) (needed ok r) x (needed-right e ok r v w t)

------------------------------------------------------------------------
-- The Boolean comparison

at-most-true : (a b : Nat) → a ≤ b → at-most a b ≡ true
at-most-true zero    b       p = refl
at-most-true (suc a) (suc b) p = at-most-true a b p
