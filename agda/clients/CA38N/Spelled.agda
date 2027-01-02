{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA38N, one pass over a text that says if it is spelled as CA22B's `write` spells: each number has an end, and no needless 0 in front. CA22B writes all
-- numbers again and compares. Here nothing is written. Then the proof that both say the same (`spelled-right`, `only-spelling`).
module CA38N.Spelled where

open import Kics.Base
open import Kics.Bag using (sym ; trans ; cong ; subst)
open import Kics.Runtime using (_≤_ ; ≤-refl)
open import CA10E.Budgets using (≤-trans)
open import CA13D.Arithmetic using (_-_ ; _*_ ; quotient ; quotient-fits ; quotient-greatest ; never ; splits ; +-comm ; +-mono ; more)
open import CA22B.Text

------------------------------------------------------------------------
-- 1. What computes. A number begins, or it was a 0, or it has begun with another digit.

well-spelled after-zero inside : List Symbol → Bool

well-spelled []         = true
well-spelled (end ∷ _)  = false
well-spelled (d0 ∷ cs)  = after-zero cs
well-spelled (_ ∷ cs)   = inside cs

after-zero (end ∷ cs) = well-spelled cs
after-zero _          = false

inside []         = false
inside (end ∷ cs) = well-spelled cs
inside (_ ∷ cs)   = inside cs

------------------------------------------------------------------------
-- 2. One digit more

private
  -- In a group of ten there is one quotient.
  quotient-is : (q d : Nat) → d ≤ 9 → quotient (q * 10 + d) 9 ≡ q
  quotient-is q d s = equal _ _ not-more (quotient-greatest (q * 10 + d) 9 q (more′ (q * 10) d))
    where
    p = quotient (q * 10 + d) 9
    more′ : (a b : Nat) → a ≤ a + b
    more′ a b = subst (a ≤_) (+-comm b a) (more b a)
    equal : (a b : Nat) → a ≤ b → b ≤ a → a ≡ b
    equal zero    zero    _ _ = refl
    equal zero    (suc b) _ ()
    equal (suc a) zero    () _
    equal (suc a) (suc b) h k = cong suc (equal a b h k)
    total : (a b : Nat) → (a ≤ b) ⊎ (suc b ≤ a)
    total zero    b       = inl tt
    total (suc a) zero    = inr tt
    total (suc a) (suc b) = total a b
    tenfold : (a b : Nat) → a ≤ b → a * 10 ≤ b * 10
    tenfold zero    b       _ = tt
    tenfold (suc a) zero    ()
    tenfold (suc a) (suc b) h = tenfold a b h
    not-more : p ≤ q
    not-more = by (total p q)
      where
      by : (p ≤ q) ⊎ (suc q ≤ p) → p ≤ q
      by (inl h) = h
      by (inr h) = ⊥-elim (never (9 + q * 10) (≤-trans (suc q * 10) (q * 10 + d) (9 + q * 10)
        (≤-trans (suc q * 10) (p * 10) (q * 10 + d) (tenfold (suc q) p h) (quotient-fits (q * 10 + d) 9 p (≤-refl p)))
        (subst (q * 10 + d ≤_) (+-comm (q * 10) 9) (+-mono (q * 10) (q * 10) d 9 (≤-refl (q * 10)) s))))

  below-tenfold : (q : Nat) → suc (suc q) ≤ suc q * 10
  below-tenfold q = +-mono 2 10 q (q * 10) tt (tenfold q)
    where
    tenfold : (q : Nat) → q ≤ q * 10
    tenfold zero    = tt
    tenfold (suc q) = ≤-trans q (q * 10) (9 + q * 10) (tenfold q) (more 9 (q * 10))

  -- The number before the last digit is smaller, so it needs less fuel.
  one-less : (n q : Nat) → quotient n 9 ≡ suc q → suc (suc q) ≤ n
  one-less n q e = ≤-trans (suc (suc q)) (suc q * 10) n (below-tenfold q) (quotient-fits n 9 (suc q) (subst (suc q ≤_) (sym e) (≤-refl (suc q))))

  any-fuel : (f g n : Nat) (ds : List Symbol) → suc n ≤ f → suc n ≤ g → digits f n ds ≡ digits g n ds
  any-fuel (suc f) (suc g) n ds h k = by (quotient n 9) refl
    where
    by : (q : Nat) → quotient n 9 ≡ q → digits-by f n q ds ≡ digits-by g n q ds
    by zero    _ = refl
    by (suc q) e = any-fuel f g (suc q) (symbol (n - suc q * 10) ∷ ds) (≤-trans (suc (suc q)) n f (one-less n q e) h) (≤-trans (suc (suc q)) n g (one-less n q e) k)

  minus-is : (a b : Nat) → (a + b) - a ≡ b
  minus-is zero    b = refl
  minus-is (suc a) b = minus-is a b

  spell : Nat → List Symbol → List Symbol
  spell n = digits (suc n) n

  one-more : (n d : Nat) (cs : List Symbol) → d ≤ 9 → spell (suc n * 10 + d) cs ≡ spell (suc n) (symbol d ∷ cs)
  one-more n d cs s = trans (cong (λ q → digits-by m m q cs) (quotient-is (suc n) d s)) (trans (cong (λ r → digits m (suc n) (symbol r ∷ cs)) (minus-is (suc n * 10) d))
      (any-fuel m (suc (suc n)) (suc n) (symbol d ∷ cs) enough (≤-refl (suc (suc n)))))
    where
    m = suc n * 10 + d
    enough : suc (suc n) ≤ m
    enough = ≤-trans (suc (suc n)) (suc n * 10) m (below-tenfold n) (subst (suc n * 10 ≤_) (+-comm d (suc n * 10)) (more d (suc n * 10)))

------------------------------------------------------------------------
-- 3. A text that passes is the one that `write` gives for its numbers.

only-spelling : (cs : List Symbol) → well-spelled cs ≡ true → write (read cs) ≡ cs
private
  from-inside : (n : Nat) (cs : List Symbol) → inside cs ≡ true → write (read-from (suc n) cs) ≡ spell (suc n) cs
  next-digit  : (n d : Nat) (cs : List Symbol) → d ≤ 9 → inside cs ≡ true → write (read-digit (suc n) d cs) ≡ spell (suc n) (symbol d ∷ cs)
  next-digit n d cs s h = trans (from-inside (9 + n * 10 + d) cs h) (one-more n d cs s)
  from-inside n []         ()
  from-inside n (end ∷ cs) h = cong (λ ds → spell (suc n) (end ∷ ds)) (only-spelling cs h)
  from-inside n (d0 ∷ cs)  h = next-digit n 0 cs tt h
  from-inside n (d1 ∷ cs)  h = next-digit n 1 cs tt h
  from-inside n (d2 ∷ cs)  h = next-digit n 2 cs tt h
  from-inside n (d3 ∷ cs)  h = next-digit n 3 cs tt h
  from-inside n (d4 ∷ cs)  h = next-digit n 4 cs tt h
  from-inside n (d5 ∷ cs)  h = next-digit n 5 cs tt h
  from-inside n (d6 ∷ cs)  h = next-digit n 6 cs tt h
  from-inside n (d7 ∷ cs)  h = next-digit n 7 cs tt h
  from-inside n (d8 ∷ cs)  h = next-digit n 8 cs tt h
  from-inside n (d9 ∷ cs)  h = next-digit n 9 cs tt h

only-spelling []              _ = refl
only-spelling (end ∷ cs)      ()
only-spelling (d0 ∷ end ∷ cs) h = cong (λ ds → d0 ∷ end ∷ ds) (only-spelling cs h)
only-spelling (d1 ∷ cs)       h = from-inside 0 cs h
only-spelling (d2 ∷ cs)       h = from-inside 1 cs h
only-spelling (d3 ∷ cs)       h = from-inside 2 cs h
only-spelling (d4 ∷ cs)       h = from-inside 3 cs h
only-spelling (d5 ∷ cs)       h = from-inside 4 cs h
only-spelling (d6 ∷ cs)       h = from-inside 5 cs h
only-spelling (d7 ∷ cs)       h = from-inside 6 cs h
only-spelling (d8 ∷ cs)       h = from-inside 7 cs h
only-spelling (d9 ∷ cs)       h = from-inside 8 cs h

------------------------------------------------------------------------
-- 4. What `write` gives passes.

private
  digit-inside : (r : Nat) (cs : List Symbol) → r ≤ 9 → inside (symbol r ∷ cs) ≡ inside cs
  digit-inside 0 cs _ = refl
  digit-inside 1 cs _ = refl
  digit-inside 2 cs _ = refl
  digit-inside 3 cs _ = refl
  digit-inside 4 cs _ = refl
  digit-inside 5 cs _ = refl
  digit-inside 6 cs _ = refl
  digit-inside 7 cs _ = refl
  digit-inside 8 cs _ = refl
  digit-inside 9 cs _ = refl
  digit-inside (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc _)))))))))) cs ()

  digit-first : (r : Nat) (cs : List Symbol) → suc r ≤ 9 → well-spelled (symbol (suc r) ∷ cs) ≡ inside cs
  digit-first 0 cs _ = refl
  digit-first 1 cs _ = refl
  digit-first 2 cs _ = refl
  digit-first 3 cs _ = refl
  digit-first 4 cs _ = refl
  digit-first 5 cs _ = refl
  digit-first 6 cs _ = refl
  digit-first 7 cs _ = refl
  digit-first 8 cs _ = refl
  digit-first (suc (suc (suc (suc (suc (suc (suc (suc (suc _))))))))) cs ()

  -- What is left after the quotient
  last-digit : (n q : Nat) → quotient n 9 ≡ q → n - q * 10 ≤ 9
  last-digit n q e = by (at-most (n - q * 10))
    where
    at-most : (r : Nat) → (r ≤ 9) ⊎ (10 ≤ r)
    at-most r = go r 9
      where
      go : (a b : Nat) → (a ≤ b) ⊎ (suc b ≤ a)
      go zero    b       = inl tt
      go (suc a) zero    = inr tt
      go (suc a) (suc b) = go a b
    back : (a b c : Nat) → suc c ≤ b - a → a + suc c ≤ b
    back zero    b       c h = h
    back (suc a) zero    c ()
    back (suc a) (suc b) c h = back a b c h
    by : (n - q * 10 ≤ 9) ⊎ (10 ≤ n - q * 10) → n - q * 10 ≤ 9
    by (inl h) = h
    by (inr h) = ⊥-elim (never q (subst (suc q ≤_) e (quotient-greatest n 9 (suc q) (subst (_≤ n) (+-comm (q * 10) 10) (back (q * 10) n 9 h)))))

  spelled-inside : (f n : Nat) (cs : List Symbol) → suc (suc n) ≤ f → well-spelled (digits f (suc n) cs) ≡ inside cs
  spelled-inside (suc f) n cs h = by (quotient (suc n) 9) refl
    where
    by : (q : Nat) → quotient (suc n) 9 ≡ q → well-spelled (digits-by f (suc n) q cs) ≡ inside cs
    by zero    e = digit-first n cs (last-digit (suc n) 0 e)
    by (suc q) e = trans (spelled-inside f q (symbol (suc n - suc q * 10) ∷ cs) (≤-trans (suc (suc q)) (suc n) f (one-less (suc n) q e) h))
      (digit-inside (suc n - suc q * 10) cs (last-digit (suc n) (suc q) e))

spelled-right : (ns : List Nat) → well-spelled (write ns) ≡ true
spelled-right []           = refl
spelled-right (zero ∷ ns)  = spelled-right ns
spelled-right (suc n ∷ ns) = trans (spelled-inside (suc (suc n)) n (end ∷ write ns) (≤-refl (suc (suc n)))) (spelled-right ns)
