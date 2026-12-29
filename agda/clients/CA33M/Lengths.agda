{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA33M, numbers only: the lengths of the pages.
--
--   `shape`        lengths D L is one page of 1 to L, and then full ones, D in all;
--   `fewest`       no pages of at most L that come to D are fewer;
--   `least-is`     what the last page needs, as a sum;
--   `most-covers`  `most` transitions need no more than the budget has.
module CA33M.Lengths where

open import Kics.Base
open import Kics.Bag using (sym; trans; cong; subst)
open import Kics.Runtime using (_≤_; ≤-refl; ≤-suc)
open import Agda.Builtin.Nat using (_-_; _<_; _*_)
open import CA11F.Machine using (length)
open import CA19J.Runs using (≤-trans; ≤-both; +-zero; +-suc)
open import CA21D.Checking using (smaller)
open import CA29K.Room using (larger)
open import CA32M.Moving using (Budget; budget)
open import CA33M.Planning

is-below : (a b : Nat) → (a < b) ≡ true → suc a ≤ b
is-below zero    (suc b) e = tt
is-below (suc a) (suc b) e = is-below a b e

isn't-below : (a b : Nat) → (a < b) ≡ false → b ≤ a
isn't-below a       zero    e = tt
isn't-below (suc a) (suc b) e = isn't-below a b e

assoc : (a b c : Nat) → (a + b) + c ≡ a + (b + c)
assoc zero    b c = refl
assoc (suc a) b c = cong suc (assoc a b c)

comm : (a b : Nat) → a + b ≡ b + a
comm zero    b = sym (+-zero b)
comm (suc a) b = trans (cong suc (comm a b)) (sym (+-suc b a))

on-left : (d : Nat) {a b : Nat} → a ≤ b → d + a ≤ d + b
on-left d {a} {b} p = ≤-both d d a b (≤-refl d) p

on-right : (d : Nat) {a b : Nat} → a ≤ b → a + d ≤ b + d
on-right d {a} {b} p = ≤-both a b d d p (≤-refl d)

off-left : (d : Nat) {a b : Nat} → d + a ≤ d + b → a ≤ b
off-left zero    p = p
off-left (suc d) p = off-left d p

up-to : (a n : Nat) → a ≤ a + n
up-to a n = subst (_≤ a + n) (+-zero a) (on-left a {0} {n} tt)

up-from : (n a : Nat) → a ≤ n + a
up-from n a = subst (a ≤_) (comm a n) (up-to a n)

-- a - b is the least number that comes to a with b.
minus-covers : (a b : Nat) → a ≤ (a - b) + b
minus-covers a       zero    = up-to a 0
minus-covers zero    (suc b) = tt
minus-covers (suc a) (suc b) = subst (suc a ≤_) (sym (+-suc (a - b) b)) (minus-covers a b)

minus-least : (a b c : Nat) → a ≤ c + b → a - b ≤ c
minus-least a       zero    c p = subst (a ≤_) (+-zero c) p
minus-least zero    (suc b) c p = tt
minus-least (suc a) (suc b) c p = minus-least a b c (subst (suc a ≤_) (+-suc c b) p)

minus-is : (a b : Nat) → b ≤ a → (a - b) + b ≡ a
minus-is a       zero    p = +-zero a
minus-is (suc a) (suc b) p = trans (+-suc (a - b) b) (cong suc (minus-is a b p))

larger-is : (a b : Nat) → (a ≤ larger a b) × (b ≤ larger a b)
larger-is a b with a < b in e
... | true  = ≤-trans a (suc a) b (≤-suc a a (≤-refl a)) (is-below a b e) , ≤-refl b
... | false = ≤-refl a , isn't-below a b e

larger-least : (a b c : Nat) → a ≤ c → b ≤ c → larger a b ≤ c
larger-least a b c p q with a < b
... | true  = q
... | false = p

smaller-of : (a b : Nat) → (smaller a b ≤ a) × (smaller a b ≤ b)
smaller-of a b with a < b in e
... | true  = ≤-refl a , ≤-trans a (suc a) b (≤-suc a a (≤-refl a)) (is-below a b e)
... | false = isn't-below a b e , ≤-refl b

smaller-most : (a b c : Nat) → c ≤ a → c ≤ b → c ≤ smaller a b
smaller-most a b c p q with a < b
... | true  = p
... | false = q

------------------------------------------------------------------------
-- The shape

full-pages : (k L : Nat) → List Nat
full-pages zero    L = []
full-pages (suc k) L = L ∷ full-pages k L

record Shape (D L : Nat) (ns : List Nat) : Set where
  constructor shape-of
  field
    first others : Nat
    is      : ns ≡ first ∷ full-pages others L
    sum     : first + others * L ≡ D
    some    : 1 ≤ first
    no-more : first ≤ L

private
  one-further : (k L : Nat) (ns : List Nat) → full-pages k L ++ (L ∷ ns) ≡ L ∷ (full-pages k L ++ ns)
  one-further zero    L ns = refl
  one-further (suc k) L ns = cong (L ∷_) (one-further k L ns)

  to-the-end : (ns : List Nat) → ns ++ [] ≡ ns
  to-the-end []       = refl
  to-the-end (n ∷ ns) = cong (n ∷_) (to-the-end ns)

  record Filled (D L : Nat) (acc ns : List Nat) : Set where
    constructor filled
    field
      first others : Nat
      is      : ns ≡ first ∷ (full-pages others L ++ acc)
      sum     : first + others * L ≡ D
      some    : 1 ≤ first
      no-more : first ≤ L

  filling : (f D l : Nat) (acc : List Nat) → 1 ≤ D → D ≤ f → Filled D (suc l) acc (fill f D (suc l) acc)
  filling zero    (suc D) l acc s ()
  filling (suc f) D       l acc s p with suc l < D in e
  ... | false = filled D 0 refl (+-zero D) s (isn't-below (suc l) D e)
  ... | true  = one-more (filling f (D - suc l) l (suc l ∷ acc) more-left (minus-least D (suc l) f (≤-trans D (suc f) (f + suc l) p (subst (suc f ≤_) (sym (+-suc f l)) (up-to f l)))))
    where
    L≤D : suc l ≤ D
    L≤D = ≤-trans (suc l) (suc (suc l)) D (≤-suc l l (≤-refl l)) (is-below (suc l) D e)
    more-left : 1 ≤ D - suc l
    more-left = off-left (suc l) (subst₂ (cong suc (sym (trans (+-suc l 0) (cong suc (+-zero l))))) (trans (sym (minus-is D (suc l) L≤D)) (comm (D - suc l) (suc l))) (is-below (suc l) D e))
      where
      subst₂ : {a a′ b b′ : Nat} → a ≡ a′ → b ≡ b′ → a ≤ b → a′ ≤ b′
      subst₂ refl refl p = p
    one-more : {ns : List Nat} → Filled (D - suc l) (suc l) (suc l ∷ acc) ns → Filled D (suc l) acc ns
    one-more (filled r k i s₁ q u) = filled r (suc k) (trans i (cong (r ∷_) (one-further k (suc l) acc)))
      (trans (cong (r +_) (comm (suc l) (k * suc l))) (trans (sym (assoc r (k * suc l) (suc l))) (trans (cong (_+ suc l) s₁) (minus-is D (suc l) L≤D)))) q u

shape : (D L : Nat) → 1 ≤ D → 1 ≤ L → Shape D L (lengths D L)
shape (suc D) (suc l) p q = by (filling (suc D) (suc D) l [] tt (≤-refl D))
  where
  by : Filled (suc D) (suc l) [] (lengths (suc D) (suc l)) → Shape (suc D) (suc l) (lengths (suc D) (suc l))
  by (filled r k i s a u) = shape-of r k (trans i (cong (r ∷_) (to-the-end (full-pages k (suc l))))) s a u

------------------------------------------------------------------------
-- As few as there can be

how-many : (k L : Nat) → length (full-pages k L) ≡ k
how-many zero    L = refl
how-many (suc k) L = cong suc (how-many k L)

private
  times-cancels : (k m L : Nat) → 1 ≤ L → suc (k * L) ≤ m * L → suc k ≤ m
  times-cancels k       zero    L q ()
  times-cancels zero    (suc m) L q p = tt
  times-cancels (suc k) (suc m) L q p = times-cancels k m L q (off-left L (subst (_≤ L + m * L) (sym (+-suc L (k * L))) p))

fewest : (D L m : Nat) → 1 ≤ L → D ≤ m * L → length (lengths D L) ≤ m
fewest zero    L m q p = tt
fewest D@(suc _) L m q p = by (shape D L tt q)
  where
  by : Shape D L (lengths D L) → length (lengths D L) ≤ m
  by (shape-of r k i s a _) = subst (λ ns → length ns ≤ m) (sym i) (subst (λ n → suc n ≤ m) (sym (how-many k L))
    (times-cancels k m L q (≤-trans (suc (k * L)) (r + k * L) (m * L) (on-right (k * L) {1} {r} a) (subst (_≤ m * L) (sym s) p))))

------------------------------------------------------------------------
-- What `most` needs

-- If any page can be asked for, there is a command for the text and one for the replay.
and-two : (L m : Nat) → 1 ≤ (m - 2) * L → (n : Nat) → n ≤ m - 2 → suc (suc n) ≤ m
and-two L (suc (suc m)) p n l = l

record Covers-all (n : Needs) (b : Budget) : Set where
  constructor covers
  field
    credit    : Needs.credit n ≤ Budget.credit b
    commands  : Needs.commands n ≤ Budget.commands b
    allowance : Needs.allowance n ≤ Budget.allowance b

most-covers : (T L : Nat) (b : Budget) → 1 ≤ L → 1 ≤ most T L b → Covers-all (least T (most T L b) L) b
most-covers T L (budget C P R I S m) q some with C < T + T in e
most-covers T L (budget C P R I S m) q ()   | true
... | false = covers credit commands (≤-trans M others P within-others (snd (smaller-of ((m - 2) * L) P)))
  where
  far = ((C - T) + L) - T
  others = smaller ((m - 2) * L) P
  M   = smaller far others
  within-others : M ≤ others
  within-others = snd (smaller-of far others)
  within-pages : M ≤ (m - 2) * L
  within-pages = ≤-trans M others ((m - 2) * L) within-others (fst (smaller-of ((m - 2) * L) P))
  2T≤C : T + T ≤ C
  2T≤C = isn't-below C (T + T) e
  T≤C : T ≤ C
  T≤C = ≤-trans T (T + T) C (up-to T T) 2T≤C
  C-is : T + (C - T) ≡ C
  C-is = trans (comm T (C - T)) (minus-is C T T≤C)
  T≤F : T ≤ C - T
  T≤F = off-left T (subst (T + T ≤_) (sym C-is) 2T≤C)
  far-is : T + far ≡ (C - T) + L
  far-is = trans (comm T far) (minus-is ((C - T) + L) T (≤-trans T (C - T) ((C - T) + L) T≤F (up-to (C - T) L)))
  credit : T + larger T ((T + M) - L) ≤ C
  credit = subst (T + larger T ((T + M) - L) ≤_) C-is (on-left T (larger-least T ((T + M) - L) (C - T) T≤F
    (minus-least (T + M) L (C - T) (subst (T + M ≤_) far-is (on-left T (fst (smaller-of far others)))))))
  few : length (lengths M L) ≤ m - 2
  few = fewest M L (m - 2) q within-pages
  commands : suc (suc (length (lengths M L))) ≤ m
  commands = and-two L m (≤-trans 1 M ((m - 2) * L) some within-pages) _ few
