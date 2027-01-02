{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA38O, what the check decides, said without it: by the length of the line, and by the value that CA21D's reader
-- gives each numeral. So zeros in front of a numeral never matter.
--
--   `is-plain`      the verdict is the one of `plainly`
module CA38O.Right where

open import Kics.Base
open import Kics.Bag using (sym ; trans ; cong ; subst)
open import Kics.Runtime using (_≤_)
open import Agda.Builtin.Nat using (_*_ ; _-_ ; _<_)
open import CA11F.Machine using (length)
open import CA19J.Runs using (≤-trans)
open import CA21D.Reading using (Read ; number ; too-long ; no-number ; digit ; digits ; read)
open import CA33M.Lengths using (is-below ; isn't-below ; assoc ; comm ; on-left ; on-right ; up-to ; up-from)
open import CA37O.Bounded using (after)
open import CA38O.Check

------------------------------------------------------------------------
-- The plain words

-- The word up to the next blank, and the words behind it
split : List Nat → List Nat × List (List Nat)
split []       = [] , []
split (c ∷ cs) = by (blank c) (split cs)
  module Split where
  by : Bool → List Nat × List (List Nat) → List Nat × List (List Nat)
  by true  (w , ws) = [] , (w ∷ ws)
  by false (w , ws) = (c ∷ w) , ws

numerals : List Nat → List (List Nat)
numerals cs = snd (split cs)

tens : Nat → Nat
tens zero    = 1
tens (suc k) = 10 * tens k

-- CA21D's reader, with a limit that is no limit
value : List Nat → Read
value w = read (length w) w

data Kind : Set where
  good large bad : Kind

worse : Kind → Kind → Kind
worse bad   _     = bad
worse large bad   = bad
worse large _     = large
worse good  k     = k

sized : Bool → Kind
sized true  = good
sized false = large

kind : (most : Nat) → Read → Kind
kind most (number n)  = sized (n < tens most)
kind most no-number   = bad
kind most too-long    = bad

worst : (most : Nat) → List (List Nat) → Kind
worst most []       = good
worst most (w ∷ ws) = worse (kind most (value w)) (worst most ws)

said : Kind → Verdict
said good  = fine
said large = too-many-digits
said bad   = malformed

plainly : (longest most : Nat) → List Nat → Verdict
plainly longest most cs = by (longest < length cs)
  module Plainly where
  by : Bool → Verdict
  by true  = too-long
  by false = said (worst most (numerals cs))

------------------------------------------------------------------------
-- Numbers

private
  times-more : (a b c : Nat) → a ≤ b → a * c ≤ b * c
  times-more zero    b       c p = tt
  times-more (suc a) (suc b) c p = on-left c (times-more a b c p)

  times-sum : (a b c : Nat) → (a + b) * c ≡ a * c + b * c
  times-sum zero    b c = refl
  times-sum (suc a) b c = trans (cong (c +_) (times-sum a b c)) (sym (assoc c (a * c) (b * c)))

  times-assoc : (a b c : Nat) → (a * b) * c ≡ a * (b * c)
  times-assoc zero    b c = refl
  times-assoc (suc a) b c = trans (times-sum b (a * b) c) (cong (b * c +_) (times-assoc a b c))

  times-one : (a : Nat) → a * 1 ≡ a
  times-one zero    = refl
  times-one (suc a) = cong suc (times-one a)

  next-below : (n d : Nat) → d ≤ 9 → suc (n * 10 + d) ≤ suc n * 10
  next-below n d p = subst (λ k → suc k ≤ suc n * 10) (comm d (n * 10)) (on-right (n * 10) {d} {9} p)

  below-58 : (c : Nat) → (c < 58) ≡ true → c - 48 ≤ 9
  below-58 c e = off 48 c (is-below c 58 e)
    where
    off : (k c : Nat) → suc c ≤ k + 10 → c - k ≤ 9
    off zero    c       p = p
    off (suc k) zero    p = tt
    off (suc k) (suc c) p = off k c p

  the : Nat → Maybe Nat → Nat
  the n (just d) = d
  the n nothing  = n

-- No digit is more than 9.
small : (c d : Nat) → digit c ≡ just d → d ≤ 9
small c d e with 47 < c | c < 58 | below-58 c
small c d e  | true  | true  | p = subst (_≤ 9) (cong (the 0) e) (p refl)
small c d () | true  | false | _
small c d () | false | _     | _

private
  n≤n10 : (n : Nat) → n ≤ n * 10
  n≤n10 zero    = tt
  n≤n10 (suc n) = ≤-trans n (n * 10) (9 + n * 10) (n≤n10 n) (up-from 9 (n * 10))

------------------------------------------------------------------------
-- The verdict, without the limit for the line

steps : (most : Nat) → State → List Nat → State
steps most s []       = s
steps most s (c ∷ cs) = steps most (step most s c) cs

module _ (most : Nat) where

  private
    after-is : {A : Set} (b : Bool) (a : A) → after b a ≡ a
    after-is true  a = refl
    after-is false a = refl

  run-short : (l : Nat) (s : State) (cs : List Nat) → length cs ≤ l → run most l s cs ≡ ending most (steps most s cs)
  run-short zero    s []       p = refl
  run-short (suc l) s []       p = refl
  run-short (suc l) s (c ∷ cs) p = trans (after-is (known most (step most s c)) _) (run-short l (step most s c) cs p)

  run-long : (l : Nat) (s : State) (cs : List Nat) → suc l ≤ length cs → run most l s cs ≡ too-long
  run-long zero    s (c ∷ cs) p = refl
  run-long (suc l) s (c ∷ cs) p = trans (after-is (known most (step most s c)) _) (run-long l (step most s c) cs p)

  ----------------------------------------------------------------------
  -- In a numeral whose digits so far come to n

  Right : Place → Nat → Set
  Right fresh    n = ⊥
  Right zeros    n = n ≡ 0
  Right (more k) n = (suc n * tens k ≤ tens most) × (tens most ≤ n * tens (suc k))
  Right full     n = tens most ≤ n

  private
    small-is : (n : Nat) → suc n ≤ tens most → (n < tens most) ≡ true
    small-is n p = by (n < tens most) refl
      where
      no : (n : Nat) → suc n ≤ n → ⊥
      no (suc n) p = no n p
      by : (b : Bool) → (n < tens most) ≡ b → (n < tens most) ≡ true
      by true  e = e
      by false e = ⊥-elim (no n (≤-trans (suc n) (tens most) n p (isn't-below n (tens most) e)))

    large-is : (n : Nat) → tens most ≤ n → (n < tens most) ≡ false
    large-is n p = by (n < tens most) refl
      where
      no : (n : Nat) → suc n ≤ n → ⊥
      no (suc n) p = no n p
      by : (b : Bool) → (n < tens most) ≡ b → (n < tens most) ≡ false
      by true  e = ⊥-elim (no n (≤-trans (suc n) (tens most) n (is-below n (tens most) e) p))
      by false e = e

  private
    times-tens : (n d : Nat) (t : Nat) → n * (10 * t) ≤ (n * 10 + d) * t
    times-tens n d t = subst (_≤ (n * 10 + d) * t) (times-assoc n 10 t) (times-more (n * 10) (n * 10 + d) t (up-to (n * 10) d))

  first-right : (k d : Nat) → k ≡ most → d ≤ 9 → 1 ≤ d → Right (first-digit most k) d
  first-right zero    d e q o = subst (λ m → tens m ≤ d) e o
  first-right (suc k) d e q o = subst (λ m → (suc d * tens k ≤ tens m) × (tens m ≤ d * tens (suc k))) e
    (times-more (suc d) 10 (tens k) q , subst (_≤ d * tens (suc k)) (trans (comm (tens (suc k)) 0) refl) (times-more 1 d (tens (suc k)) o))

  next-right : (p : Place) (n d : Nat) → d ≤ 9 → Right p n → Right (next-place most p d) (n * 10 + d)
  next-right zeros          n zero    q r = cong (λ n → n * 10 + 0) r
  next-right zeros          n (suc d) q r = subst (λ n → Right (first-digit most most) (n * 10 + suc d)) (sym r) (first-right most (suc d) refl q tt)
  next-right (more zero)    n d q (_ , r) = ≤-trans (tens most) (n * 10) (n * 10 + d) r (up-to (n * 10) d)
  next-right (more (suc k)) n d q (r , s)
    = ≤-trans (suc (n * 10 + d) * tens k) (suc n * tens (suc k)) (tens most) (subst (suc (n * 10 + d) * tens k ≤_) (times-assoc (suc n) 10 (tens k)) (times-more (suc (n * 10 + d)) (suc n * 10) (tens k) (next-below n d q))) r
    , ≤-trans (tens most) (n * tens (suc (suc k))) ((n * 10 + d) * tens (suc k)) s (times-tens n d (tens (suc k)))
  next-right full           n d q r = ≤-trans (tens most) n (n * 10 + d) r (≤-trans n (n * 10) (n * 10 + d) (n≤n10 n) (up-to (n * 10) d))

  ----------------------------------------------------------------------
  -- At the end of a line

  private
    large-if : Bool → Kind
    large-if true  = large
    large-if false = good

    one-at-least : (k : Nat) → 1 ≤ tens k
    one-at-least zero    = tt
    one-at-least (suc k) = ≤-trans 1 (tens k) (10 * tens k) (one-at-least k) (up-to (tens k) (9 * tens k))

    fewer : (k n : Nat) → suc n * tens k ≤ tens most → suc n ≤ tens most
    fewer k n p = ≤-trans (suc n) (suc n * tens k) (tens most) (subst (_≤ suc n * tens k) (times-one (suc n)) (on-the-right (suc n) 1 (tens k) (one-at-least k))) p
      where
      on-the-right : (a b c : Nat) → b ≤ c → a * b ≤ a * c
      on-the-right zero    b c p = tt
      on-the-right (suc a) b c p = ≤-trans (b + a * b) (b + a * c) (c + a * c) (on-left b (on-the-right a b c p)) (on-right (a * c) {b} {c} p)

    done : (p : Place) (n : Nat) → Right p n → kind most (number n) ≡ large-if (is-full p)
    done zeros    n r = cong sized (trans (cong (_< tens most) r) (small-is 0 (one-at-least most)))
    done (more k) n r = cong sized (small-is n (fewer k n (fst r)))
    done full     n r = cong sized (large-is n r)

    ends-at : (m : Bool) (p : Place) (n : Nat) → Right p n → ending most (reading m p) ≡ said (worse (large-if m) (worse (kind most (number n)) good))
    ends-at m p n r = trans (plain m p n r) (cong (λ k → said (worse (large-if m) (worse k good))) (sym (done p n r)))
      where
      on : (m f : Bool) → counted most (either m f) ≡ said (worse (large-if m) (worse (large-if f) good))
      on true  true  = refl
      on true  false = refl
      on false true  = refl
      on false false = refl
      plain : (m : Bool) (p : Place) (n : Nat) → Right p n → ending most (reading m p) ≡ said (worse (large-if m) (worse (large-if (is-full p)) good))
      plain m zeros    n r = on m false
      plain m (more k) n r = on m false
      plain m full     n r = on m true

    worse-bad : (k l : Kind) → worse k (worse bad l) ≡ bad
    worse-bad good  l = refl
    worse-bad large l = refl
    worse-bad bad   l = refl

    both-large : (m f : Bool) (k : Kind) → worse (large-if (either m f)) k ≡ worse (large-if m) (worse (large-if f) k)
    both-large true  true  good  = refl
    both-large true  true  large = refl
    both-large true  true  bad   = refl
    both-large true  false good  = refl
    both-large true  false large = refl
    both-large true  false bad   = refl
    both-large false f     k     = refl

    stays-wrong : (cs : List Nat) → ending most (steps most wrong cs) ≡ malformed
    stays-wrong []       = refl
    stays-wrong (c ∷ cs) = stays-wrong cs

    -- Behind a blank, and in a numeral
    at-start  : (m : Bool) (cs : List Nat) → ending most (steps most (reading m fresh) cs) ≡ said (worse (large-if m) (worst most (fst (split cs) ∷ snd (split cs))))
    in-middle : (m : Bool) (p : Place) (n : Nat) → Right p n → (cs : List Nat)
              → ending most (steps most (reading m p) cs) ≡ said (worse (large-if m) (worse (kind most (digits (length (fst (split cs))) n (fst (split cs)))) (worst most (snd (split cs)))))
    at-start m [] = sym (cong said (worse-bad (large-if m) good))
    at-start m (c ∷ cs) with blank c
    ... | true  = trans (stays-wrong cs) (sym (cong said (worse-bad (large-if m) (worst most (fst (split cs) ∷ snd (split cs))))))
    ... | false = by (digit c) refl
      where
      w = fst (split cs)
      by : (d : Maybe Nat) → digit c ≡ d → ending most (steps most (within most m fresh d) cs) ≡ said (worse (large-if m) (worse (kind most (CA21D.Reading.digit-then (length w) 0 d w)) (worst most (snd (split cs)))))
      by nothing        e = trans (stays-wrong cs) (sym (cong said (worse-bad (large-if m) (worst most (snd (split cs))))))
      by (just zero)    e = in-middle m zeros 0 refl cs
      by (just (suc d)) e = in-middle m (first-digit most most) (suc d) (first-right most (suc d) refl (small c (suc d) e) tt) cs
    in-middle m p n r [] = ends-at m p n r
    in-middle m p n r (c ∷ cs) with blank c
    ... | true  = trans (cong (λ s → ending most (steps most s cs)) (next p r)) (trans (at-start (either m (is-full p)) cs) (cong said (trans (both-large m (is-full p) _) (cong (λ k → worse (large-if m) (worse k _)) (sym (done p n r))))))
      where
      next : (p : Place) → Right p n → ended most m p ≡ reading (either m (is-full p)) fresh
      next zeros    r = refl
      next (more k) r = refl
      next full     r = refl
    ... | false = by (digit c) refl
      where
      w = fst (split cs)
      by : (d : Maybe Nat) → digit c ≡ d → ending most (steps most (within most m p d) cs) ≡ said (worse (large-if m) (worse (kind most (CA21D.Reading.digit-then (length w) n d w)) (worst most (snd (split cs)))))
      by nothing  e = trans (stays-wrong cs) (sym (cong said (worse-bad (large-if m) (worst most (snd (split cs))))))
      by (just d) e = in-middle m (next-place most p d) (n * 10 + d) (next-right p n d (small c d e) r) cs

    of-task : (cs : List Nat) → ending most (steps most in-task cs) ≡ said (worst most (numerals cs))
    of-task [] = refl
    of-task (c ∷ cs) with blank c
    ... | true  = at-start false cs
    ... | false = of-task cs

  is-plain : (longest : Nat) (cs : List Nat) → check longest most cs ≡ plainly longest most cs
  is-plain longest cs = by (longest < length cs) refl
    where
    by : (b : Bool) → (longest < length cs) ≡ b → run most longest in-task cs ≡ Plainly.by longest most cs b
    by true  e = run-long longest in-task cs (is-below longest (length cs) e)
    by false e = trans (run-short longest in-task cs (isn't-below longest (length cs) e)) (of-task cs)
