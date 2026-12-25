{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA19E, closed cases with numbers written by hand, and the wrong ways to count.
module CA19E.Controls where

open import Kics.Base
open import Kics.Bag using (each)
open import CA13H.Language using (Val; Var; Problem; _is_; _≐_; _≢_)
open import CA13H.Brute using (sift)
open import CA15B.Program using (leaf; dead; none) renaming (read to read-bit; Var to Bit)
open import CA15C.Finite using (size)
open import CA15D.Rows using (map)
open import CA18C.Spec
open import CA18C.Regions
open import CA18C.Whole using (tagged-rows; delivered)
open import CA18C.Controls using (x; y; label; plain; opposite; constantly; one-bit; v₁; v₂; seen-is; both-x; mixed; support)
open import CA18H.Lists using (_*_; total)
open import CA19E.Count
import CA19E.Readout
import CA15D.Answer

private variable
  n k : Nat

-- The three observers. None of them lists a completion.
three : (n k : Nat) → List (Entry n k) → Nat × (Nat × Nat)
three n k es = derivations es , (all-completions es , CA19E.Readout.results n k es)

-- Two of them, read off the list of all completions
listed : (n k f : Nat) → Problem k → Search n k → Nat × Nat
listed n k f cs t = size (delivered n k f cs t) , size (support n k (narrowed n k f cs t))

------------------------------------------------------------------------
-- 1. CA18C's example: two alternatives show `x`, and nobody reads `y`

before after : List (Entry 3 1)
before = narrowed 3 1 1 [] both-x
after  = narrowed 3 1 1 (seen-is true) both-x

two-eight-two : three 3 1 before ≡ (2 , (8 , 2))
two-eight-two = refl

two-four-one : three 3 1 after ≡ (2 , (4 , 1))
two-four-one = refl

both-listed : (listed 3 1 1 [] both-x ≡ (8 , 2)) × (listed 3 1 1 (seen-is true) both-x ≡ (4 , 1))
both-listed = refl , refl

-- Before the condition each alternative has two groups of two, and after it one.
groups-of-two : (map (entry-groups 3 1) before ≡ ((2 , v₁ false) ∷ (2 , v₁ true) ∷ []) ∷ ((2 , v₁ false) ∷ (2 , v₁ true) ∷ []) ∷ [])
              × (map (entry-groups 3 1) after ≡ ((2 , v₁ true) ∷ []) ∷ ((2 , v₁ true) ∷ []) ∷ [])
groups-of-two = refl , refl

------------------------------------------------------------------------
-- 2. Alternatives without children: a contradiction, a failure, and a path that stopped.
-- The stopped path has a completion as soon as it gets its fuel.

no-children : (map completions (narrowed 3 1 2 (seen-is true) mixed) ≡ 0 ∷ 0 ∷ 0 ∷ [])
            × (map completions (narrowed 3 1 3 (seen-is true) mixed) ≡ 0 ∷ 0 ∷ 0 ∷ 1 ∷ [])
no-children = refl , refl

later : all-completions (each (narrowed 3 1 2 (seen-is true) mixed) (onward 3 1 1)) ≡ 1
later = refl

------------------------------------------------------------------------
-- 3. A shared bit: both visible bits are `x`. Two open bits would give four results.

twice-x x-and-not : Search 3 2
twice-x   = leaf ((tt , plain x) , plain x)
x-and-not = leaf ((tt , plain x) , opposite x)

shared : (entry-groups 3 2 (answered (none 3) (translated 3 2 (none 3) ((tt , plain x) , plain x))) ≡ (4 , v₂ false false) ∷ (4 , v₂ true true) ∷ [])
       × (three 3 2 (narrowed 3 2 0 [] twice-x) ≡ (1 , (8 , 2)))
shared = refl , refl

-- So the two can't differ, and in the other program they always do.
shared-tells : (three 3 2 (narrowed 3 2 0 (inl tt ≢ inr (inl tt) ∷ []) twice-x) ≡ (0 , (0 , 0)))
             × (three 3 2 (narrowed 3 2 0 (inl tt ≢ inr (inl tt) ∷ []) x-and-not) ≡ (1 , (8 , 2)))
shared-tells = refl , refl

------------------------------------------------------------------------
-- 4. Free and forced bits together: an equality forces one of the two visible bits. The
-- label stays free.

x-and-y : Search 3 2
x-and-y = leaf ((tt , plain x) , plain y)

forced : (all-completions (narrowed 3 2 0 [] x-and-y) ≡ 8)
       × (three 3 2 (narrowed 3 2 0 (inl tt ≐ inr (inl tt) ∷ []) x-and-y) ≡ (1 , (4 , 2)))
forced = refl , refl

------------------------------------------------------------------------
-- 5. Unequal numbers of children. The caller asks for `true`. Where `x` is false the
-- program shows `y`, so `y` is forced; where `x` is true it shows `true`, and `y` is free.

first second : Bit 2
first  = inl tt
second = inr (inl tt)

x-or-y : Search 2 1
x-or-y = read-bit first (leaf (one-bit (plain second))) (leaf (one-bit (constantly true)))

one-and-two : (map completions (narrowed 2 1 1 (seen-is true) x-or-y) ≡ 1 ∷ 2 ∷ [])
            × (all-completions (narrowed 2 1 1 (seen-is true) x-or-y) ≡ 3)
one-and-two = refl , refl

------------------------------------------------------------------------
-- 6. The same disjunction as a test on two visible open bits. No store can hold it. The
-- hidden label is still a factor. `x` false has one passing value of `y`, and `x` true two.

either-true : Val 2 → Bool
either-true ((_ , a) , b) = a || b

with-x : Bool → Val 2 → Bool
with-x c v@((_ , a) , _) = CA13H.Brute.same a c && either-true v

open-two : List (Entry 3 2)
open-two = narrowed 3 2 0 [] x-and-y

by-groups : (map (entry-groups 3 2) open-two ≡ ((2 , v₂ false false) ∷ (2 , v₂ true false) ∷ (2 , v₂ false true) ∷ (2 , v₂ true true) ∷ []) ∷ [])
          × ((tested 3 2 either-true open-two ≡ 6) × (size (sift (λ e → either-true (visible {3} e)) (each open-two (tagged-rows 3 2))) ≡ 6))
by-groups = refl , refl , refl

per-parent : (tested 3 2 (with-x false) open-two ≡ 2) × (tested 3 2 (with-x true) open-two ≡ 4)
per-parent = refl , refl

-- Wrong: both values of `x` pass with some `y`, so take two, times the two values of `y`,
-- times the two of the label.
by-domain-size : Nat
by-domain-size = (2 * 2) * 2

not-the-product : by-domain-size ≡ 8
not-the-product = refl

-- Wrong: a row for each proof that it passes. The row with both bits true has two.
proofs : Val 2 → Nat
proofs ((_ , a) , b) = unless a 1 + unless b 1

by-proofs : List (Entry n 2) → Nat
by-proofs {n} = total λ e → total (λ g → fst g * proofs (snd g)) (entry-groups n 2 e)

one-row-twice : by-proofs open-two ≡ 8
one-row-twice = refl

-- Wrong: a forced bit counted like a free one.
all-free : (m : Nat) → Nat
all-free zero    = 1
all-free (suc m) = all-free m * 2

all-doubled : List (Entry n k) → Nat
all-doubled = total λ { (answered _ a) → all-free (CA15D.Answer.private′ a) ; _ → 0 }

------------------------------------------------------------------------
-- 7. Sixty-four bits. The lists of completions could never be built. Agda computes these
-- numbers while it checks the file.

one-of two-of : Bit 64
one-of = inl tt
two-of = inr (inl tt)

wide : Search 64 1
wide = read-bit one-of (leaf (one-bit {64} (plain {64} two-of))) (leaf (one-bit {64} (plain {64} two-of)))

wide-numbers : (three 64 1 (narrowed 64 1 1 [] wide) ≡ (2 , (18446744073709551616 , 2)))
             × (three 64 1 (narrowed 64 1 1 (seen-is true) wide) ≡ (2 , (9223372036854775808 , 1)))
wide-numbers = refl , refl

wide-tested : tested 64 2 either-true (narrowed 64 2 0 [] (leaf ((tt , plain {64} one-of) , plain {64} two-of))) ≡ 13835058055282163712
wide-tested = refl
