{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA36I, the display and the reader of a layout belong together. For every layout:
--
--   `read-back`     the reader gets from shown rows these rows, in order, each as often;
--   `only-shown`    and it takes nothing else: what it reads is what those rows look like;
--   `one-display`   so two lists of rows that look the same are the same;
--   `letters-back`  the same from characters.
--
-- The layout has to be the same on both sides. `ambiguous` has two different rows that look the
-- same in two bare layouts. With names there is no such pair (`names-tell`).
module CA36I.LayoutsRight where

open import Kics.Base
open import Kics.Bag using (sym; trans; cong)
open import Agda.Builtin.Char using (Char)
open import Agda.Builtin.Nat using (_==_)
open import CA22B.Text as Text using (Symbol; digits; digits-by; read; write; code; symbol; same-number; itself; both-true)
open import CA13D.Arithmetic using (quotient; _*_; _-_)
open import CA36I.Layouts
open Symbol

private
  cong₂ : {A B C : Set} (f : A → B → C) {a a′ : A} {b b′ : B} → a ≡ a′ → b ≡ b′ → f a b ≡ f a′ b′
  cong₂ f refl refl = refl

  over : {A : Set} (xs ys zs : List A) → (xs ++ ys) ++ zs ≡ xs ++ (ys ++ zs)
  over []       ys zs = refl
  over (a ∷ xs) ys zs = cong (a ∷_) (over xs ys zs)

  -- Digits, and then something
  digits-over    : (fuel n : Nat) (ds cs : List Symbol) → digits fuel n ds ++ cs ≡ digits fuel n (ds ++ cs)
  digits-by-over : (fuel n q : Nat) (ds cs : List Symbol) → digits-by fuel n q ds ++ cs ≡ digits-by fuel n q (ds ++ cs)
  digits-over zero       n ds cs = refl
  digits-over (suc fuel) n ds cs = digits-by-over fuel n (quotient n 9) ds cs
  digits-by-over fuel n zero    ds cs = refl
  digits-by-over fuel n (suc q) ds cs = digits-over fuel (suc q) (symbol (n - suc q * 10) ∷ ds) cs

  numbers-over : (ss ts : List Sign) → numbers-in (ss ++ ts) ≡ numbers-in ss ++ numbers-in ts
  numbers-over []             ts = refl
  numbers-over (digit c ∷ ss) ts = cong (c ∷_) (numbers-over ss ts)
  numbers-over (comma ∷ ss)   ts = cong (end ∷_) (numbers-over ss ts)
  numbers-over (space ∷ ss)   ts = cong (end ∷_) (numbers-over ss ts)
  numbers-over (x ∷ ss)       ts = numbers-over ss ts
  numbers-over (plus ∷ ss)    ts = numbers-over ss ts
  numbers-over (y ∷ ss)       ts = numbers-over ss ts
  numbers-over (equals ∷ ss)  ts = numbers-over ss ts
  numbers-over (z ∷ ss)       ts = numbers-over ss ts

  of-digits : (cs : List Symbol) → numbers-in (digits-as cs) ≡ cs
  of-digits []       = refl
  of-digits (c ∷ cs) = cong (c ∷_) (of-digits cs)

  -- A numeral that a comma or a space ends is a number of CA22B.Text.
  of-numeral : (n : Nat) (ns : List Nat) → numbers-in (numeral n) ++ end ∷ write ns ≡ write (n ∷ ns)
  of-numeral n ns = trans (cong (_++ end ∷ write ns) (of-digits (digits (suc n) n []))) (digits-over (suc n) n [] (end ∷ write ns))

  no-numbers-1 : (l : Layout) → numbers-in (name-1 l) ≡ []
  no-numbers-1 (sum-first in-notation bare)  = refl
  no-numbers-1 (z-first in-notation bare)    = refl
  no-numbers-1 (sum-first in-notation named) = refl
  no-numbers-1 (z-first in-notation named)   = refl

  no-numbers-2 : (l : Layout) → numbers-in (name-2 l) ≡ []
  no-numbers-2 (sum-first in-notation bare)  = refl
  no-numbers-2 (z-first in-notation bare)    = refl
  no-numbers-2 (sum-first in-notation named) = refl
  no-numbers-2 (z-first in-notation named)   = refl

  listed : Order → List Row → List Nat
  listed o []       = []
  listed o (r ∷ rs) = fst (ordered o r) ∷ snd (ordered o r) ∷ listed o rs

  numbers-shown : (l : Layout) (rs : List Row) → numbers-in (shown l rs) ≡ write (listed (order l) rs)
  numbers-shown l []       = refl
  numbers-shown l (r ∷ rs) =
    trans (cong numbers-in (trans (over (name-1 l) _ after) (cong (name-1 l ++_) (trans (over (numeral a) _ after) (cong (λ ss → numeral a ++ comma ∷ ss) (over (name-2 l) (numeral c) after))))))
    (trans (trans (numbers-over (name-1 l) _) (cong (_++ numbers-in (numeral a ++ comma ∷ (name-2 l ++ (numeral c ++ after)))) (no-numbers-1 l)))
    (trans (numbers-over (numeral a) _)
    (trans (cong (λ cs → numbers-in (numeral a) ++ end ∷ cs) (trans (trans (numbers-over (name-2 l) _) (cong (_++ numbers-in (numeral c ++ after)) (no-numbers-2 l)))
      (trans (numbers-over (numeral c) after) (trans (cong (λ cs → numbers-in (numeral c) ++ end ∷ cs) (numbers-shown l rs)) (of-numeral c (listed (order l) rs))))))
    (of-numeral a (c ∷ listed (order l) rs)))))
    where
    a = fst (ordered (order l) r)
    c = snd (ordered (order l) r)
    after = space ∷ shown l rs

  back-in-order : (o : Order) (r : Row) → ordered o (ordered o r) ≡ r
  back-in-order sum-first r = refl
  back-in-order z-first   r = refl

  pairs-listed : (o : Order) (rs : List Row) → in-pairs o (listed o rs) ≡ rs
  pairs-listed o []       = refl
  pairs-listed o (r ∷ rs) = cong₂ _∷_ (back-in-order o r) (pairs-listed o rs)

  signs-same : (ss : List Sign) → same-signs ss ss ≡ true
  signs-same []       = refl
  signs-same (s ∷ ss) = trans (cong (_&& same-signs ss ss) (itself (sign-code s))) (signs-same ss)

  sign-of : Nat → Sign
  sign-of 11 = comma
  sign-of 12 = space
  sign-of 13 = x
  sign-of 14 = plus
  sign-of 15 = y
  sign-of 16 = equals
  sign-of 17 = z
  sign-of n  = digit (symbol n)

  code-back : (s : Sign) → sign-of (sign-code s) ≡ s
  code-back (digit d0)  = refl
  code-back (digit d1)  = refl
  code-back (digit d2)  = refl
  code-back (digit d3)  = refl
  code-back (digit d4)  = refl
  code-back (digit d5)  = refl
  code-back (digit d6)  = refl
  code-back (digit d7)  = refl
  code-back (digit d8)  = refl
  code-back (digit d9)  = refl
  code-back (digit end) = refl
  code-back comma  = refl
  code-back space  = refl
  code-back x      = refl
  code-back plus   = refl
  code-back y      = refl
  code-back equals = refl
  code-back z      = refl

  same-are : (ss ts : List Sign) → same-signs ss ts ≡ true → ss ≡ ts
  same-are []       []       e = refl
  same-are (s ∷ ss) (t ∷ ts) e = let p , q = both-true e in
    cong₂ _∷_ (trans (sym (code-back s)) (trans (cong sign-of (same-number (sign-code s) (sign-code t) p)) (code-back t))) (same-are ss ts q)

------------------------------------------------------------------------

read-back : (l : Layout) (rs : List Row) → understood l (shown l rs) ≡ just rs
read-back l rs = trans (cong (Understood.checked l (shown l rs)) its-rows) (cong (λ b → only-if b rs) (signs-same (shown l rs)))
  where
  its-rows : in-pairs (order l) (read (numbers-in (shown l rs))) ≡ rs
  its-rows = trans (cong (λ cs → in-pairs (order l) (read cs)) (numbers-shown l rs)) (trans (cong (in-pairs (order l)) (Text.read-back (listed (order l) rs))) (pairs-listed (order l) rs))

private
  the : {A : Set} → A → Maybe A → A
  the a (just b) = b
  the a nothing  = a

only-shown : (l : Layout) (ss : List Sign) (rs : List Row) → understood l ss ≡ just rs → ss ≡ shown l rs
only-shown l ss rs = by (in-pairs (order l) (read (numbers-in ss)))
  where
  by : (found : List Row) → Understood.checked l ss found ≡ just rs → ss ≡ shown l rs
  by found e with same-signs (shown l found) ss | same-are (shown l found) ss
  by found e  | true  | s = trans (sym (s refl)) (cong (λ m → shown l (the found m)) e)
  by found () | false | _

one-display : (l : Layout) (rs rs′ : List Row) → shown l rs ≡ shown l rs′ → rs ≡ rs′
one-display l rs rs′ e = cong (the rs) (trans (sym (read-back l rs)) (trans (cong (understood l) e) (read-back l rs′)))

-- Two lines, one after the other
shown-over : (l : Layout) (rs rs′ : List Row) → shown l (rs ++ rs′) ≡ shown l rs ++ shown l rs′
shown-over l []       rs′ = refl
shown-over l (r ∷ rs) rs′ = trans (cong (λ ss → row-as l r ++ space ∷ ss) (shown-over l rs rs′)) (sym (over (row-as l r) (space ∷ shown l rs) (shown l rs′)))

------------------------------------------------------------------------
-- From characters

private
  letter-back : (s : Sign) → sign (letter s) ≡ just s
  letter-back (digit d0)  = refl
  letter-back (digit d1)  = refl
  letter-back (digit d2)  = refl
  letter-back (digit d3)  = refl
  letter-back (digit d4)  = refl
  letter-back (digit d5)  = refl
  letter-back (digit d6)  = refl
  letter-back (digit d7)  = refl
  letter-back (digit d8)  = refl
  letter-back (digit d9)  = refl
  letter-back (digit end) = refl
  letter-back comma  = refl
  letter-back space  = refl
  letter-back x      = refl
  letter-back plus   = refl
  letter-back y      = refl
  letter-back equals = refl
  letter-back z      = refl

  signs-back : (ss : List Sign) → signs (letters ss) ≡ just ss
  signs-back []       = refl
  signs-back (s ∷ ss) = cong₂ (Signs.joined (letter s) (letters ss)) (letter-back s) (signs-back ss)

letters-back : (l : Layout) (rs : List Row) → rows-from l (letters (shown l rs)) ≡ just rs
letters-back l rs = trans (cong (Rows-from.by l (letters (shown l rs))) (signs-back (shown l rs))) (read-back l rs)

------------------------------------------------------------------------
-- Another layout

ambiguous : (a c : Nat) → shown (sum-first in-notation bare) ((a , c) ∷ []) ≡ shown (z-first in-notation bare) ((c , a) ∷ [])
ambiguous a c = refl

names-tell : (o o′ : Order) (r r′ : Row) (rs rs′ : List Row) → shown (o in-notation named) (r ∷ rs) ≡ shown (o′ in-notation named) (r′ ∷ rs′) → (o ≡ o′) × (r ∷ rs ≡ r′ ∷ rs′)
names-tell sum-first sum-first r r′ rs rs′ e = refl , one-display (sum-first in-notation named) (r ∷ rs) (r′ ∷ rs′) e
names-tell z-first   z-first   r r′ rs rs′ e = refl , one-display (z-first in-notation named) (r ∷ rs) (r′ ∷ rs′) e
names-tell sum-first z-first   r r′ rs rs′ ()
names-tell z-first   sum-first r r′ rs rs′ ()
