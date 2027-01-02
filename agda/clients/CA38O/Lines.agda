{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA38O, EXECUTABLE SUPPORT: the whole client on text. All expected results are written by hand. No other module
-- of the step imports this one. The policy 2 1 1 0 grants the rows that are left, 2 0 n 0 grants n, and
-- 1 0 1 1 0 1 1 2 2 0 0 grants twice the rows. An `e` line has commands, rows, refusals, work, refused, steps and the
-- largest number before the program.
module CA38O.Lines where

open import Kics.Base
open import CA38O.Check
open import CA38O.Program
import CA37O.Program as Limited
open import Agda.Builtin.String using (String)

-- A line that is fine gets CA37O's answer. This is so for every text and all limits.
as-before : (longest most : Nat) (line : String) → verdict longest most line ≡ fine → guarded longest most line ≡ Limited.program line
as-before longest most line = by (verdict longest most line)
  where
  by : (v : Verdict) → v ≡ fine → passed v line ≡ Limited.program line
  by fine            e = refl
  by too-long        ()
  by malformed       ()
  by too-many-digits ()

------------------------------------------------------------------------
-- The limits

-- 24 characters, and no numeral of more than two digits
exact : (guarded 24 2 "e 9 9 9 9 0 1 36 2 1 1 0" ≡ "9 0 1+0\n") × (Limited.program "e 9 9 9 9 0 1 36 2 1 1 0" ≡ "9 0 1+0\n")
exact = refl , refl
one-less : (guarded 23 2 "e 9 9 9 9 0 1 36 2 1 1 0" ≡ "too long\n") × (guarded 24 1 "e 9 9 9 9 0 1 36 2 1 1 0" ≡ "too many digits\n")
one-less = refl , refl

-- Zeros in front are no digits. They count for the length, like every character.
zeros-in-front : (guarded 99 1 "e 9 9 9 9 0 1 9 2 0 0000000000000000000000000000000000000009 0" ≡ "9 0 1+0\n")
               × ((guarded 40 1 "e 9 9 9 9 0 1 9 2 0 0000000000000000000000000000000000000009 0" ≡ "too long\n") × (guarded 99 0 "e 000 0 0 0 0 0 0 0" ≡ "undecided 0+0\n"))
zeros-in-front = refl , (refl , refl)

-- The numeral 1000 stands behind the grant, and nothing reads it. CA37O's client passes over it. Here the line is refused.
unused : (Limited.program "e 9 9 9 9 0 1 9 2 1 1 2 0 1000 0" ≡ "9 0 1+0\n") × ((guarded 99 3 "e 9 9 9 9 0 1 9 2 1 1 2 0 1000 0" ≡ "too many digits\n") × (guarded 99 4 "e 9 9 9 9 0 1 9 2 1 1 2 0 1000 0" ≡ "9 0 1+0\n"))
unused = refl , (refl , refl)
-- CA37O's own limits are numerals of the line: the steps, and the largest number.
own-limits : (guarded 99 3 "e 9 9 9 9 0 1000 9 2 1 1 0" ≡ "too many digits\n") × (guarded 99 3 "e 9 9 9 9 0 1 1000 2 1 1 0" ≡ "too many digits\n")
own-limits = refl , refl

------------------------------------------------------------------------
-- What comes first

-- Each line has all that the later ones have, too.
in-order : (guarded 10 1 "e 9 9 9 9 0 1 x 2 0 1000 0" ≡ "too long\n")
         × ((guarded 99 1 "e 9 9 9 9 0 1 1000 2 0 1x 0" ≡ "malformed\n")
         × ((guarded 99 1 "e 9 9 9 9 0 1 9 2 0 1000 7 7" ≡ "too many digits\n")
         × ((guarded 99 4 "e 9 9 9 9 0 1 9 2 0 1000 7 7" ≡ "not a request\n")
         × ((guarded 99 4 "e 9 9 9 9 0 0 9 2 0 1000 0" ≡ "undecided 0+0\n") × (guarded 99 4 "e 9 9 9 9 0 1 9 2 0 1000 0" ≡ "too large 0 1+0\n")))))
in-order = refl , (refl , (refl , (refl , (refl , refl))))
-- Behind the limit nobody looks, and so a malformed line may be called too long.
by-length : (guarded 8 9 "e 1 x 1 1" ≡ "too long\n") × (guarded 9 9 "e 1 x 1 1" ≡ "malformed\n")
by-length = refl , refl
-- Two blanks, or one at the end, are a numeral without a digit. CA37O's client refuses them, too.
blanks : (guarded 99 9 "e 9  9" ≡ "malformed\n") × ((guarded 99 9 "e 9 " ≡ "malformed\n") × (Limited.program "e 9 9 9 9 0 1 36 2 1 1 0 " ≡ "not a request\n"))
blanks = refl , (refl , refl)
-- The sum 9 + 9 is made by the program, so it is for the largest number, and not for the digits.
a-sum : (guarded 99 1 "e 9 9 9 9 0 2 9 1 0 1 1 0 1 1 2 2 0 0" ≡ "too large 1 3+1\n") × (guarded 99 2 "e 9 9 9 9 0 2 18 1 0 1 1 0 1 1 2 2 0 0" ≡ "18 0 3+2\n")
a-sum = refl , refl

------------------------------------------------------------------------
-- The limits of the limits

limits : (program "g 99 2" "e 9 9 9 9 0 1 36 2 1 1 0" ≡ "9 0 1+0\n") × ((program "v 99 1" "e 9 9 9 9 0 1 36 2 1 1 0" ≡ "too many digits\n")
       × ((program "g 1000000 2" "e 9 9 9 9 0 1 36 2 1 1 0" ≡ "no limits\n") × ((program "g 99" "e" ≡ "no limits\n") × (program "g 999999 999999" "e" ≡ "not a request\n"))))
limits = refl , (refl , (refl , (refl , refl)))
