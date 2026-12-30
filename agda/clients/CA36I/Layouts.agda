{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA36I, how rows are written: a finite family of layouts for rows that are pairs of numbers.
-- One description, a `Layout`, gives both the display (`shown`) and the reader (`understood`).
-- CA36I.LayoutsRight proves that the reader gets back exactly the rows that were shown.
--
--   sum-first bare    4,0             z-first bare    0,4
--   sum-first named   x+y=4,z=0       z-first named   z=0,x+y=4
--
-- A bare row doesn't say which of its two numbers comes first. So the layout has to be known, and
-- CA36I.Envelope stores it beside the text of a search.
module CA36I.Layouts where

open import Kics.Base
open import Agda.Builtin.Char using (Char)
open import Agda.Builtin.Nat using (_==_)
open import CA22B.Text using (Symbol; digits; read; code)
open Symbol

Row : Set
Row = Nat × Nat

data Order : Set where
  sum-first z-first : Order

data Notation : Set where
  bare named : Notation

record Layout : Set where
  constructor _in-notation_
  field
    order    : Order
    notation : Notation
open Layout public

------------------------------------------------------------------------
-- The letters of rows

data Sign : Set where
  digit                        : Symbol → Sign
  comma space x plus y equals z : Sign

letter : Sign → Char
letter (digit d0)  = '0'
letter (digit d1)  = '1'
letter (digit d2)  = '2'
letter (digit d3)  = '3'
letter (digit d4)  = '4'
letter (digit d5)  = '5'
letter (digit d6)  = '6'
letter (digit d7)  = '7'
letter (digit d8)  = '8'
letter (digit d9)  = '9'
letter (digit end) = '.'
letter comma       = ','
letter space       = ' '
letter x           = 'x'
letter plus        = '+'
letter y           = 'y'
letter equals      = '='
letter z           = 'z'

sign : Char → Maybe Sign
sign '0' = just (digit d0)
sign '1' = just (digit d1)
sign '2' = just (digit d2)
sign '3' = just (digit d3)
sign '4' = just (digit d4)
sign '5' = just (digit d5)
sign '6' = just (digit d6)
sign '7' = just (digit d7)
sign '8' = just (digit d8)
sign '9' = just (digit d9)
sign '.' = just (digit end)
sign ',' = just comma
sign ' ' = just space
sign 'x' = just x
sign '+' = just plus
sign 'y' = just y
sign '=' = just equals
sign 'z' = just z
sign _   = nothing

letters : List Sign → List Char
letters []       = []
letters (s ∷ ss) = letter s ∷ letters ss

signs : List Char → Maybe (List Sign)
signs []       = just []
signs (c ∷ cs) = joined (sign c) (signs cs)
  module Signs where
  joined : Maybe Sign → Maybe (List Sign) → Maybe (List Sign)
  joined (just s) (just ss) = just (s ∷ ss)
  joined _        _         = nothing

------------------------------------------------------------------------
-- Display

digits-as : List Symbol → List Sign
digits-as []       = []
digits-as (c ∷ cs) = digit c ∷ digits-as cs

numeral : Nat → List Sign
numeral n = digits-as (digits (suc n) n [])

-- The sum x + y and the number z, in the order in which they are written
ordered : Order → Row → Row
ordered sum-first (a , c) = a , c
ordered z-first   (a , c) = c , a

sum-name z-name : List Sign
sum-name = x ∷ plus ∷ y ∷ equals ∷ []
z-name   = z ∷ equals ∷ []

name-1 name-2 : Layout → List Sign
name-1 (_         in-notation bare)  = []
name-1 (sum-first in-notation named) = sum-name
name-1 (z-first   in-notation named) = z-name
name-2 (_         in-notation bare)  = []
name-2 (sum-first in-notation named) = z-name
name-2 (z-first   in-notation named) = sum-name

row-as : Layout → Row → List Sign
row-as l r = name-1 l ++ (numeral (fst (ordered (order l) r)) ++ comma ∷ (name-2 l ++ numeral (snd (ordered (order l) r))))

-- As Saved.Driver writes the rows of a line: a space after each
shown : Layout → List Row → List Sign
shown l []       = []
shown l (r ∷ rs) = row-as l r ++ space ∷ shown l rs

------------------------------------------------------------------------
-- Reading. A reading counts only if its rows are written with the very same signs.

numbers-in : List Sign → List Symbol
numbers-in []             = []
numbers-in (digit c ∷ ss) = c ∷ numbers-in ss
numbers-in (comma ∷ ss)   = end ∷ numbers-in ss
numbers-in (space ∷ ss)   = end ∷ numbers-in ss
numbers-in (x ∷ ss)       = numbers-in ss
numbers-in (plus ∷ ss)    = numbers-in ss
numbers-in (y ∷ ss)       = numbers-in ss
numbers-in (equals ∷ ss)  = numbers-in ss
numbers-in (z ∷ ss)       = numbers-in ss

in-pairs : Order → List Nat → List Row
in-pairs o (a ∷ c ∷ ns) = ordered o (a , c) ∷ in-pairs o ns
in-pairs o _            = []

sign-code : Sign → Nat
sign-code (digit c) = code c
sign-code comma     = 11
sign-code space     = 12
sign-code x         = 13
sign-code plus      = 14
sign-code y         = 15
sign-code equals    = 16
sign-code z         = 17

same-signs : List Sign → List Sign → Bool
same-signs []       []       = true
same-signs []       (_ ∷ _)  = false
same-signs (_ ∷ _)  []       = false
same-signs (s ∷ ss) (t ∷ ts) = (sign-code s == sign-code t) && same-signs ss ts

only-if : Bool → List Row → Maybe (List Row)
only-if true  rs = just rs
only-if false _  = nothing

understood : Layout → List Sign → Maybe (List Row)
understood l ss = checked (in-pairs (order l) (read (numbers-in ss)))
  module Understood where
  checked : List Row → Maybe (List Row)
  checked rs = only-if (same-signs (shown l rs) ss) rs

-- From the characters of a line
rows-from : Layout → List Char → Maybe (List Row)
rows-from l cs = by (signs cs)
  module Rows-from where
  by : Maybe (List Sign) → Maybe (List Row)
  by (just ss) = understood l ss
  by nothing   = nothing
