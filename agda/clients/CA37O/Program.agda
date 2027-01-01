{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA37O, EXECUTABLE SUPPORT: what is printed for one line of the input. A line is one of CA36O.Program, with
-- the largest number behind the steps:
--
--   e <commands> <rows> <refusals> <work> <refused> <steps> <largest> <program>      one call of the program
--   a<kind> ... <steps> <largest> <program>         the transcript
--   n<kind> ... <steps> <largest> <program>         the same, and only the sums are printed
--   r<kind> ... <steps> <largest> <program>         the transcript with CA36O's reader going on, as CA36O prints it, but
--                                                   without comparisons
--   l <numbers>                                   how many there are. None of them is worked out
module CA37O.Program where

open import Kics.Base
open import Asking using (_&_)
open import CA13D.General using (size)
open import CA22M.Program using (words)
open import CA31O.Program using (all-numbers)
open import CA33O.Adaptive using (Answerer)
open import CA33O.Program using (named ; rows-shown)
open import CA34O.Budgeted using (budget)
open import CA35O.Metered using (no-more-rows)
import CA35O.Program as Earlier
open import CA36O.Language using (inputs ; vars) renaming (Program to Code)
import CA36O.Program as Before
open import CA37O.Bounded
open import CA37O.Reader
open import Agda.Builtin.Char using (Char)
open import Agda.Builtin.String using (String ; primStringToList ; primShowNat)

worked-shown : Worked → String
worked-shown (worked c a) = primShowNat c & "+" & primShowNat a

taken : Took → String
taken (took n c) = primShowNat n & "/" & worked-shown c

last-call : Maybe Took → String
last-call (just u) = taken u & " "
last-call nothing  = "- "

shown : Taken → String
shown (vs for n after u then z)          = primShowNat n & ":" & rows-shown vs & taken u & "; " & shown z
shown (r to n looks v after u again z)   = primShowNat n & " " & named r & " " & primShowNat v & "; " & taken u & "; " & shown z
shown (stops why s b w _ u S)            = last-call u & primShowNat S & " " & Earlier.ending why s b w
shown (undecided-after u at s b w _)     = taken u & " 0 undecided " & Earlier.ending no-more-rows s b w
shown (too-large-after u at s b w _ S)   = taken u & " " & primShowNat S & " too large " & Earlier.ending no-more-rows s b w

count : (pages rows refusals looks steps comparisons sums : Nat) → Taken → String
count p r f v s c a (vs for _ after took n (worked d b) then z) = go (suc p) (size vs + r) (n + s) (d + c) (b + a)
  where
  go : Nat → Nat → Nat → Nat → Nat → String
  go p r s c a = Earlier.after p (Earlier.after r (Earlier.after s (Earlier.after c (Earlier.after a (count p r f v s c a z)))))
count p r f v s c a (_ to _ looks w after took n (worked d b) again z) = go (suc f) (w + v) (n + s) (d + c) (b + a)
  where
  go : Nat → Nat → Nat → Nat → Nat → String
  go f v s c a = Earlier.after f (Earlier.after v (Earlier.after s (Earlier.after c (Earlier.after a (count p r f v s c a z)))))
count p r f v s c a z = primShowNat p & " " & primShowNat r & " " & primShowNat f & " " & primShowNat v & " " & primShowNat s & " " & primShowNat c & "+" & primShowNat a & " | " & shown z

none : String
none = "not a request\n"

respond : Char → (Taken → String) → Begun → String
respond _   _ (not-begun r) = "at the start " & named r & "\n"
respond _   _ not-checked   = "not checked\n"
respond 'a' _ (begun z)     = shown z
respond 'n' _ (begun z)     = count 0 0 0 0 0 0 0 z
respond 'r' f (begun z)     = f z
respond _   _ _             = none

called : Called → String
called (decided n s c)  = primShowNat n & " " & primShowNat s & " " & worked-shown c & "\n"
called (undecided c)    = "undecided " & worked-shown c & "\n"
called (too-large s c)  = "too large " & primShowNat s & " " & worked-shown c & "\n"

program : String → String
program line = by-words (words (primStringToList line))
  where
  one-call : List Nat → String
  one-call (k ∷ R ∷ F ∷ W ∷ r ∷ S ∷ M ∷ ws) = by (Before.code ws)
    where
    by : Maybe Code → String
    by (just p) = called (Run.exec counted all-known M (inputs (budget k R F) W r) S (worked 0 0) (p ∷ []) (vars 0 0))
    by nothing  = none
  one-call _ = none
  reading : Char → Char → List Nat → String
  reading task kind (t ∷ b ∷ c ∷ fuel ∷ start ∷ place ∷ k ∷ until ∷ commands ∷ R ∷ F ∷ W ∷ S ∷ M ∷ ws) = by (Before.code ws)
    where
    answer : Answerer
    answer = Earlier.responding kind t b c fuel start place k until
    by : Maybe Code → String
    by (just p) = respond task (λ z → Before.shown (resumed p answer z)) (from-zero M p answer 0 t b c fuel start (budget commands R F) W S)
    by nothing  = none
  reading _ _ _ = none
  numbers : (List Nat → String) → Maybe (List Nat) → String
  numbers f (just ns) = f ns
  numbers f nothing   = none
  how-many : List Nat → String
  how-many ns = primShowNat (size ns) & "\n"
  by-words : List (List Char) → String
  by-words (('e' ∷ []) ∷ ws)         = numbers one-call (all-numbers ws)
  by-words (('l' ∷ []) ∷ ws)         = numbers how-many (all-numbers ws)
  by-words ((task ∷ kind ∷ []) ∷ ws) = numbers (reading task kind) (all-numbers ws)
  by-words _                         = none
