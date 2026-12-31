{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA36O, EXECUTABLE SUPPORT: what is printed for one line of the input. A line is
--
--   e <commands> <rows> <refusals> <work> <refused> <steps> <program>      one call of the program
--   a<kind> <t> <b> <c> <fuel> <start> <at> <k> <until> <commands> <rows> <refusals> <work> <steps> <program>
--                          the transcript, where <kind> is how CA35O.Program's pages are made, wrong ones included
--   n ...                  the same, and only the sums are printed
--   r ...                  the transcript of CA35O's reader, going on where the steps ran out with a policy that
--                          has 100,000 of them for each call
--
-- A program is a list of numbers. A block is its statements and a 0. A statement is 1 variable a operation b,
-- 2 a, 3 a b block block, or 4 a b block. An atom is 0 number, 1 input or 2 variable.
module CA36O.Program where

open import Kics.Base
open import Asking using (_&_)
open import CA13D.General using (size)
open import CA22M.Program using (words)
open import CA31O.Program using (all-numbers)
open import CA31O.Sequence using (So-far)
open import CA33O.Adaptive using (Answerer)
open import CA33O.Program using (named ; rows-shown)
open import CA34O.Budgeted using (Budget ; budget)
open import CA35O.Metered as Before using (no-more-rows)
import CA35O.Program as Earlier
open import CA36O.Language renaming (Program to Code)
open import CA36O.Stepped
open import Agda.Builtin.Char using (Char)
open import Agda.Builtin.String using (String ; primStringToList ; primShowNat)

------------------------------------------------------------------------
-- Reading a program

-- What was read, and what comes behind it
Read : Set → Set
Read A = Maybe (A × List Nat)

atom : List Nat → Read Atom
atom (0 ∷ n ∷ ws) = just (num n , ws)
atom (1 ∷ 0 ∷ ws) = just (inp the-commands , ws)
atom (1 ∷ 1 ∷ ws) = just (inp the-rows , ws)
atom (1 ∷ 2 ∷ ws) = just (inp the-refusals , ws)
atom (1 ∷ 3 ∷ ws) = just (inp the-work , ws)
atom (1 ∷ 4 ∷ ws) = just (inp the-refused , ws)
atom (2 ∷ 0 ∷ ws) = just (var x , ws)
atom (2 ∷ 1 ∷ ws) = just (var y , ws)
atom _            = nothing

variable-of : Nat → Maybe Var
variable-of 0 = just x
variable-of 1 = just y
variable-of _ = nothing

operation : Nat → Maybe Op
operation 0 = just plus
operation 1 = just minus
operation _ = nothing

_>>=ᵐ_ : {A B : Set} → Maybe A → (A → Maybe B) → Maybe B
just a  >>=ᵐ f = f a
nothing >>=ᵐ f = nothing

-- No block has more statements in it than there are numbers.
block : (at-most : Nat) → List Nat → Read Code
statement : (at-most : Nat) → List Nat → Read Statement
block zero    _        = nothing
block (suc m) []       = nothing
block (suc m) (0 ∷ ws) = just ([] , ws)
block (suc m) ws       = statement m ws >>=ᵐ λ (s , ws) → block m ws >>=ᵐ λ (p , ws) → just (s ∷ p , ws)
statement zero    _            = nothing
statement (suc m) (1 ∷ v ∷ ws) = variable-of v >>=ᵐ λ v → atom ws >>=ᵐ λ { (a , o ∷ ws) → operation o >>=ᵐ λ o → atom ws >>=ᵐ λ (b , ws) → just ((v ≔ a [ o ] b) , ws)
                                                                          ; (a , [])     → nothing }
statement (suc m) (2 ∷ ws)     = atom ws >>=ᵐ λ (a , ws) → just (give a , ws)
statement (suc m) (3 ∷ ws)     = atom ws >>=ᵐ λ (a , ws) → atom ws >>=ᵐ λ (b , ws) → block m ws >>=ᵐ λ (p , ws) → block m ws >>=ᵐ λ (q , ws) → just ((when a < b then p else q) , ws)
statement (suc m) (4 ∷ ws)     = atom ws >>=ᵐ λ (a , ws) → atom ws >>=ᵐ λ (b , ws) → block m ws >>=ᵐ λ (p , ws) → just ((while a < b do′ p) , ws)
statement (suc m) _            = nothing

code : List Nat → Maybe Code
code ws = block (2 + (length-of ws + length-of ws)) ws >>=ᵐ λ { (p , [])    → just p
                                                ; (_ , _ ∷ _) → nothing }
  where
  length-of : List Nat → Nat
  length-of []       = 0
  length-of (_ ∷ ws) = suc (length-of ws)

------------------------------------------------------------------------
-- Printing

taken : Took → String
taken (took n c) = primShowNat n & "/" & primShowNat c

last-call : Maybe Took → String
last-call (just u) = taken u & " "
last-call nothing  = "- "

undecided-shown : So-far → Budget → (work : Nat) → String
undecided-shown s b w = "undecided " & Earlier.ending no-more-rows s b w

shown : Taken → String
shown (vs for n after u then z)          = primShowNat n & ":" & rows-shown vs & taken u & "; " & shown z
shown (r to n looks v after u again z)   = primShowNat n & " " & named r & " " & primShowNat v & "; " & taken u & "; " & shown z
shown (stops why s b w _ u S)            = last-call u & primShowNat S & " " & Earlier.ending why s b w
shown (undecided-after u at s b w _)     = taken u & " 0 " & undecided-shown s b w

count : (pages rows refusals looks steps compared : Nat) → Taken → String
count p r f v s c (vs for _ after took n d then z) = go (suc p) (size vs + r) (n + s) (d + c)
  where
  go : Nat → Nat → Nat → Nat → String
  go p r s c = Earlier.after p (Earlier.after r (Earlier.after s (Earlier.after c (count p r f v s c z))))
count p r f v s c (_ to _ looks w after took n d again z) = go (suc f) (w + v) (n + s) (d + c)
  where
  go : Nat → Nat → Nat → Nat → String
  go f v s c = Earlier.after f (Earlier.after v (Earlier.after s (Earlier.after c (count p r f v s c z))))
count p r f v s c z = primShowNat p & " " & primShowNat r & " " & primShowNat f & " " & primShowNat v & " " & primShowNat s & " " & primShowNat c & " | " & shown z

none : String
none = "not a request\n"

respond : Char → (Taken → Before.Taken) → Begun → String
respond _   _ (not-begun r) = "at the start " & named r & "\n"
respond _   _ not-checked   = "not checked\n"
respond 'a' _ (begun z)     = shown z
respond 'n' _ (begun z)     = count 0 0 0 0 0 0 z
respond 'r' f (begun z)     = Earlier.shown (f z)
respond _   _ _             = none

called : Called → String
called (decided n s c) = primShowNat n & " " & primShowNat s & " " & primShowNat c & "\n"
called (undecided c)   = "undecided " & primShowNat c & "\n"

program : String → String
program line = by-words (words (primStringToList line))
  where
  one-call : List Nat → String
  one-call (k ∷ R ∷ F ∷ W ∷ r ∷ S ∷ ws) = by (code ws)
    where
    by : Maybe Code → String
    by (just p) = called (exec (inputs (budget k R F) W r) S 0 (p ∷ []) (vars 0 0))
    by nothing  = none
  one-call _ = none
  reading : Char → Char → List Nat → String
  reading task kind (t ∷ b ∷ c ∷ fuel ∷ start ∷ place ∷ k ∷ until ∷ commands ∷ R ∷ F ∷ W ∷ S ∷ ws) = by (code ws)
    where
    answer : Answerer
    answer = Earlier.responding kind t b c fuel start place k until
    by : Maybe Code → String
    by (just p) = respond task (resumed (λ b w l → grant-of (call p b w l 100000)) answer) (from-zero p answer 0 t b c fuel start (budget commands R F) W S)
    by nothing  = none
  reading _ _ _ = none
  numbers : (List Nat → String) → Maybe (List Nat) → String
  numbers f (just ns) = f ns
  numbers f nothing   = none
  by-words : List (List Char) → String
  by-words (('e' ∷ []) ∷ ws)         = numbers one-call (all-numbers ws)
  by-words ((task ∷ kind ∷ []) ∷ ws) = numbers (reading task kind) (all-numbers ws)
  by-words _                         = none
