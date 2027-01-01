{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA37M, EXECUTABLE SUPPORT: the ends that fit what was seen, as a compiled client. A line of its input is
--
--   e <first> <seen> <up to>                    can the search end so many transitions behind what was seen, one digit
--                                               for each number from 0 to that one; then whether it can be over here,
--                                               the first later end, and how many places were reached
--   p <first> <seen>                            only the last three
--   c <first> <earlier> <bs> <answers> <transitions> ...        the credit for these pages, or none
--   s <first> <earlier> <bs> e <end> <answers> <transitions> ...  the same with the end that many behind bs
--   t <first> <transitions> <tree>              the search of a tree: its replies, a digit for each, and its status
--
-- What was seen is a word of 0 and 1 behind a t, as in CA35M.Program. A tree is a word: r is an answer, f a failure,
-- and a digit d is a choice with this name and its two sides behind it.
module CA37M.Program where

open import Kics.Base
open import Kics.Runtime using (Tree ; ret ; choice ; fail ; ID ; Status ; cut ; exhausted)
open import Asking using (number ; _&_)
open import CA11F.Machine using (length)
open import CA11J.Rounds using (Request ; Session ; by-rounds ; state-of)
open import CA19J.Runs using (stepped)
open import CA22M.Program using (only ; words)
import CA34M.Program as Numbers
open import CA35M.Program using (trace-of ; requests)
open import CA35M.Traces using (Trace ; some)
open import CA37M.Places
open import Saved.Program using (none)
open import Agda.Builtin.Char using (Char ; primCharToNat)
open import Agda.Builtin.Nat using (_-_)
open import Agda.Builtin.String using (String ; primStringToList ; primShowNat)

digit : Bool → String
digit true  = "1"
digit false = "0"

digits : List Bool → String
digits []       = ""
digits (b ∷ bs) = digit b & digits bs

------------------------------------------------------------------------
-- The ends

up-to : (first : Nat) → Trace → (n k : Nat) → String
up-to first bs zero    k = digit (can-end first bs k)
up-to first bs (suc n) k = digit (can-end first bs k) & up-to first bs n (suc k)

left : Ends-left → String
left (ends h nothing)  = digit h & " never "
left (ends h (just m)) = digit h & " " & primShowNat m & " "

what-is-left : (first : Nat) → Trace → String
what-is-left first []       = "nothing seen\n"
what-is-left first (b ∷ bs) = by (reached first b bs)
  where
  by : List Places → String
  by Ps = left (summed Ps) & primShowNat (length Ps) & "\n"

credited : Maybe Nat → String
credited (just c) = primShowNat c & "\n"
credited nothing  = "no such search\n"

------------------------------------------------------------------------
-- The search of a tree

name : Nat → ID
name zero    = []
name (suc n) = false ∷ name n

-- With enough fuel for each letter
tree-of : Nat → List Char → Maybe (Tree Nat × List Char)
tree-of zero    cs         = nothing
tree-of (suc n) []         = nothing
tree-of (suc n) ('r' ∷ cs) = just (ret 0 , cs)
tree-of (suc n) ('f' ∷ cs) = just (fail , cs)
tree-of (suc n) (c ∷ cs)   = left-of (tree-of n cs)
  where
  right-of : Tree Nat → Maybe (Tree Nat × List Char) → Maybe (Tree Nat × List Char)
  right-of l (just (r , cs)) = just (choice (name (primCharToNat c - 48)) l r , cs)
  right-of l nothing         = nothing
  left-of : Maybe (Tree Nat × List Char) → Maybe (Tree Nat × List Char)
  left-of (just (l , cs)) = right-of l (tree-of n cs)
  left-of nothing         = nothing

replies : Nat → Session Nat → String
replies-on : Nat → List Nat × Session Nat → String
replies zero    s = ended (state-of s)
  where
  ended : Status → String
  ended exhausted = " exhausted\n"
  ended cut       = " cut\n"
replies (suc n) s = by (state-of s)
  where
  by : Status → String
  by exhausted = " exhausted\n"
  by cut       = replies-on n (stepped 1 s)
replies-on n (vs , s) = digit (some vs) & replies n s

------------------------------------------------------------------------

asked : Maybe Nat → Maybe Trace → (Nat → Trace → String) → String
asked (just first) (just bs) f = f first bs
asked _            _         f = none

with-pages : Maybe (List Nat) → (List Request → String) → String
with-pages (just ns) f = by (requests ns)
  where
  by : Maybe (List Request) → String
  by (just rs) = f rs
  by nothing   = none
with-pages nothing f = none

with-number : Maybe Nat → (Nat → String) → String
with-number (just n) f = f n
with-number nothing  f = none

perform : List (List Char) → String
perform (('e' ∷ []) ∷ first ∷ bs ∷ n ∷ []) = asked (only (number first)) (trace-of bs) λ first bs → with-number (only (number n)) λ n → up-to first bs n 0 & " " & what-is-left first bs
perform (('p' ∷ []) ∷ first ∷ bs ∷ [])     = asked (only (number first)) (trace-of bs) what-is-left
perform (('s' ∷ []) ∷ first ∷ as ∷ bs ∷ ('e' ∷ []) ∷ r ∷ ws) = asked (only (number first)) (trace-of as) λ first as → asked (just first) (trace-of bs) λ first bs → with-number (only (number r)) λ r →
  with-pages (Numbers.all-numbers ws) λ rs → credited (credit-to first (length as) as bs r rs)
perform (('c' ∷ []) ∷ first ∷ as ∷ bs ∷ ws) = asked (only (number first)) (trace-of as) λ first as → asked (just first) (trace-of bs) λ first bs → with-pages (Numbers.all-numbers ws) λ rs → credited (credit first (length as) as bs rs)
perform (('t' ∷ []) ∷ first ∷ n ∷ t ∷ [])  = with-number (only (number first)) λ first → with-number (only (number n)) λ n → by first n (tree-of (length t) t)
  where
  by : Nat → Nat → Maybe (Tree Nat × List Char) → String
  by first n (just (t , [])) = replies n (by-rounds first t)
  by first n _               = none
perform _ = none

program : String → String
program input = perform (words (primStringToList input))
