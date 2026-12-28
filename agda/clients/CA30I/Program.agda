{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA30I, EXECUTABLE SUPPORT: what the compiled comparison prints for each line of its
-- input. The verified core doesn't import it. A request is a letter and then numbers:
--   k    at most q answers by the reader that hands one index down the plan
--   a    the same, but with an index made anew for each block, for its price and its conditions
--   i    the same by CA29C's reader: the price by the list, the conditions by an index made anew
--   l    the same by CA23G's landed reader: the list for both
--   e    the status, with the prices of `k`
--   f    the status by CA23G's reader
--   p    the price of each block that can be entered, with the draws that lead to it
--   n    steps along names by the definitions: to write the history, anew and handed down, the
--        questions at the splits, and the questions and writes inside the blocks
--   x    wrong on purpose: `k`, with the index of the first side of a split on both sides
-- The numbers are those of CA29C's program: q, the fuel, how many names are decided, each with its
-- name and 0 or 1, and the plan.
module CA30I.Program where

open import Kics.Base
open import Kics.Runtime using (ID ; Decisions ; Status ; exhausted ; cut)
open import CA11C.Compressed using (Trie ; at ; put)
open import CA12D.Program using (lines)
open import CA14C.Contract using (≤-or-more)
open import CA15A.Solve using (by-store)
open import CA14C.Program using (map)
open import CA15C.Finite using (size)
open import CA19B.Plan
import CA23G.Reader as List-read
open import CA23F.Program using (numbers ; _>>=_)
open import CA23G.Cursor using (firsts ; ask)
open import CA27D.Index using (indexed)
import CA29C.Program as CA29C
open import CA29C.Reader using (read-by)
open import CA30I.Cost
open import CA30I.Known
open import CA30I.Reader
open import Asking using (_&_)
open import Agda.Builtin.Char using (Char)
open import Agda.Builtin.String using (String ; primStringToList ; primShowNat)

------------------------------------------------------------------------
-- An index made anew for each block. The route is followed by the list, as in CA23G's reader.

anew : List (Branch String) → Decisions → List (Ready String)
anew []       δ = []
anew (β ∷ βs) δ = by (enter δ (route β))
  where
  by : Entry → List (Ready String)
  by nothing        = anew βs δ
  by (just (t , ε)) = ready t (start ε) (width β) (keys β) (guards β) (result β) ∷ anew βs δ

------------------------------------------------------------------------
-- Tries without types: both sides of a split get the index of the first one.

stale : Nat → Nat → Trie Bool → Plan String → List String → List String
stale f t T (block n ks gs g) xs = by (pass⁺ n (λ x → x) (retyped CA14C.Program.bit T) ks)
  where
  by : _ → List String
  by gk = paid (≤-or-more (t + snd gk) f)
    where
    paid : _ → List String
    paid (inl _) = map g (by-store n (fst gk ++ gs)) ++ xs
    paid (inr _) = xs
stale f t T (split i p q) xs = by (at T i)
  where
  by : Maybe Bool → List String
  by (just false) = stale f t T p xs
  by (just true)  = stale f t T q xs
  by nothing      = stale f (suc t) (put i false T) p (stale f (suc t) (put i false T) q xs)

------------------------------------------------------------------------
-- What is printed

all-of : List String → String
all-of []       = "\n"
all-of (s ∷ ss) = s & all-of ss

prices : List (Ready String) → String
prices []       = "\n"
prices (r ∷ rs) = primShowNat (Ready.draws r) & "+" & primShowNat (snd (told-and-priced (Ready.width r) (Ready.index r) (Ready.keys r))) & " " & prices rs

steps : Decisions → Plan String → String
steps δ p = primShowNat (rebuilding δ p) & " " & primShowNat (making δ + extending (known δ) p) & " " & primShowNat (splitting (known δ) p) & " " & primShowNat (inner δ p) & "\n"

served : Char → CA29C.Request → String
served 'k' (CA29C.request q f δ p) = all-of (read f δ p q)
served 'a' (CA29C.request q f δ p) = all-of (ask (shown f) (after f) q (seek f (anew (branches p) δ)))
served 'i' (CA29C.request q f δ p) = all-of (read-by indexed f δ p q)
served 'l' (CA29C.request q f δ p) = all-of (List-read.read f δ p q)
served 'e' (CA29C.request q f δ p) = CA29C.status-shown (ends f δ p)
served 'f' (CA29C.request q f δ p) = CA29C.status-shown (List-read.ends f δ p)
served 'p' (CA29C.request q f δ p) = prices (blocks f δ p)
served 'n' (CA29C.request q f δ p) = steps δ p
served 'x' (CA29C.request q f δ p) = all-of (firsts q (stale f 0 (known δ) p []))
served _   _                       = "not a request\n"

line : List Char → String
line []       = ""
line (e ∷ cs) = answer (numbers (suc (size cs)) cs >>= CA29C.whole)
  where
  answer : Maybe CA29C.Request → String
  answer (just r) = served e r
  answer nothing  = "not a request\n"

program : String → String
program input = go (lines (primStringToList input))
  where
  go : List (List Char) → String
  go []       = ""
  go (l ∷ ls) = line l & go ls
