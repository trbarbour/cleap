{-# OPTIONS --safe --cubical-compatible #-}

-- Saved searches, the text of a place:
--
--   format . counting-version . print . inputs of the query ... first limit . transitions . check number .
--
-- as decimal numbers, each with a point after it (CA22B.Text). The caller names the program
-- and the query that it wants to go on with, and the text never chooses what is run.
-- `admit` writes the text that the caller's query has at the place, and compares. Only if they are the same
-- symbol by symbol is the place admitted. So the reasons for a refusal (`why`) are for
-- people, and nothing that is admitted depends on them.
--
-- No tree and no search is an argument here. So a refusal comes before any search.
module Saved.Header where

open import Kics.Base
open import Agda.Builtin.Nat using (_==_)
open import CA11J.RoundsCounted using (counting-version)
open import CA22B.Text using (Symbol; read; write; same)
open import Saved.Check using (run; closed)

-- What a text belongs to: the print of a program (Saved.Print), and the numbers of one of
-- its queries.
record Owner : Set where
  constructor owner
  field
    program : Nat
    inputs  : List Nat
open Owner public

-- Of this text. Raise it if anything about the text changes, also the check number.
format : Nat
format = 1

belongs-to : Owner → List Nat
belongs-to o = format ∷ counting-version ∷ program o ∷ inputs o

save : Owner → (first transitions : Nat) → List Symbol
save o first T = closed (write (belongs-to o ++ first ∷ T ∷ []))

------------------------------------------------------------------------
-- Refusals

data Refusal : Set where
  too-long       : Refusal     -- more symbols than the caller reads
  malformed      : Refusal     -- not such a text, or another spelling of one
  other-format   : Refusal     -- of another version of this text
  damaged        : Refusal     -- the check number is wrong
  other-counting : Refusal     -- transitions were counted, or came, in another way
  other-program  : Refusal     -- the program, or the numbers of its queries, changed
  other-query    : Refusal
  other-first    : Refusal     -- the caller insists on another first limit

-- Whether the caller takes the first limit from the text, or insists on one.
data First : Set where
  as-stored : First
  exactly   : Nat → First

data Admitted : Set where
  refused  : Refusal → Admitted
  admitted : (first transitions : Nat) → Admitted

-- At most so many symbols. It looks at one more, and no further.
within : Nat → List Symbol → Bool
within limit       []       = true
within zero        (_ ∷ _)  = false
within (suc limit) (_ ∷ cs) = within limit cs

begins-with : List Nat → List Nat → Bool
begins-with []       ns       = true
begins-with (m ∷ ms) []       = false
begins-with (m ∷ ms) (n ∷ ns) = (m == n) && begins-with ms ns

-- The numbers after as many as the first list has.
after : List Nat → List Nat → List Nat
after []       ns       = ns
after (_ ∷ ms) []       = []
after (_ ∷ ms) (_ ∷ ns) = after ms ns

-- The first of these that is true.
why : Owner → List Symbol → List Nat → Refusal
why o text ns = if-not (same (write ns) text) malformed (named ns)
  where
  if-not : Bool → Refusal → Refusal → Refusal
  if-not true  _ r = r
  if-not false r _ = r
  named : List Nat → Refusal
  named (f ∷ v ∷ p ∷ is) = if-not (f == format) other-format (if-not (run 0 text == 1) damaged (if-not (v == counting-version) other-counting
    (if-not (p == program o) other-program (if-not (begins-with (inputs o) is) other-query malformed))))
  named (f ∷ _)          = if-not (f == format) other-format malformed
  named []               = malformed

limited : First → (first transitions : Nat) → Admitted
limited as-stored   f T = admitted f T
limited (exactly g) f T = by (g == f)
  where
  by : Bool → Admitted
  by true  = admitted f T
  by false = refused other-first

-- With the numbers of the text, and those of them after the query's.
compared : First → Owner → List Symbol → (ns rest : List Nat) → Admitted
compared w o text ns (f ∷ T ∷ _ ∷ []) = by (same (save o f T) text)
  where
  by : Bool → Admitted
  by true  = limited w f T
  by false = refused (why o text ns)
compared w o text ns _                = refused (why o text ns)

admit : (limit : Nat) → First → Owner → List Symbol → Admitted
admit limit w o text = by (within limit text)
  where
  by : Bool → Admitted
  by false = refused too-long
  by true  = compared w o text (read text) (after (belongs-to o) (read text))
