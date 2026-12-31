{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA36I, the other way: the display counts for the print of the program (Saved.Print). Then
-- texts have no envelope, and a program that writes rows with other code refuses the old ones.
--
-- `drawn` puts the display beside the tree. The print follows all code that is named, so it covers
-- both. And the type of the print has both, so a client can't write rows with another display
-- than the one that counted (test/refused/CA36I/OtherDisplay.agda).
--
-- `drawn` has to give the display back. A function that only names it, such as d t q ↦ t q, is for
-- Agda the same function for all displays, and then the type of its print allows any of them.
--
-- NOT PROVED: that two displays have two prints. The print is a number for the code. So it also
-- tells two codes apart that write the same (`CA36I.Controls.bound-refuses`).
module CA36I.Bound where

open import Kics.Base
open import Kics.Runtime using (Tree)
open import Saved.Opening using (Queries)
open import Saved.Print using (Print; taken; number-of-print; print-it)
open import CA35I.Bundles using (Bundle; numbers-of; bundle-of; there-and-back; tree-of)
open import CA36I.Layouts
open import CA36I.Envelope using (Row-queries)

drawn : {Query : Set} → (Row → List Sign) → (Query → Tree Row) → Query → Tree Row × (Row → List Sign)
drawn display tree q = tree q , display

-- As the print of the queries. It is the number for more code than `Queries` asks for.
for-tree : {Query : Set} {numbers : Query → List Nat} {display : Row → List Sign} {tree : Query → Tree Row} → Print numbers (drawn display tree) → Print numbers tree
for-tree p = taken (number-of-print p)

record Bound-queries : Set₁ where
  field
    Query   : Set
    numbers : Query → List Nat
    query   : List Nat → Maybe Query
    back    : (q : Query) → query (numbers q) ≡ just q
    tree    : Query → Tree Row
    display : Row → List Sign
    print   : Print numbers (drawn display tree)

bound-queries : Bound-queries → Queries
bound-queries B = record { Query = Query ; Answer = Row ; numbers = numbers ; query = query ; back = back ; tree = tree ; print = for-tree print }
  where open Bound-queries B

------------------------------------------------------------------------
-- The bundle queries, with the sum first

bound : Bound-queries
bound = record { Query = Bundle ; numbers = numbers-of ; query = bundle-of ; back = there-and-back ; tree = tree-of ; display = row-as (sum-first in-notation bare) ; print = print-it }
