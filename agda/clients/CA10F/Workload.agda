{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA10F, the part that runs: a workload in which a drawn number is used twice,
-- once as an answer and once as the bound of a second draw. Everything introduced by
-- `unquoteDecl` is GENERATED here by the study's own command, from the declarations
-- above it, on top of the shared registry `links`, which isn't changed. No proof is
-- imported. A store other than that of Kics.Runtime takes `tree` as it is.
module CA10F.Workload where

open import Kics.Base
open import Kics.Source
open import Kics.Runtime
open import Kics.Examples
open import Link.Certify
open import Link.Read using (Lifted; observe)
open import Meaning.Demand using (Ty; nat; _⊗_; Val)
open import Search.Programs using (numᴸ)

------------------------------------------------------------------------
-- Source

-- `x` is drawn once: every pair has its second field at most its first.
triangle : Nat → Pair
triangle n = bind x ⇐ upTo n inn pair x (upTo x)

-- The bound of the second field is a draw of its own.
loose : Nat → Pair
loose n = pair (upTo n) (upTo (fresh (upTo n)))

-- What is left of `triangle` when only one field is asked for.
firstOnly secondOnly : Nat → Nat
firstOnly  n = bind x ⇐ upTo n inn x
secondOnly n = bind x ⇐ upTo n inn upTo x

------------------------------------------------------------------------
-- Generated programs, source terms and registry entries

unquoteDecl triangleᴸ triangleᴱ R-triangle = certify links (quote triangle) triangleᴸ triangleᴱ R-triangle
unquoteDecl looseᴸ looseᴱ R-loose = certify R-triangle (quote loose) looseᴸ looseᴱ R-loose
unquoteDecl firstOnlyᴸ firstOnlyᴱ R-firstOnly = certify R-loose (quote firstOnly) firstOnlyᴸ firstOnlyᴱ R-firstOnly
unquoteDecl secondOnlyᴸ secondOnlyᴱ R-secondOnly = certify R-firstOnly (quote secondOnly) secondOnlyᴸ secondOnlyᴱ R-secondOnly

local-links : Registry
local-links = R-secondOnly

------------------------------------------------------------------------
-- Lazy projections, HANDWRITTEN, since the source language has none: the other
-- field is dropped before anything looks at it. A choice or a failure that stands
-- where the pair should be is kept.

firstᴸ secondᴸ : Pairᴸ → Natᴸ
firstᴸ (pairᴸ a b)     = a
firstᴸ (choiceᴾ i l r) = choiceᴺ i (firstᴸ l) (firstᴸ r)
firstᴸ failᴾ           = failᴺ
secondᴸ (pairᴸ a b)     = b
secondᴸ (choiceᴾ i l r) = choiceᴺ i (secondᴸ l) (secondᴸ r)
secondᴸ failᴾ           = failᴺ

------------------------------------------------------------------------
-- The family, at a number that arrives at run time

data Family : Set where
  full        : Family     -- `triangle n`, both fields
  lazy-first  : Family     -- the first field of the SAME generated program
  lazy-second : Family     -- its second field
  independent : Family     -- `loose n`, both fields
  chain       : Family     -- `upTo n`, for calibration

type : Family → Ty
type full        = nat ⊗ nat
type lazy-first  = nat
type lazy-second = nat
type independent = nat ⊗ nat
type chain       = nat

-- A call has its callee at the left, as the generator does it (Link.Places). This
-- composition and `numᴸ` are the only parts of a program written by hand.
program : (f : Family) → Nat → Supply → Lifted (type f)
program full        n s = triangleᴸ (left s) (numᴸ n)
program lazy-first  n s = firstᴸ (triangleᴸ (left s) (numᴸ n))
program lazy-second n s = secondᴸ (triangleᴸ (left s) (numᴸ n))
program independent n s = looseᴸ (left s) (numᴸ n)
program chain       n s = upToᴸ (left s) (numᴸ n)

tree : (f : Family) (n : Nat) → Tree (Val (type f))
tree f n = observe (type f) (program f n [])

result : (f : Family) (n fuel : Nat) → Outcome (Val (type f))
result f n fuel = search fuel [] (tree f n)

-- The other way to one field: every PAIR is completed, and then the second field is
-- dropped. This is another tree, with other fuel and other multiplicities.
mapped-first : (n : Nat) → Tree Nat
mapped-first n = mapᵀ fst (tree full n)

mapped-result : (n fuel : Nat) → Outcome Nat
mapped-result n fuel = search fuel [] (mapped-first n)
