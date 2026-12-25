{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA19H, a query outside the rule, GENERATED here by the study's own command. It pays
-- as `change` does, but it rejects a number of ones before it draws the twos, if the twos
-- can't make up the rest.
module CA19H.Early where

open import Kics.Base
open import Kics.Source
open import Kics.Runtime
open import Kics.Examples
open import Link.Certify
open import Search.Programs using (numᴸ)
open import CA11H.Workload using (minus; settled; coin-links)

-- `p`, once the number is known. A failure of the number comes first.
after : Nat → Pair → Pair
after zero    p = p
after (suc _) p = p

early : Nat → Nat → Nat → Pair
early t b c = bind x ⇐ upTo b inn after (minus (c + c) (minus t x)) (bind y ⇐ upTo c inn settled (minus t (x + (y + y))) (pair x y))

unquoteDecl afterᴸ afterᴱ R-after = certify coin-links (quote after) afterᴸ afterᴱ R-after
unquoteDecl earlyᴸ earlyᴱ R-early = certify R-after (quote early) earlyᴸ earlyᴱ R-early

tree-of : (t b c : Nat) → Tree (Nat × Nat)
tree-of t b c = observePair (earlyᴸ (left []) (numᴸ t) (numᴸ b) (numᴸ c))

outcome-of : (t b c m : Nat) → Outcome (Nat × Nat)
outcome-of t b c m = search m [] (tree-of t b c)
