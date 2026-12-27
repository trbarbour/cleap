{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA26A, the query. `descend n a` is `a` after each of `n` choices, and 0 if all of them
-- go the other way. The query draws `x` first, and its sum reads `y` first. All that
-- `unquoteDecl` introduces is generated.
module CA26A.Queries where

open import Kics.Base
open import Kics.Source
open import Kics.Runtime hiding (run)
open import Kics.Examples
open import Link.Certify
open import Meaning.Demand hiding (join)
open import CA11H.Workload using (minus; settled)
open import CA19F.Package
open import CA19F.HandOver
open import CA20F.Queries using (R-carried)

descend : Nat → Nat → Nat
descend zero    a = 0
descend (suc n) a = a ⁇ descend n a

none-or : Nat → Nat
none-or a = 0 ⁇ a

behind : Nat → Nat → Nat → Pair
behind t n a = bind x ⇐ descend n a inn (bind y ⇐ none-or a inn settled (minus t (y + (y + x))) (pair x y))

unquoteDecl descendᴸ descendᴱ R-descend = certify R-carried (quote descend) descendᴸ descendᴱ R-descend
unquoteDecl none-orᴸ none-orᴱ R-none-or = certify R-descend (quote none-or) none-orᴸ none-orᴱ R-none-or
unquoteDecl behindᴸ behindᴱ R-behind = certify R-none-or (quote behind) behindᴸ behindᴱ R-behind

unquoteDecl behind-offer = hand-over R-behind (quote behind) behind-offer
