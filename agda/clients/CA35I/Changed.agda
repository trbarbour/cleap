{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA35I, a program that was changed in one place: y is at most b, and no longer at most x.
-- Its queries have the same numbers as those of CA35I.Bundles, and it has rows that `bundle`
-- doesn't have. Only the print keeps the texts of the two apart (CA35I.Controls.another-program).
module CA35I.Changed where

open import Kics.Base
open import Kics.Source
open import Kics.Runtime using (Tree; left)
open import Kics.Examples
open import Kics.Types using (observePair)
open import Link.Certify
open import Search.Programs using (numᴸ)
open import CA11H.Workload using (minus; settled)
open import CA19F.Queries using (R-bundle)
open import Saved.Opening using (Queries)
open import Saved.Print using (print-it)
open import CA35I.Bundles using (Bundle; bundle; numbers-of; bundle-of; there-and-back)

free-y : Nat → Nat → Nat → Pair
free-y b t c = bind x ⇐ upTo b inn (bind y ⇐ fresh (upTo b) inn (bind z ⇐ upTo c inn
  settled (minus t ((x + suc (y + y)) + (z + (z + z)))) (pair (x + y) z)))

unquoteDecl free-yᴸ free-yᴱ R-free-y = certify R-bundle (quote free-y) free-yᴸ free-yᴱ R-free-y

changed-tree : Bundle → Tree (Nat × Nat)
changed-tree (bundle b t c) = observePair (free-yᴸ (left []) (numᴸ b) (numᴸ t) (numᴸ c))

changed : Queries
changed = record { Query = Bundle ; Answer = Nat × Nat ; numbers = numbers-of ; query = bundle-of ; back = there-and-back ; tree = changed-tree ; print = print-it }
