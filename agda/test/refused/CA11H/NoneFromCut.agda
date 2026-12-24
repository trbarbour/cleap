{-# OPTIONS --safe --cubical-compatible #-}

-- With no fuel nothing is returned either way. Only the search that ended shows that nothing pays: 5 is too much, and 0 isn't.
-- expect: UnequalTerms
-- because: ⊤ !=< ⊥
module CA11H.NoneFromCut where

open import Kics.Base
open import Kics.Runtime using (outcome; exhausted; cut)
open import CA10J.Searches
open import CA11H.Workload
open import CA11H.Exact using (Pays)
open import CA11H.Engines

ended : searchBy trie waiting 2 (tree tied 5 1 1) ≡ outcome [] exhausted
ended = refl
unfinished : searchBy trie waiting 0 (tree tied 0 1 1) ≡ outcome [] cut
unfinished = refl

accepted : (x y : Nat) → Pays 5 1 1 x y → ⊥
accepted = none-pays 5 1 1 (served trie waiting tied 5 1 1 2) tt λ _ ()

refused : (x y : Nat) → Pays 0 1 1 x y → ⊥
refused = none-pays 0 1 1 (served trie waiting tied 0 1 1 0) tt λ _ ()
