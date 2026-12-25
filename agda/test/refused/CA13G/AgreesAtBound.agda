{-# OPTIONS --safe --cubical-compatible #-}

-- An answer that ended at the bound doesn't show the end of the list, so the law of the eager traversal isn't for it.
-- expect: UnequalTerms
-- because: when checking that the expression tt has type Ended 1
module CA13G.AgreesAtBound where

open import Kics.Base
open import Kics.Runtime
open import CA13G.Source
open import CA13G.Same using (_⊢_≋_)
open import CA13G.Observe
open import CA13G.Correspond
open import CA13G.Eager
open import CA13G.Cases

control : [] ⊢ (eager (prefix-of 2) (listᴸ [] openTail) , 0 and stop) ≋ (prefixᴸ 2 (listᴸ [] openTail) , 0 and stop)
control = prefix-agrees 2 (listᴸ [] openTail) (0 and stop) tt []

wrong : [] ⊢ (eager (prefix-of 1) (listᴸ [] openTail) , 0 and tt) ≋ (prefixᴸ 1 (listᴸ [] openTail) , 0 and tt)
wrong = prefix-agrees 1 (listᴸ [] openTail) (0 and tt) tt []
