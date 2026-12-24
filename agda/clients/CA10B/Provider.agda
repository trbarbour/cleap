{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA10B, the part that runs: a depth-first search that visits the right child
-- before the left one at every open choice, and lists the answers in that order. It
-- is a recursion of its own over the runtime's trees. `false` still names the left
-- child, each child inherits its own extension of the decisions, and fuel still
-- bounds the open choices on one path. No proof is imported or stated here.
module CA10B.Provider where

open import Kics.Base
open import Kics.Runtime using (ID; Decisions; decided; Tree; ret; choice; fail; Outcome; outcome; join; exhausted; cut)

searchᴿ  : {A : Set} → Nat → Decisions → Tree A → Outcome A
searchCᴿ : {A : Set} → Maybe Bool → Nat → Decisions → ID → Tree A → Tree A → Outcome A
searchᴿ n δ (ret v)        = outcome (v ∷ []) exhausted
searchᴿ n δ (choice i l r) = searchCᴿ (decided i δ) n δ i l r
searchᴿ n δ fail           = outcome [] exhausted
searchCᴿ (just false) n       δ i l r = searchᴿ n δ l
searchCᴿ (just true)  n       δ i l r = searchᴿ n δ r
searchCᴿ nothing      zero    δ i l r = outcome [] cut
searchCᴿ nothing      (suc n) δ i l r =
  join (searchᴿ n ((i , true) ∷ δ) r) (searchᴿ n ((i , false) ∷ δ) l)
