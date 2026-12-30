{-# OPTIONS --safe --cubical-compatible #-}

-- The second process showed the row 0,1 and gave a new text. The third one gets the text of the first
-- process, and would show 0,1 again. A `Kept` only goes on from its last text.
-- `CA36J.Controls.history` is the neighbour that is accepted.
-- expect: UnequalTerms
-- because: when checking that the expression two has type
module CA36J.OlderText where

open import Kics.Base
open import CA11J.Rounds using (Request; _answers-within_)
open import CA11J.RoundsStores using (list)
open import CA22M.Client using (Shown)
open import CA35I.Bundles
open import CA36J.Stops
open import CA36J.Controls using (at)
open import Saved.Header using (within)
open import CA35I.Whole using (last-number; text-in)
open import Kics.Runtime using (_≤_)

again : {rs : List Request} {os : List (Shown (Nat × Nat))} (two : Kept bundles (bundle 1 4 1) 0 rs os (at 20)) → within 90 (at 10) ≡ true → last-number 0 os ≤ 20
      → text-in (went-on bundles (bundle 1 4 1) 0 list 90 (at 10) (20 ∷ []) (9 answers-within 99 ∷ [])) ≡ just (at 40)
      → Kept bundles (bundle 1 4 1) 0 (rs ++ 9 answers-within 99 ∷ []) (os ++ _) (at 40)
again two s p e = and-again {text = at 10} two list 90 (20 ∷ []) (9 answers-within 99 ∷ []) s p e
