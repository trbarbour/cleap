{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA23A, for comparison only: a client that discards its session after every page, and
-- counts by a rule that is given. With the right rule it is CA23A.Paging with the policy
-- `always`. Two rules here are wrong on purpose.
module CA23A.Compared where

open import Kics.Base
open import Kics.Runtime using (Tree)
open import CA11J.Rounds using (Request; _answers-within_)
open import CA11J.RoundsStores using (Keeping; SessionIn; by-rounds-in; state-in)
open import CA21A.Counting using (ReplyIn; reply-in; more-counted-in)
open import CA23A.Paging using (Page; page; whole)

private variable
  A S : Set

-- From the number so far, the transitions of the page, its quota, and what the replay made.
Rule : Set
Rule = (number new quota again : Nat) → Nat

right-rule adds-quota adds-replay : Rule
right-rule  T n q m = T + n
adds-quota  T n q m = T + q
adds-replay T n q m = T + (m + n)

module _ (count : Rule) (build : S → Tree A) (first : Nat) (s : S) (h : Keeping) where

  counting  : (T : Nat) → List Request → List (Page A)
  replayed  : (T : Nat) → Request → List Request → ReplyIn h A → List (Page A)
  delivered : (T quota again : Nat) → List Request → ReplyIn h A → List (Page A)
  counting T []       = []
  counting T (r ∷ rs) = replayed T r rs (more-counted-in h (whole T) (by-rounds-in h first (build s)))
  replayed T r@(_ answers-within q) rs (reply-in _ x m) = delivered T q m rs (more-counted-in h r x)
  delivered T q m rs (reply-in vs x n) = page vs (count T n q m) (state-in h x) m ∷ counting (count T n q m) rs
