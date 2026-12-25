{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA19K: what the compiled client reports is what CA18F's relation speaks of. For
-- every tree, first limit, growth and list of requests, the compressed search and the one
-- with lists give the same reports, whatever is reported of a reply. The control that asks
-- twice gives them too, so only counting its work can tell it apart.
module CA19K.Right where

open import Kics.Base
open import Kics.Bag using (cong; trans; sym)
open import Kics.Runtime using (Tree)
open import CA17A.Sorting using (map)
import CA17B.Asked as BA
open import CA18F.Machine using (opening-search)
open import CA18F.Replies
open import CA18F.Same using (tries; lists; from-root)
open import CA19K.Client

module _ {A B : Set} (see : Reply A → B) (M : Service A) where
  open Service M
  open Summed see M

  once-is  : (qs : List (Nat × Nat)) (s : S) → once qs s ≡ map see (fst (Client.replies M qs s))
  once-is []             s = refl
  once-is ((k , q) ∷ qs) s = cong (see (reply _ (seen (asked k q s))) ∷_) (once-is qs (taken (asked k q s)))

  twice-is : (qs : List (Nat × Nat)) (s : S) → twice qs s ≡ once qs s
  twice-is []             s = refl
  twice-is ((k , q) ∷ qs) s = cong (see (reply _ (seen (asked k q s))) ∷_) (twice-is qs (taken (asked k q s)))

same-reports : {A B : Set} (see : Reply A → B) (grow : Nat → Nat) (n g : Nat) (x : Tree A) (qs : List (Nat × Nat))
             → Summed.once see (tries grow A) qs (opening-search n g x) ≡ Summed.once see (lists grow A) qs (BA.opening-search n g [] x)
same-reports see grow n g x qs = trans (once-is see (tries grow _) qs (opening-search n g x))
  (trans (cong (map see) (from-root grow n g x qs)) (sym (once-is see (lists grow _) qs (BA.opening-search n g [] x))))
