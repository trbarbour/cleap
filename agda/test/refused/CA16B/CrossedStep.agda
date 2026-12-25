{-# OPTIONS --safe --cubical-compatible #-}

-- In a transition on any tree, the left item can't be given the right branch's names.
-- expect: UnequalTerms
-- because: false != true
module CA16B.CrossedStep where

open import Kics.Base
open import Kics.Bag hiding (keep)
open import Kics.Runtime
open import CA11C.Compressed using (Trie; put)
open import CA16B.Names

module _ {A : Set} {D : A → Set} (t : Trie Bool) (i : ID) (l r : Tree A) (e : (v : A) → WayC nothing t i l l v → D v) where

  accepted : (v : A) → Way (put i false t) l v → D v
  accepted v w = e v (inl w)

  refused : (v : A) → Way (put i false t) l v → D v
  refused v w = e v (inr w)
