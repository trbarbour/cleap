{-# OPTIONS --safe --cubical-compatible #-}

-- A decision put behind one that contradicts it is hidden. Put behind one that agrees
-- with it, it does no harm.
-- expect: UnequalTerms
-- because: true != false of type Bool
module CA10D.ConflictingAppend where

open import Kics.Base
open import CA10D.Trie
open import CA10D.Store using (union)
open import CA10D.Controls using (short)

agreeing : at (union (put short true leaf) (put short true leaf)) short ≡ at (put short true (put short true leaf)) short
agreeing = refl

conflicting : at (union (put short true leaf) (put short false leaf)) short ≡ at (put short false (put short true leaf)) short
conflicting = refl
