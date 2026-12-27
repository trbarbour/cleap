{-# OPTIONS --safe --cubical-compatible #-}

-- The numbers of a block's own solutions, whose first key is y, taken for the numbers of a request with x first. Number 0 has x false in the request and x true in the block. If the block names x first, both are the same.
-- expect: UnequalTerms
-- because: true != false of type Bool
module CA26F.BlockOrder where

open import Kics.Base
open import CA20C.Controls using (x ; y)
open import CA26F.Block using (row-of ; solutions)
open import CA26F.Controls

accepted : block-first 2 (x , y , tt) unlike 0 ≡ row-of 2 (solutions 2 (x , y , tt) [] 2 yx unlike) 0
accepted = refl

refused : turned (block-first 2 yx unlike 0) ≡ row-of 2 (solutions 2 (x , y , tt) [] 2 yx unlike) 0
refused = refl
