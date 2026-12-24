{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA7. The executable interface: a two-way choice in two encodings, and two
-- ways to convert between them. Both are invertible, and one of them is wrong.
module Interface.Choice where

open import Kics.Base
open import Kics.Bag using (_≅_; to; from; to-from; from-to)

data Side : Set where
  left right : Side

data Code : Set where
  c0 c1 : Code

------------------------------------------------------------------------
-- What each encoding means. Neither definition mentions the other encoding or a
-- conversion, so a law that relates them says something.

pickSide : {B : Set} → Side → B → B → B
pickSide left  l r = l
pickSide right l r = r

pickCode : {B : Set} → Code → B → B → B
pickCode c0 l r = l
pickCode c1 l r = r

------------------------------------------------------------------------
-- The conversions

straightTo crossedTo : Side → Code
straightTo left  = c0
straightTo right = c1
crossedTo  left  = c1
crossedTo  right = c0

straightFrom crossedFrom : Code → Side
straightFrom c0 = left
straightFrom c1 = right
crossedFrom  c0 = right
crossedFrom  c1 = left

straight : Side ≅ Code
straight .to   = straightTo
straight .from = straightFrom
straight .to-from c0 = refl
straight .to-from c1 = refl
straight .from-to left  = refl
straight .from-to right = refl

crossed : Side ≅ Code
crossed .to   = crossedTo
crossed .from = crossedFrom
crossed .to-from c0 = refl
crossed .to-from c1 = refl
crossed .from-to left  = refl
crossed .from-to right = refl

------------------------------------------------------------------------
-- The branch law, apart from invertibility. Being about builtin equality and
-- finite types, it can be proved here, for clients that import no proof module.

Keeps : Side ≅ Code → Set₁
Keeps c = {B : Set} (s : Side) (l r : B) → pickCode (to c s) l r ≡ pickSide s l r

straight-keeps : Keeps straight
straight-keeps left  l r = refl
straight-keeps right l r = refl

crossed-breaks : Keeps crossed → ⊥
crossed-breaks keeps with keeps left true false
... | ()
