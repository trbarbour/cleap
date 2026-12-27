{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA26F, closed cases with results written by hand, and wrong accounts refuted.
module CA26F.Controls where

open import Kics.Base
open import Kics.Runtime
open import CA13H.Store using (Store)
open import CA14C.Program using (Keys ; Bits ; Guards ; Var ; bit ; var ; _≐_ ; _≠_ ; map)
open import CA19B.Plan using (block ; tree)
open import CA20C.Controls using (x ; y ; z ; row ; xyz)
open import CA20C.Order using (assignments)
open import CA22G.Success using (selected)
open import CA22G.Exact using (mapped)
open import CA26F.Digits
open import CA26F.Block
open import CA26F.Exact using (winners)

first : {n : Nat} → Var (suc n)
first = inl tt

second : {n : Nat} → Var (suc (suc n))
second = inr (inl tt)

-- What the numbers from 0 on give, `n` of them
served-by : (m : Nat) → Maybe (Store m) → Nat → List (Maybe (Bits m))
served-by m s n = go n 0
  where
  go : Nat → Nat → List (Maybe (Bits m))
  go zero    k = []
  go (suc n) k = row-of m s k ∷ go n (suc k)

------------------------------------------------------------------------
-- 1. A complemented class. The block says y ≠ x, with y as its own first key. The request has x
-- first. So x decides the half, and y is its complement. z is requested and not in the block.

unlike : Guards 2
unlike = var first ≠ var second ∷ []

yx : Keys 2
yx = y , x , tt

unlike-solved : Maybe (Store 3)
unlike-solved = solutions 3 xyz [] 2 yx unlike

unlike-rows : served-by 3 unlike-solved 5
  ≡ just (row false true false) ∷ just (row false true true) ∷ just (row true false false) ∷ just (row true false true) ∷ nothing ∷ []
unlike-rows = refl

unlike-filtered : winners 3 xyz [] 2 yx unlike ≡ page 3 unlike-solved 0 8
unlike-filtered = refl

unlike-digits : digits 3 unlike-solved ≡ just 2
unlike-digits = refl

unlike-back : map (number-of 3 unlike-solved) (row true false false ∷ row true true false ∷ [])  ≡ just 2 ∷ nothing ∷ []
unlike-back = refl

-- A page in the middle, one across the end, and one past it
pages : (page 3 unlike-solved 1 2 ≡ row false true true ∷ row true false false ∷ [])
      × (page 3 unlike-solved 3 4 ≡ row true false true ∷ []) × (page 3 unlike-solved 4 1 ≡ [])
pages = refl , refl , refl

------------------------------------------------------------------------
-- 2. Names that occur twice, in the request and in the block

-- The request names x twice and the block y twice.
twice-asked : Keys 4
twice-asked = x , y , x , z , tt

twice-solved : Maybe (Store 4)
twice-solved = solutions 4 twice-asked [] 3 (y , x , y , tt) (var second ≐ var (inr second) ∷ [])

twice-rows : page 4 twice-solved 0 9
  ≡ (false , false , false , false , tt) ∷ (false , false , false , true , tt) ∷ (true , true , true , false , tt) ∷ (true , true , true , true , tt) ∷ []
twice-rows = refl

twice-filtered : winners 4 twice-asked [] 3 (y , x , y , tt) (var second ≐ var (inr second) ∷ []) ≡ page 4 twice-solved 0 9
twice-filtered = refl

-- One name that must differ from itself: no assignment, and no number.
against-itself : (digits 1 (solutions 1 (x , tt) [] 2 (x , x , tt) unlike) ≡ nothing) × (served-by 1 (solutions 1 (x , tt) [] 2 (x , x , tt) unlike) 1 ≡ nothing ∷ [])
against-itself = refl , refl

------------------------------------------------------------------------
-- 3. An impossible block, and its neighbour with one solution

must : Bool → Guards 1
must b = var first ≐ bit true ∷ var first ≐ bit b ∷ []

impossible : (digits 1 (solutions 1 (x , tt) [] 1 (x , tt) (must false)) ≡ nothing) × (page 1 (solutions 1 (x , tt) [] 1 (x , tt) (must false)) 0 2 ≡ [])
           × (number-of 1 (solutions 1 (x , tt) [] 1 (x , tt) (must false)) (true , tt) ≡ nothing)
impossible = refl , refl , refl

possible : (digits 1 (solutions 1 (x , tt) [] 1 (x , tt) (must true)) ≡ just 0) × (page 1 (solutions 1 (x , tt) [] 1 (x , tt) (must true)) 0 2 ≡ (true , tt) ∷ [])
         × (number-of 1 (solutions 1 (x , tt) [] 1 (x , tt) (must true)) (true , tt) ≡ just 0)
possible = refl , refl , refl

-- An earlier decision can make a block impossible, too. With the other bit one half is left.
decided-before : (digits 3 (solutions 3 xyz ((x , true) ∷ (y , true) ∷ []) 2 yx unlike) ≡ nothing)
               × (page 3 (solutions 3 xyz ((x , true) ∷ []) 2 yx unlike) 0 9 ≡ row true false false ∷ row true false true ∷ [])
decided-before = refl , refl

-- Nothing is requested: one empty row, or none.
nothing-asked : (page 0 (solutions 0 tt ((x , true) ∷ []) 1 (x , tt) (must true)) 0 3 ≡ tt ∷ []) × (page 0 (solutions 0 tt ((x , false) ∷ []) 1 (x , tt) (must true)) 0 3 ≡ [])
nothing-asked = refl , refl

------------------------------------------------------------------------
-- 4. A long request: 65 keys, one of them the complement of another, and 2^64 winners. The last

key-of : Nat → ID
key-of zero    = []
key-of (suc n) = true ∷ key-of n

span : (m : Nat) → Nat → Keys m
span zero    k = tt
span (suc m) k = key-of k , span m (suc k)

long-solved : Maybe (Store 65)
long-solved = solutions 65 (span 65 0) [] 2 (key-of 64 , key-of 0 , tt) unlike

ends-of : (m : Nat) → Bits (suc m) → Bool × Bool
ends-of zero    (b , _) = b , b
ends-of (suc m) (b , ρ) = b , snd (ends-of m ρ)

long : (digits 65 long-solved ≡ just 64) × ((mapped (ends-of 64) (row-of 65 long-solved 18446744073709551615) ≡ just (true , false)) × (row-of 65 long-solved 18446744073709551616 ≡ nothing))
long = refl , refl , refl

------------------------------------------------------------------------
-- 5. Beside CA22G's numbers. It counts along the paths: the block draws y first. So its winner
-- with the number 0 is another row. The rows are the same.

path-row : Nat → Maybe (Bits 3)
path-row k = mapped fst (selected 3 xyz 2 [] (tree (block 2 yx unlike λ _ → 7)) k)

by-paths : path-row 0 ∷ path-row 1 ∷ path-row 2 ∷ path-row 3 ∷ path-row 4 ∷ []
  ≡ just (row true false false) ∷ just (row true false true) ∷ just (row false true false) ∷ just (row false true true) ∷ nothing ∷ []
by-paths = refl

Path-numbers : Set
Path-numbers = path-row 0 ≡ row-of 3 unlike-solved 0

not-path-numbers : Path-numbers → ⊥
not-path-numbers ()

------------------------------------------------------------------------
-- 6. Coverage. The search finds an answer with x true. If the request doesn't name x, the
-- assignments of the request have it false, and no row wins. With x requested one does.

wants-x : Tree Nat
wants-x = tree (block 1 (x , tt) (must true) λ _ → 7)

uncovered : (answers (search 1 [] wants-x) ≡ 7 ∷ []) × ((page 1 (solutions 1 (y , tt) [] 1 (x , tt) (must true)) 0 9 ≡ [])
          × (page 2 (solutions 2 (y , x , tt) [] 1 (x , tt) (must true)) 0 9 ≡ (false , true , tt) ∷ (true , true , tt) ∷ []))
uncovered = refl , refl , refl

------------------------------------------------------------------------
-- 7. Wrong on purpose: the digits of the block's own solutions, in the block's order, with the
-- other requested keys behind them. This is right if the block draws in the order of the request.

block-first : (n : Nat) → Keys n → Guards n → Nat → Maybe (Bits n)
block-first n ks gs = row-of n (solutions n ks [] n ks gs)

-- For x, y and a block over y, x
turned : Maybe (Bits 2) → Maybe (Bits 2)
turned nothing               = nothing
turned (just (b , (a , tt))) = just (a , b , tt)

Block-order : Set
Block-order = turned (block-first 2 yx unlike 0) ≡ row-of 2 (solutions 2 (x , y , tt) [] 2 yx unlike) 0

not-block-order : Block-order → ⊥
not-block-order ()

block-order-neighbour : block-first 2 (x , y , tt) unlike 0 ≡ row-of 2 (solutions 2 (x , y , tt) [] 2 yx unlike) 0
block-order-neighbour = refl

-- Wrong on purpose: a digit for each requested position, whatever the block says. This counts
-- assignments that lose, too. It is right without guards.
not-all-digits : digits 3 unlike-solved ≡ digits 3 (solutions 3 xyz [] 2 yx []) → ⊥
not-all-digits ()

no-guards : page 3 (solutions 3 xyz [] 2 yx []) 0 9 ≡ assignments 3 xyz []
no-guards = refl
