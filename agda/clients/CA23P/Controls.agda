{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA23P, closed cases with results written by hand, and wrong uses of the index refuted.
module CA23P.Controls where

open import Kics.Base
open import Agda.Builtin.Nat using (_-_ ; _<_)
open import Kics.Runtime using (ID ; Tree ; Decisions ; ret ; decided)
open import CA14C.Program using (Keys ; Bits ; map)
open import CA18D.Keyed using (assign ; values ; bit-of)
open import CA18D.Word using (length)
open import CA19B.Plan using (tree)
open import CA20C.Controls using (x ; y ; z ; row ; xyz ; mixed ; again)
open import CA22G.Controls using (first ; beside)
open import CA22G.Exact using (mapped)
open import CA22G.Success using (top ; rest ; ladder ; bits)
open import CA22H.Exact using (member)
open import CA22H.Index using (Index ; none ; node ; count ; start)
open import CA23P.Select
open import CA23P.Exact

private variable
  A : Set

rows-of : (m : Nat) → Keys m → Nat → Decisions → Tree A → Nat → List (Maybe (Bits m))
rows-of m ws f δ t n = map (λ k → mapped fst (selected m ws f δ t k)) (first n)

------------------------------------------------------------------------
-- 1. Unequal branches, and refusals: CA22G's own cases

mixed-three : map (selected 3 xyz 3 [] (tree mixed)) (first 4)
  ≡ just (row true false false , (x , true) ∷ (y , false) ∷ [] , 0 , 2) ∷ just (row true false true , (x , true) ∷ (y , false) ∷ [] , 0 , 2)
  ∷ just (row true true true , (x , true) ∷ (y , true) ∷ (z , true) ∷ [] , 1 , 3) ∷ nothing ∷ []
mixed-three = refl

mixed-ranks : map (ranked 3 xyz 3 [] (tree mixed)) (row true false false ∷ row true false true ∷ row true true true ∷ row true true false ∷ row false false false ∷ [])
            ≡ just 0 ∷ just 1 ∷ just 2 ∷ nothing ∷ nothing ∷ []
mixed-ranks = refl

stopped : (rows-of 3 xyz 2 [] (tree mixed) 3 ≡ just (row true false false) ∷ just (row true false true) ∷ nothing ∷ []) × (ranked 3 xyz 2 [] (tree mixed) (row true true true) ≡ nothing)
stopped = refl , refl

------------------------------------------------------------------------
-- 2. The order of the request. No key is drawn, so all rows are on one path: the first
-- requested key is the slowest, wherever it stands in the index.

anything : Tree Nat
anything = ret 7

request-order : (rows-of 2 (x , y , tt) 0 [] anything 4 ≡ just (false , false , tt) ∷ just (false , true , tt) ∷ just (true , false , tt) ∷ just (true , true , tt) ∷ [])
              × (rows-of 2 (y , x , tt) 0 [] anything 4 ≡ just (false , false , tt) ∷ just (false , true , tt) ∷ just (true , false , tt) ∷ just (true , true , tt) ∷ [])
request-order = refl , refl

-- A key that is requested twice has its place where it stands first.
repeated : (rows-of 3 (y , x , y , tt) 0 [] anything 5 ≡ just (row false false false) ∷ just (row false true false) ∷ just (row true false true) ∷ just (row true true true) ∷ nothing ∷ [])
         × (map (ranked 3 (y , x , y , tt) 0 [] anything) (row true false true ∷ row true false false ∷ []) ≡ just 2 ∷ nothing ∷ [])
repeated = refl , refl

drawn-twice : rows-of 2 (x , x , tt) 1 [] (tree again) 3 ≡ just (false , false , tt) ∷ just (true , true , tt) ∷ nothing ∷ []
drawn-twice = refl

preset : rows-of 3 xyz 2 ((x , true) ∷ []) (tree mixed) 4 ≡ just (row true false false) ∷ just (row true false true) ∷ just (row true true true) ∷ nothing ∷ []
preset = refl

------------------------------------------------------------------------
-- 3. Without coverage: `y` is drawn and not requested. Each row is there twice, both numbers
-- are served, and the rank is the first of them. The drawn key takes no power away.

uncovered : (rows-of 1 (x , tt) 1 [] beside 5 ≡ just (false , tt) ∷ just (true , tt) ∷ just (false , tt) ∷ just (true , tt) ∷ nothing ∷ [])
          × (map (ranked 1 (x , tt) 1 [] beside) ((false , tt) ∷ (true , tt) ∷ []) ≡ just 0 ∷ just 1 ∷ [])
uncovered = refl , refl

------------------------------------------------------------------------
-- 4. Wrong uses

-- The open keys in the order in which the index holds them
held : Index → List ID
held none           = []
held (node h _ l r) = own h (map (false ∷_) (held l) ++ map (true ∷_) (held r))
  where
  own : Bool → List ID → List ID
  own true  is = [] ∷ is
  own false is = is

by-index-order : (m : Nat) → Keys m → Decisions → Nat → Bits m
by-index-order m ws δ k = values m (δ ++ assign os (bits (length os) (ladder (length os)) k)) ws
  where os = held (start m ws δ)

Index-order-right : Set
Index-order-right = (ws : Keys 2) (k : Nat) → just (by-index-order 2 ws [] k) ≡ mapped fst (selected 2 ws 0 [] anything k)
not-index-order : Index-order-right → ⊥
not-index-order h with h (y , x , tt) 1
... | ()

-- Where the request has the index's order it is right.
index-order-neighbour : map (λ k → just (by-index-order 2 (x , y , tt) [] k)) (first 4) ≡ rows-of 2 (x , y , tt) 0 [] anything 4
index-order-neighbour = refl

-- A key that has got its bit is left open: its second position gets a bit of its own.
left-in  : (m : Nat) → Keys m → Index → Decisions → List Nat → Nat → Bits m
left-inC : Bool → (m : Nat) → ID → Keys m → Index → Decisions → List Nat → Nat → Bits (suc m)
left-in zero    _        t ε ss k = tt
left-in (suc m) (i , is) t ε ss k = left-inC (member i t) m i is t ε ss k
left-inC true  m i is t ε ss k = digit (k < top (rest ss))
  where
  digit : Bool → Bits (suc m)
  digit true  = false , left-in m is t ((i , false) ∷ ε) (rest ss) k
  digit false = true , left-in m is t ((i , true) ∷ ε) (rest ss) (k - top (rest ss))
left-inC false m i is t ε ss k = bit-of (decided i ε) , left-in m is t ε ss k

never-closed : (m : Nat) → Keys m → Decisions → Nat → Bits m
never-closed m ws δ k = left-in m ws (start m ws δ) δ (ladder (count (start m ws δ))) k

Closing-not-needed : Set
Closing-not-needed = (ws : Keys 2) (k : Nat) → just (never-closed 2 ws [] k) ≡ mapped fst (selected 2 ws 0 [] anything k)
not-never-closed : Closing-not-needed → ⊥
not-never-closed h with h (x , x , tt) 0
... | ()

never-closed-neighbour : map (λ k → just (never-closed 2 (y , x , tt) [] k)) (first 4) ≡ rows-of 2 (y , x , tt) 0 [] anything 4
never-closed-neighbour = refl
