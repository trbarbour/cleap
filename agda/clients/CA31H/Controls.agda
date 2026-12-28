{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA31H, closed cases: every cut of a list with repeats and misses, and three wrong ways to
-- go from one chunk to the next.
module CA31H.Controls where

open import Kics.Base
open import Agda.Builtin.Nat using (_==_)
open import Kics.Runtime using (Decisions)
open import CA14C.Program using (Keys ; map)
open import CA19B.Plan using (Plan)
open import CA20C.Controls using (x ; y ; row ; xyz)
open import CA25F.Select using (Won)
open import CA27P.Controls using (two-keys ; turns ; uneven)
open import CA29G.Route using (solved)
open import CA30H.Controls using (asked)
open import CA31H.Chunks

private variable
  A : Set

cut-asked : (m : Nat) → Keys m → Decisions → Nat → Plan A → List (Chunk Nat) → List (Maybe (Won m A))
cut-asked m ws δ f p = chunked m ws δ f p (solved m ws δ f p)

------------------------------------------------------------------------
-- 1. Every cut

-- All ways to cut a list into chunks: 2^(n-1) of them for n ≥ 1 numbers
every-cut : List A → List (List (Chunk A))
every-cut []       = [] ∷ []
every-cut (a ∷ as) = each (every-cut as)
  where
  with-first : List (Chunk _) → List (List (Chunk _)) → List (List (Chunk _))
  with-first []             rest = ((a , []) ∷ []) ∷ rest
  with-first ((b , bs) ∷ cs) rest = ((a , []) ∷ (b , bs) ∷ cs) ∷ ((a , b ∷ bs) ∷ cs) ∷ rest
  each : List (List (Chunk _)) → List (List (Chunk _))
  each []       = []
  each (c ∷ cs) = with-first c (each cs)

four-cuts : every-cut (1 ∷ 2 ∷ 3 ∷ []) ≡ ((1 , []) ∷ (2 , []) ∷ (3 , []) ∷ []) ∷ ((1 , 2 ∷ []) ∷ (3 , []) ∷ []) ∷ ((1 , []) ∷ (2 , 3 ∷ []) ∷ []) ∷ ((1 , 2 ∷ 3 ∷ []) ∷ []) ∷ []
four-cuts = refl

-- Row 3 comes twice, and between two chunks in some cuts. Rows 9 and 4 are past the end.
mixed : List Nat
mixed = 3 ∷ 3 ∷ 9 ∷ 0 ∷ 1 ∷ 4 ∷ 2 ∷ []

all-cuts : map (cut-asked 2 (x , y , tt) [] 2 turns) (every-cut mixed) ≡ map (λ _ → asked 2 (x , y , tt) [] 2 turns mixed) (every-cut mixed)
all-cuts = refl

-- Two units of fuel cut the first two paths. The rows that are left have other numbers, in every chunk.
cut-search : (map (cut-asked 3 xyz [] 2 uneven) (every-cut (1 ∷ 2 ∷ 0 ∷ [])) ≡ map (λ _ → asked 3 xyz [] 2 uneven (1 ∷ 2 ∷ 0 ∷ [])) (every-cut (1 ∷ 2 ∷ 0 ∷ [])))
           × (cut-asked 3 xyz [] 2 uneven ((1 , []) ∷ (2 , 0 ∷ []) ∷ [])
              ≡ just (row true true true , (y , true) ∷ (x , true) ∷ [] , 3) ∷ nothing ∷ just (row true true false , (y , true) ∷ (x , true) ∷ [] , 3) ∷ [])
cut-search = refl , refl

-- No fuel at all, and no number
nothing-there : (cut-asked 2 (x , y , tt) [] 0 turns ((0 , 1 ∷ []) ∷ (0 , []) ∷ []) ≡ nothing ∷ nothing ∷ nothing ∷ []) × (in-chunks 2 (x , y , tt) [] 2 turns 3 [] ≡ [])
nothing-there = refl , refl

sizes : (one-more-than 2 mixed ≡ (3 , 3 ∷ 9 ∷ []) ∷ (0 , 1 ∷ 4 ∷ []) ∷ (2 , []) ∷ []) × (one-more-than 0 (5 ∷ 6 ∷ []) ≡ (5 , []) ∷ (6 , []) ∷ [])
      × (one-more-than 9 (5 ∷ 6 ∷ []) ≡ (5 , 6 ∷ []) ∷ [])
sizes = refl , refl , refl

------------------------------------------------------------------------
-- 2. Wrong on purpose

module _ (m : Nat) (ws : Keys m) (δ : Decisions) (f : Nat) (p : Plan A) where

  private
    page : Chunk Nat → List (Maybe (Won m A))
    page c = cut-asked m ws δ f p (c ∷ [])

  -- A miss is taken for the end, and no later chunk is asked for.
  until-miss : List (Chunk Nat) → List (Maybe (Won m A))
  until-miss []       = []
  until-miss (c ∷ cs) = on (has-miss (page c))
    where
    has-miss : List (Maybe (Won m A)) → Bool
    has-miss []             = false
    has-miss (nothing ∷ _)  = true
    has-miss (just _ ∷ rs)  = has-miss rs
    on : Bool → List (Maybe (Won m A))
    on true  = page c
    on false = page c ++ until-miss cs

  -- A chunk leaves out its first number if the chunk before ended with it.
  without-repeat : List (Chunk Nat) → List (Maybe (Won m A))
  without-repeat []       = []
  without-repeat (c ∷ cs) = page c ++ after (last c) cs
    where
    last-of : Nat → List Nat → Nat
    last-of k []       = k
    last-of _ (k ∷ ks) = last-of k ks
    last : Chunk Nat → Nat
    last (k , ks) = last-of k ks
    after : Nat → List (Chunk Nat) → List (Maybe (Won m A))
    after k []             = []
    after k ((j , js) ∷ cs) = on (k == j) js ++ after (last (j , js)) cs
      where
      on : Bool → List Nat → List (Maybe (Won m A))
      on true  []       = []
      on true  (i ∷ is) = page (i , is)
      on false is       = page (j , is)

  -- The fuel of the search is shared out: each chunk starts with one unit less.
  with-less : Nat → List (Chunk Nat) → List (Maybe (Won m A))
  with-less f′       []       = []
  with-less zero     (c ∷ cs) = cut-asked m ws δ 0 p (c ∷ []) ++ with-less 0 cs
  with-less (suc f′) (c ∷ cs) = cut-asked m ws δ (suc f′) p (c ∷ []) ++ with-less f′ cs

private
  two : Decisions → Nat → List (Chunk Nat) → List (Maybe (Won 2 Nat))
  two δ f = cut-asked 2 (x , y , tt) δ f turns

miss-fails : (until-miss 2 (x , y , tt) [] 2 turns ((9 , []) ∷ (0 , []) ∷ []) ≡ nothing ∷ [])
           × (until-miss 2 (x , y , tt) [] 2 turns ((0 , []) ∷ (9 , []) ∷ []) ≡ two [] 2 ((0 , []) ∷ (9 , []) ∷ []))
miss-fails = refl , refl

repeat-fails : (without-repeat 2 (x , y , tt) [] 2 turns ((3 , []) ∷ (3 , []) ∷ []) ≡ two [] 2 ((3 , []) ∷ []))
             × (without-repeat 2 (x , y , tt) [] 2 turns ((3 , 3 ∷ []) ∷ (1 , []) ∷ []) ≡ two [] 2 ((3 , 3 ∷ []) ∷ (1 , []) ∷ []))
repeat-fails = refl , refl

less-fails : (with-less 2 (x , y , tt) [] 2 turns 2 ((0 , []) ∷ (0 , []) ∷ []) ≡ just (two-keys false false , (y , false) ∷ (x , false) ∷ [] , 1) ∷ nothing ∷ [])
           × (with-less 2 (x , y , tt) [] 2 turns 2 ((0 , 0 ∷ []) ∷ []) ≡ two [] 2 ((0 , 0 ∷ []) ∷ []))
less-fails = refl , refl
