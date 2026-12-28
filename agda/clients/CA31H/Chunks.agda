{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA31H, the part that runs: a long list of numbers is answered in chunks, each by CA30H's
-- batch. A chunk has at least one number, by its type. The blocks are solved once for all
-- chunks. Nothing else goes from one chunk to the next, so what a chunk needed can be dropped
-- as soon as its replies are read. No proof is here.
module CA31H.Chunks where

open import Kics.Base
open import Kics.Runtime using (Decisions)
open import CA14C.Program using (Keys ; Bits ; map)
open import CA19B.Plan using (Plan)
open import CA25F.Select using (Won)
open import CA27P.Merge using (Solved ; Weighed)
open import CA29G.Route using (solved)
open import CA30H.Batch using (routed-all)

private variable
  A B : Set

------------------------------------------------------------------------
-- 1. Lists in chunks

Chunk : Set → Set
Chunk A = A × List A

all-of : Chunk A → List A
all-of (a , as) = a ∷ as

flat : List (List A) → List A
flat []         = []
flat (as ∷ ass) = as ++ flat ass

joined : List (Chunk A) → List A
joined cs = flat (map all-of cs)

taken dropped : Nat → List A → List A
taken zero    _        = []
taken (suc n) []       = []
taken (suc n) (a ∷ as) = a ∷ taken n as
dropped zero    as       = as
dropped (suc n) []       = []
dropped (suc n) (_ ∷ as) = dropped n as

-- Chunks of one more than `s`, and the last one may be smaller. `skip` numbers belong to the
-- chunk before. The first chunk is there without a look at the rest of the list.
chunks-from : (s skip : Nat) → List A → List (Chunk A)
chunks-from s skip       []       = []
chunks-from s zero       (a ∷ as) = (a , taken s as) ∷ chunks-from s s as
chunks-from s (suc skip) (_ ∷ as) = chunks-from s skip as

one-more-than : Nat → List A → List (Chunk A)
one-more-than s = chunks-from s 0

------------------------------------------------------------------------
-- 2. Pages of replies, one for each chunk

module _ {A : Set} (m : Nat) (ws : Keys m) (δ : Decisions) (f : Nat) (p : Plan A) where

  Blocks : Set
  Blocks = List (Solved m (Weighed (Bits m → A)))

  -- This is a recursion on purpose. In `map (λ c → …)`, as below, GHC sees that part of the work
  -- is the same for each chunk. It makes that part once and keeps it, with all the halves of the
  -- blocks that any chunk looked at.
  pages : Blocks → List (Chunk Nat) → List (List (Maybe (Won m A)))
  pages bs []       = []
  pages bs (c ∷ cs) = routed-all m ws δ f p bs (all-of c) ∷ pages bs cs

  chunked : Blocks → List (Chunk Nat) → List (Maybe (Won m A))
  chunked bs cs = flat (pages bs cs)

  -- At most `suc s` numbers at once
  in-chunks : Nat → List Nat → List (Maybe (Won m A))
  in-chunks s ks = chunked (solved m ws δ f p) (one-more-than s ks)

------------------------------------------------------------------------
-- 3. The same with what `map` keeps, to compare with

  kept-pages : Blocks → List (Chunk Nat) → List (List (Maybe (Won m A)))
  kept-pages bs = map (λ c → routed-all m ws δ f p bs (all-of c))

  in-kept-chunks : Nat → List Nat → List (Maybe (Won m A))
  in-kept-chunks s ks = flat (kept-pages (solved m ws δ f p) (one-more-than s ks))
