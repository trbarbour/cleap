{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA32H, closed cases: no level, one, and more than there are keys, with every cut of a list; what
-- a tree has after some chunks, for close and for distant rows; and trees that are used wrongly.
module CA32H.Controls where

open import Kics.Base
open import Kics.Runtime using (Decisions)
open import CA13H.Language using (Val)
open import CA14C.Program using (Keys ; Bits ; map)
open import CA19B.Plan using (Plan)
open import CA20C.Controls using (x ; y ; xyz)
open import CA25F.Select using (Won)
open import CA27P.Controls using (turns ; uneven)
open import CA27P.Merge using (Weighed ; Solved)
open import CA29G.Route using (solved)
open import CA30H.Batch using (listed ; rows-of)
open import CA31H.Chunks using (Chunk ; flat ; one-more-than)
open import CA31H.Controls using (cut-asked ; every-cut ; mixed)
open import CA31T.Controls using (two-names ; again-and-again)
open import CA31T.Index using (made)
open import CA32H.Levels
open import CA32H.Pages
open import CA32H.Size

private variable
  A : Set

module _ {A : Set} (m : Nat) (ws : Keys m) (δ : Decisions) (f : Nat) (p : Plan A) where

  private
    R = root m zero (solved m ws δ f p)

  -- With the first `d` levels, and with at most `d` where the numbers part
  top-asked part-asked : Nat → List (Chunk Nat) → List (Maybe (Won m A))
  top-asked d cs  = flat (steady-pages m ws δ f p (made m ws δ p) R (top-levels d m zero R) cs)
  part-asked d cs = flat (following-pages m ws δ f p (made m ws δ p) R (no-levels d m zero R) [] cs)

------------------------------------------------------------------------
-- 1. No level, one, two, and five for two or three keys. Each cut of the list gives the same.

all-cuts : (map (λ d → map (top-asked 2 two-names [] 2 turns d) (every-cut mixed)) (0 ∷ 1 ∷ 2 ∷ 5 ∷ []) ≡ map (λ _ → map (cut-asked 2 two-names [] 2 turns) (every-cut mixed)) (0 ∷ 1 ∷ 2 ∷ 5 ∷ []))
         × (map (λ d → map (part-asked 2 two-names [] 2 turns d) (every-cut mixed)) (0 ∷ 1 ∷ 2 ∷ 5 ∷ []) ≡ map (λ _ → map (cut-asked 2 two-names [] 2 turns) (every-cut mixed)) (0 ∷ 1 ∷ 2 ∷ 5 ∷ []))
all-cuts = refl , refl

-- With repeated keys, first decisions and too little fuel
repeated : (δ : Decisions) → Nat → Set
repeated δ f = map (λ d → part-asked 2 two-names δ f again-and-again d ((3 , 0 ∷ []) ∷ (1 , 2 ∷ []) ∷ [])) (0 ∷ 1 ∷ 2 ∷ []) ≡ map (λ _ → cut-asked 2 two-names δ f again-and-again ((3 , 0 ∷ []) ∷ (1 , 2 ∷ []) ∷ [])) (0 ∷ 1 ∷ 2 ∷ [])

all-repeated : repeated [] 2 × (repeated [] 1 × (repeated ((x , true) ∷ []) 2 × repeated ((x , false) ∷ (x , true) ∷ []) 1))
all-repeated = refl , refl , refl , refl

------------------------------------------------------------------------
-- 2. What a tree has. One block without conditions, and four keys, so 16 rows.

everything : List (Solved 4 (Weighed ⊤))
everything = (((((tt , nothing) , nothing) , nothing) , nothing) , (1 , tt)) ∷ []

after-chunks : (d : Nat) → List (List Nat) → Nat × (Nat × Nat)
after-chunks d kss = counted (go (no-levels d 4 zero R) kss)
  where
  R = root 4 zero everything
  go : Tree {⊤} d 4 zero → List (List Nat) → Tree {⊤} d 4 zero
  go t []         = t
  go t (ks ∷ kss) = go (next-tree d 4 zero R t ks) kss
  counted : Tree {⊤} d 4 zero → Nat × (Nat × Nat)
  counted t = measured halvings d 4 zero t , measured passed d 4 zero t , measured entries d 4 zero t

-- Levels with both halves, levels passed, and blocks in the lists. Rows 4 and 5 part at the last level.
-- One row alone isn't followed.
close-rows : (after-chunks 0 ((4 ∷ 5 ∷ []) ∷ []) ≡ (0 , 3 , 1)) × ((after-chunks 1 ((4 ∷ 5 ∷ []) ∷ []) ≡ (1 , 3 , 3)) × ((after-chunks 4 ((4 ∷ 5 ∷ []) ∷ []) ≡ (1 , 3 , 3)) × (after-chunks 1 ((4 ∷ []) ∷ []) ≡ (0 , 0 , 1))))
close-rows = refl , refl , refl , refl

-- The first two rows and the last two, in turn. One level is enough to keep both ways. Without one the
-- tree follows the last chunk, or none.
in-turn : (after-chunks 0 ((0 ∷ 1 ∷ []) ∷ (14 ∷ 15 ∷ []) ∷ (0 ∷ 1 ∷ []) ∷ []) ≡ (0 , 3 , 1)) × ((after-chunks 0 ((0 ∷ 1 ∷ []) ∷ (14 ∷ 15 ∷ []) ∷ []) ≡ (0 , 0 , 1)) × (after-chunks 1 ((0 ∷ 1 ∷ []) ∷ (14 ∷ 15 ∷ []) ∷ (0 ∷ 1 ∷ []) ∷ []) ≡ (1 , 4 , 3)))
in-turn = refl , refl , refl

-- All rows, two by two: never more than 2^d - 1 levels with both halves, and 2^(d+1) - 1 lists of the one
-- block. So both limits are reached.
all-in-turn : List (List Nat)
all-in-turn = map (λ k → k ∷ suc k ∷ []) (0 ∷ 8 ∷ 4 ∷ 12 ∷ 2 ∷ 10 ∷ 6 ∷ 14 ∷ [])

limits-reached : map (λ d → after-chunks d all-in-turn) (0 ∷ 1 ∷ 2 ∷ 3 ∷ 4 ∷ 9 ∷ []) ≡ (0 , 0 , 1) ∷ (1 , 0 , 3) ∷ (3 , 0 , 7) ∷ (7 , 0 , 15) ∷ (15 , 0 , 31) ∷ (15 , 0 , 31) ∷ []
limits-reached = refl

-- The first levels are kept as a whole, if someone looks at all of them.
first-ones : (measured halvings 2 4 zero (top-levels 2 4 zero (root 4 zero everything)) ≡ 3) × (measured entries 2 4 zero (top-levels 2 4 zero (root 4 zero everything)) ≡ 7)
first-ones = refl , refl

------------------------------------------------------------------------
-- 3. Wrong on purpose: a tree of other blocks. `x` is decided to be true.

decided-before : Decisions
decided-before = (x , true) ∷ []

stale : Nat → List (Maybe (Won 2 Nat))
stale d = flat (steady-pages 2 two-names decided-before 2 turns (made 2 two-names decided-before turns) (root 2 zero (solved 2 two-names decided-before 2 turns))
  (top-levels d 2 zero (root 2 zero (solved 2 two-names [] 2 turns))) (one-more-than 0 (0 ∷ [])))

fresh : Nat → List (Maybe (Won 2 Nat))
fresh d = top-asked 2 two-names decided-before 2 turns d (one-more-than 0 (0 ∷ []))

-- What the first reply says about `x`. The old tree gives a row that has no such answer any more.
x-of : List (Maybe (Won 2 Nat)) → Maybe Bool
x-of (just ((b , _) , _) ∷ _) = just b
x-of _                        = nothing

stale-fails : (x-of (stale 1) ≡ just false) × ((x-of (fresh 1) ≡ just true) × (fresh 1 ≡ fresh 0))
stale-fails = refl , refl , refl
