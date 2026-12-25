{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA17B, closed trees with results written by hand, and four openings that are each
-- wrong in one respect.
module CA17B.Controls where

open import Kics.Base
open import Kics.Runtime
open import CA11E.Controls using (a; b; again; sevens; barren)
open import CA11F.Machine as F using (Item; item; onto; length; fuel)
open import CA12A.Controls using (c)
open import CA14G.Machine using (Waiting; waits; module Keep)
open import CA14G.Bands using (found; sides)
open import CA14G.Workloads using (flood)
import CA14G.Demand as D
open import CA17B.Machine
open import CA17B.Same
open import CA17B.Bounds
open import CA17B.Asked
import CA17B.Late as Late

constant double+ : Nat → Nat
constant g = g
double+ g = suc (g + g)

------------------------------------------------------------------------
-- Four choices that wait at limit 2, with equal values in different subtrees

pair : ID → Nat → Nat → Tree Nat
pair i x y = choice i (ret x) (ret y)

leaves : Tree Nat
leaves = choice a (choice b (pair (left b) 1 2) (pair (right b) 1 3)) (choice c (pair (left c) 1 4) (pair (right c) 5 1))

-- The round with limit 2 is over, and the next one has begun.
ended begun : State Nat
ended = resume 100 (start 2 [] leaves)
begun = raise 0 ended

phases : {A : Set} → Nat → State A → List Phase
phases zero    σ = phase σ ∷ []
phases (suc q) σ = phase σ ∷ phases q (step σ)

-- Four are opened one by one, the first by the raise itself. After the last of them there
-- is a pause as well (the fourth `preparing`), and only then does the round go on.
one-by-one : phase ended ∷ phases 4 begun ≡ over cut ∷ preparing ∷ preparing ∷ preparing ∷ preparing ∷ running ∷ []
one-by-one = refl

sizes : State Nat → Nat × Nat
sizes σ = length (untouched σ) , length (ready σ)
weights : (sizes begun ≡ (3 , 2)) × ((sizes (resume 1 begun) ≡ (2 , 4)) × (sizes (resume 3 begun) ≡ (0 , 8)))
weights = refl , refl , refl

-- Until then no answer, and after it the order of the tree.
no-answer-yet : latest (resume 3 begun) ≡ []
no-answer-yet = refl
in-order : fst (collect (resume 12 begun)) ≡ 1 ∷ 2 ∷ 1 ∷ 3 ∷ 1 ∷ 4 ∷ 5 ∷ 1 ∷ []
in-order = refl

-- The same round with a pause, and a collection, at each place.
round : List (Outcome Nat)
round = outcome [] cut ∷ outcome (1 ∷ 2 ∷ 1 ∷ 3 ∷ 1 ∷ 4 ∷ 5 ∷ 1 ∷ []) exhausted ∷ []

everywhere : (pausing [] leaves 2 0 ((0 , 0) ∷ []) ≡ round) × ((pausing [] leaves 2 3 ((0 , 1) ∷ []) ≡ round) × ((pausing [] leaves 2 3 ((0 , 2) ∷ []) ≡ round)
           × ((pausing [] leaves 2 3 ((0 , 3) ∷ []) ≡ round) × ((pausing [] leaves 2 3 ((0 , 4) ∷ []) ≡ round) × (pausing [] leaves 2 3 ((0 , 7) ∷ []) ≡ round)))))
everywhere = refl , refl , refl , refl , refl , refl

------------------------------------------------------------------------
-- None and one

-- Nothing waits: there is no opening, and the search stays exhausted.
nothing-waits : phase (raise 0 (resume 100 (start 3 [] leaves))) ≡ over exhausted
nothing-waits = refl

one-waits : phases 1 (raise 0 (resume 1 (start 0 [] sevens))) ≡ preparing ∷ running ∷ []
one-waits = refl

-- An answer found before the raise can be taken out in the middle of it.
held-before : (fst (collect (raise 0 (resume 100 (start 1 [] sevens)))) ≡ 7 ∷ []) × (pausing [] sevens 1 1 ((0 , 1) ∷ []) ≡ outcome (7 ∷ []) cut ∷ outcome (8 ∷ 7 ∷ []) exhausted ∷ [])
held-before = refl , refl

-- Raising again while choices are open does nothing.
not-twice : raise 5 begun ≡ begun
not-twice = refl

-- All sides fail. It is `exhausted` only when they have been searched.
only-failures : phases {Nat} 3 (raise 0 (resume 100 (start 0 [] (choice a fail fail)))) ≡ preparing ∷ running ∷ running ∷ over exhausted ∷ []
only-failures = refl

------------------------------------------------------------------------
-- Requests. The same quota buys less, and a longer one the same

-- The search for one answer in `leaves` from limit 0. CA14G's takes 11 transitions.
old : Nat → List Nat
old q = Keep.latest (Keep.now′ (Keep.ask constant 1 q (D.opening 0 0 [] leaves)))
new : Nat → List Nat
new q = latest (now′ (ask constant 1 q (opening-search 0 0 [] leaves)))

same-quota : (old 11 ≡ 1 ∷ []) × (new 11 ≡ [])
same-quota = refl , refl
-- Seven choices were opened in three raises.
longer-quota : (stretched constant 11 (D.opening 0 0 [] leaves) ≡ 18) × ((new 17 ≡ []) × (new 18 ≡ 1 ∷ []))
longer-quota = refl , refl , refl
converted-back : converted constant 18 (opening-search 0 0 [] leaves) ≡ 11
converted-back = refl

-- A request that ends in the middle of a raise, and one that goes on.
across : fst (requests constant ((1 , 14) ∷ (2 , 100) ∷ []) (opening-search 0 0 [] leaves)) ≡ [] ∷ (1 ∷ 2 ∷ []) ∷ []
across = refl
stopped-there : phase (now′ (snd (requests constant ((1 , 14) ∷ []) (opening-search 0 0 [] leaves)))) ≡ preparing
stopped-there = refl

-- The bound of twice as many is nearly reached. On a complete tree of height 6 the sixth
-- raise is CA14G's transition 69, and here it ends with transition 132. When all is found
-- the extra is a half: 63 choices were opened, for 127 transitions and 6 raises.
nearly-twice : (stretched constant 69 (D.opening 0 0 [] (flood 6 [])) ≡ 132) × (stretched constant 133 (D.opening 0 0 [] (flood 6 [])) ≡ 196)
nearly-twice = refl , refl

-- The growth is applied once for each raise. All items of one opening have the same fuel.
fuels : List (Item Nat) → List Nat
fuels []      = []
fuels (i ∷ k) = fuel i ∷ fuels k
one-growth : fuels (ready (now′ (ticks double+ 3 (search′ 1 ended)))) ≡ 1 ∷ 1 ∷ 1 ∷ 1 ∷ 1 ∷ 1 ∷ []
one-growth = refl
grown-once : gap (ticks double+ 3 (search′ 1 ended)) ≡ 3
grown-once = refl

------------------------------------------------------------------------
-- Wrong openings

-- Each puts the sides of one choice into the items that are ready.
opened-by : (Waiting Nat → List (Item Nat) → List (Item Nat)) → List (Waiting Nat) → List (Item Nat)
opened-by put ws = go ws []
  where
  go : List (Waiting Nat) → List (Item Nat) → List (Item Nat)
  go []       k = k
  go (w ∷ ws) k = go ws (put w k)

right-way behind crossed : Waiting Nat → List (Item Nat) → List (Item Nat)
right-way w                 k = sides 0 (w ∷ []) ++ k
-- Behind what is ready, as if what came first were stored first.
behind    w                 k = k ++ sides 0 (w ∷ [])
-- With the decisions of the two sides exchanged.
crossed   (waits δ i l r)   k = item 0 ((i , true) ∷ δ) l ∷ item 0 ((i , false) ∷ δ) r ∷ k

right-order wrong-order : List Nat
right-order = found (opened-by right-way (Keep.later (closed ended)))
wrong-order = found (opened-by behind (Keep.later (closed ended)))
behind-reorders : (right-order ≡ 1 ∷ 2 ∷ 1 ∷ 3 ∷ 1 ∷ 4 ∷ 5 ∷ 1 ∷ []) × (wrong-order ≡ 5 ∷ 1 ∷ 1 ∷ 4 ∷ 1 ∷ 3 ∷ 1 ∷ 2 ∷ [])
behind-reorders = refl , refl

crossed-invents : (found (opened-by right-way (waits [] a (choice a (ret 0) (ret 1)) (choice a (ret 2) (ret 3)) ∷ [])) ≡ 0 ∷ 3 ∷ [])
                × (found (opened-by crossed (waits [] a (choice a (ret 0) (ret 1)) (choice a (ret 2) (ret 3)) ∷ [])) ≡ 1 ∷ 2 ∷ [])
crossed-invents = refl , refl

-- Searches what is ready while others are untouched. The first answer then is the last but
-- one of the round, and has to be the first.
hasty : State Nat → List Nat
hasty σ = found (ready σ)
hasty-gives : hasty begun ≡ 5 ∷ 1 ∷ []
hasty-gives = refl

-- `Late` puts everything off to the last transition. A client sees no difference.
same-to-the-client : Late.nexts 4 (Late.begin 0 [] 3 (Keep.later (closed ended))) ≡ Late.ready′ (resume 4 begun)
same-to-the-client = refl
