{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA27S, closed cases with results written by hand, and refuted stronger claims. The
-- worths are e + 1 and m + 1: `prepare 1 2` has coins of 2 and 3.
module CA27S.Controls where

open import Kics.Base
open import Kics.Bag using (cong)
open import CA26S.Line using (Parts; parts; Found; prepare; split)
open import CA27S.State

-- What is sent for each grant, as one list for each of the three parts: before, then after
sent : Reading → List Nat → Session → List (Three Rows)
sent r []       s = []
sent r (g ∷ gs) s = with-sent (extend r g s)
  where
  joined : Rows × Rows → Rows
  joined (us , ws) = us ++ ws
  with-sent : Session × Delivery → List (Three Rows)
  with-sent (s′ , three d e g) = three (joined d) (joined e) (joined g) ∷ sent r gs s′

nothing-new : Three Rows
nothing-new = three [] [] []

------------------------------------------------------------------------
-- 24 with 2 and 3: the prices are 13, 15, 16, 17 and 17.

line-24 : Found
line-24 = prepare 1 2 24 12 12

-- Three grants, one after the other. The last one brings a point between and the last point.
three-grants : sent up (2 ∷ 1 ∷ 1 ∷ []) (opened 12 12 13 line-24)
             ≡ three [] ((9 , 2) ∷ []) [] ∷ three [] ((6 , 4) ∷ []) [] ∷ three [] ((3 , 6) ∷ []) ((0 , 8) ∷ []) ∷ []
three-grants = refl

-- The search that draws the coin of 3 first: the parts and the rows from the other end
reversed-grants : sent down (2 ∷ 1 ∷ 1 ∷ []) (opened 12 12 13 line-24)
                ≡ three [] ((9 , 2) ∷ []) [] ∷ three [] ((6 , 4) ∷ []) [] ∷ three ((0 , 8) ∷ []) ((3 , 6) ∷ []) [] ∷ []
reversed-grants = refl

rows-at-the-end : (flat (snd (follow up (2 ∷ 1 ∷ 1 ∷ []) (start up 24 12 12 13))) ≡ (12 , 0) ∷ (9 , 2) ∷ (6 , 4) ∷ (3 , 6) ∷ (0 , 8) ∷ [])
                × (flat (snd (follow down (2 ∷ 1 ∷ 1 ∷ []) (start down 24 12 12 13))) ≡ (0 , 8) ∷ (3 , 6) ∷ (6 , 4) ∷ (9 , 2) ∷ (12 , 0) ∷ [])
rows-at-the-end = refl , refl

-- The review's tie: 9 with bounds 3. Both payments cost 4 and come at once, and then nothing.
tie : (sent up (1 ∷ 1 ∷ 1 ∷ []) (opened 3 3 3 (prepare 1 2 9 3 3)) ≡ three ((3 , 1) ∷ []) [] ((0 , 3) ∷ []) ∷ nothing-new ∷ nothing-new ∷ [])
    × (flat (snd (follow down (1 ∷ 1 ∷ 1 ∷ []) (start down 9 3 3 3))) ≡ (0 , 3) ∷ (3 , 1) ∷ [])
tie = refl , refl

-- No payment at all, and one payment
empty : sent up (1 ∷ 2 ∷ 3 ∷ []) (opened 5 5 0 (prepare 1 2 1 5 5)) ≡ nothing-new ∷ nothing-new ∷ nothing-new ∷ []
empty = refl

single : (sent up (1 ∷ 1 ∷ 1 ∷ []) (opened 1 1 0 (prepare 1 2 5 1 1)) ≡ nothing-new ∷ three ((1 , 1) ∷ []) [] [] ∷ nothing-new ∷ [])
       × (sent down (1 ∷ 1 ∷ 1 ∷ []) (opened 1 1 0 (prepare 1 2 5 1 1)) ≡ nothing-new ∷ three [] [] ((1 , 1) ∷ []) ∷ nothing-new ∷ [])
single = refl , refl

-- A falling price: the coins are 3 and 2, and new points come before the old ones.
falling : sent up (2 ∷ 1 ∷ 1 ∷ []) (opened 12 12 13 (prepare 2 1 24 12 12))
        ≡ three [] ((2 , 9) ∷ []) [] ∷ three [] ((4 , 6) ∷ []) [] ∷ three ((8 , 0) ∷ []) ((6 , 3) ∷ []) [] ∷ []
falling = refl

-- A level price: 4 with 1 and 1. The ends come first, and then all points between them.
level : sent up (1 ∷ 1 ∷ 1 ∷ []) (opened 4 4 4 (prepare 0 0 4 4 4))
      ≡ three ((4 , 0) ∷ []) [] ((0 , 4) ∷ []) ∷ three [] ((3 , 1) ∷ (2 , 2) ∷ (1 , 3) ∷ []) [] ∷ nothing-new ∷ []
level = refl

------------------------------------------------------------------------
-- 1. "The split of the opening will do for later grants too." It sends what the client has.

-- A session that adds the fuel and forgets to keep the new runs
stale : Nat → Session → Session
stale g s = record s { fuel = fuel s + g }

stale-sends-again : (sent up (1 ∷ []) (fst (extend up 2 (opened 12 12 13 line-24))) ≡ three [] ((6 , 4) ∷ []) [] ∷ [])
                  × (sent up (1 ∷ []) (stale 2 (opened 12 12 13 line-24)) ≡ three [] ((9 , 2) ∷ (6 , 4) ∷ []) [] ∷ [])
stale-sends-again = refl , refl

-- 2. "CA26S's middle can be used as it is." If a falling price allows no point between, its
-- start lies behind the line, and a growth from there would count points that don't exist.

as-it-is : Parts → Span
as-it-is (parts _ (a , l) _) = span a l

no-cap : (as-it-is (split 12 12 0 8 0 1 2 4) ≡ span 18 0) × (as-it-is (split 12 12 15 8 0 1 2 4) ≡ span 3 1)
       × (before (grown (span 18 0) (span 3 1)) ≡ span 3 15)
no-cap = refl , refl , refl

capped : (middle (holding 12 12 0 (prepare 2 1 24 12 12)) ≡ span 4 0) × (grown (span 4 0) (span 3 1) ≡ growth (span 3 1) (span 4 0))
capped = refl , refl

-- 3. "New rows always go behind the ones that are there." For this query they do if the coin of
-- 2 is drawn first (`Generated.only-behind`). In the other order they come before them.

always-behind : ((t b c old g : Nat) → Σ Rows λ vs → flat (snd (start down t b c old)) ++ vs ≡ flat (snd (follow down (g ∷ []) (start down t b c old)))) → ⊥
always-behind h = differ (cong head-x (snd (h 24 12 12 13 2)))
  where
  head-x : Rows → Nat
  head-x []            = 0
  head-x ((x , _) ∷ _) = x
  differ : 12 ≡ 9 → ⊥
  differ ()
