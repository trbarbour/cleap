{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA28B, closed cases, computed by Agda.
module CA28B.Controls where

open import Kics.Base
open import Kics.Runtime using (exhausted; cut)
open import CA15E.Prune using (Told; it-is; not-known)
open import CA19F.Package using (Route; hints-for; plain; route)
import CA19F.Client as Client
open import CA19F.Queries using (wider-offer; area-offer)
open import CA20F.Use using (Evidence; all-draws; the-sum's; priced)
open import CA25A.Controls using (given)
open import CA25A.Queries using (late-offer; early-offer)
open import CA27O.Controls using (four; three)
open import CA27O.Queries using (around-offer)
open import CA28B.Limit using (longest-announced; quick-limit)
open import CA28B.Right using (known-at)
open import CA28B.Use

-- The answers of the three ways, and the two limits
all-ways : Keys → Evidence → Nat → Route → Loss × Loss × Loss
all-ways c v m r = first-loss one-by-one c v m r , first-loss halving c v m r , first-loss halving-exactly c v m r

limits : Keys → Nat → Route → Nat × Nat
limits c m (hints-for t P) = longest-announced (keys c P) m t P , quick-limit P
limits c m plain           = 0 , 0

thrice : Loss → Loss × Loss × Loss
thrice a = a , a , a

------------------------------------------------------------------------
-- 1. No loss: there is fuel for all keys. The limits aren't 0, so budgets were tried.

ends : Route
ends = route late-offer [] (given 1 2 2)

no-loss : all-ways draws all-draws 3 ends ≡ thrice never
no-loss = refl

no-loss-limits : limits draws 3 ends ≡ (3 , 4)
no-loss-limits = refl

-- Without a package there is no solver.
no-package : all-ways draws all-draws 2 (route area-offer [] (three 1 1 1)) ≡ thrice never
no-package = refl

------------------------------------------------------------------------
-- 2. A loss at the limit itself: `x + y + x` is to be 2 with x and y up to 0 and 2, and there
-- is fuel for one choice. A budget of 1 is the longest announcement, and the first loss.

at-the-limit : Route
at-the-limit = route around-offer [] (three 2 0 2)

boundary : all-ways draws all-draws 1 at-the-limit ≡ thrice (from 1)
boundary = refl

boundary-limits : limits draws 1 at-the-limit ≡ (1 , 2)
boundary-limits = refl

-- What the installed client tells there, for the budgets 0, 1 and 2
boundary-client : (snd (Client.ask-quick 0 1 around-offer [] (three 2 0 2)) ≡ it-is cut) × (snd (Client.ask-quick 1 1 around-offer [] (three 2 0 2)) ≡ not-known)
                × (snd (Client.ask-quick 2 1 around-offer [] (three 2 0 2)) ≡ not-known)
boundary-client = refl , refl , refl

------------------------------------------------------------------------
-- 3. The order of the keys. `x` is drawn first and `y` comes first in the sum. One key more
-- in front gives back CA19F's answer. If `y` is drawn first, the lists begin alike.

by-list : Route → Loss × Loss × Loss
by-list r = first-loss halving draws all-draws 1 r , first-loss halving the-sum all-draws 1 r , first-loss halving with-first all-draws 1 r

switched : by-list ends ≡ (from 3 , from 2 , from 3)
switched = refl

not-switched : by-list (route early-offer [] (given 1 2 2)) ≡ thrice (from 2)
not-switched = refl

------------------------------------------------------------------------
-- 4. The evidence decides too. `wider` has a draw that the sum doesn't read.

unread : Route
unread = route wider-offer [] (four 4 2 4 2)

by-evidence : (first-loss halving the-sum all-draws 6 unread ≡ from 1) × (first-loss halving the-sum the-sum's 6 unread ≡ never)
by-evidence = refl , refl
