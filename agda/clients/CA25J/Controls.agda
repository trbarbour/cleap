{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA25J, small events, with everything seen written by hand. `pairs` has 8 transitions,
-- with the answers 7 and 7 after 5 and 7 of them. `deep` has 9. The first limit is 1.
-- Beside what is seen stands the charge. Each holds for all four pairs of stores.
module CA25J.Controls where

open import Kics.Base
open import Kics.Runtime using (Tree; exhausted; cut)
open import CA11J.Rounds using (_answers-within_)
open import CA11J.RoundsStores using (Keeping; list; compressed)
open import CA12A.Controls using (deep)
open import CA17A.Controls using (pairs)
open import CA20I.Counting using (more-counted)
open import CA21A.Counting using (more-countedᶜ; from-list)
open import CA22A.Replay using (after-transitions)
open import CA23D.Limited
open import CA23D.Controls using (All-pairs; one)
open import CA24A.Controls using (the)
open import CA24A.Declining using (Seen; passed; declined)
open import CA25J.Frugal
open import CA25J.Wrong

seen-in : Tree Nat → Keeping → (T C : Nat) → List Event → List (Seen Nat × Nat)
seen-in t h T C es = watch (the t) 1 tt es (begun (the t) 1 tt h T C)

grant-in : Tree Nat → Keeping → (T C : Nat) → List Event → List (Seen Nat × Nat)
grant-in t h T C es = watch-by (by-the-grant (the t) 1 tt) es (begun (the t) 1 tt h T C)

refreshed-in : Tree Nat → Keeping → (T C : Nat) → List Event → List (Seen Nat × Nat)
refreshed-in t h T C es = watch-by (refreshing (the t) 1 tt C) es (begun (the t) 1 tt h T C)

opaque
  unfolding more-counted more-countedᶜ from-list after-transitions

  -- The check is interrupted twice, also by a request for a page that isn't there yet.
  interrupted : All-pairs λ h h′ → seen-in pairs h 5 10 (work 2 ∷ one ∷ work 0 ∷ work 2 ∷ work 9 ∷ one ∷ [])
    ≡ (passed (suspended 3) , 2) ∷ (passed (suspended 3) , 0) ∷ (passed (suspended 3) , 0) ∷ (passed (suspended 1) , 2) ∷ (passed there , 1)
    ∷ (passed (answered (7 ∷ []) 7 cut) , 0) ∷ []
  interrupted = (refl , refl) , (refl , refl)

  -- Just enough for one move. The second is declined, and the page is still there.
  exact-credit : All-pairs λ h h′ → seen-in pairs h 5 10 (work 9 ∷ move-to h′ ∷ work 9 ∷ move-to h ∷ one ∷ [])
    ≡ (passed there , 5) ∷ (passed (suspended 5) , 0) ∷ (passed there , 5) ∷ (declined 5 0 , 0) ∷ (passed (answered (7 ∷ []) 7 cut) , 0) ∷ []
  exact-credit = (refl , refl) , (refl , refl)

  -- One less, and the first move is declined.
  one-short : All-pairs λ h h′ → seen-in pairs h 5 9 (work 9 ∷ move-to h′ ∷ work 9 ∷ one ∷ [])
    ≡ (passed there , 5) ∷ (declined 5 4 , 0) ∷ (passed there , 0) ∷ (passed (answered (7 ∷ []) 7 cut) , 0) ∷ []
  one-short = (refl , refl) , (refl , refl)

  -- A second move during the replay would lose the client, so it is declined.
  second-move : All-pairs λ h h′ → seen-in pairs h 5 13 (work 5 ∷ move-to h′ ∷ work 4 ∷ move-to h ∷ work 9 ∷ one ∷ [])
    ≡ (passed there , 5) ∷ (passed (suspended 5) , 0) ∷ (passed (suspended 1) , 4) ∷ (declined 5 4 , 0) ∷ (passed there , 1) ∷ (passed (answered (7 ∷ []) 7 cut) , 0) ∷ []
  second-move = (refl , refl) , (refl , refl)

  -- Work of zero, a credit of zero, and the number zero.
  nothing-to-do : All-pairs λ h h′ → (seen-in pairs h 5 9 (work 0 ∷ []) ≡ (passed (suspended 5) , 0) ∷ [])
    × ((seen-in pairs h 5 0 (work 9 ∷ move-to h′ ∷ []) ≡ (passed (out-of-credit 5) , 0) ∷ (passed (out-of-credit 5) , 0) ∷ [])
    × (seen-in pairs h 0 0 (work 9 ∷ move-to h′ ∷ one ∷ []) ≡ (passed there , 0) ∷ (passed there , 0) ∷ (passed (answered (7 ∷ []) 5 cut) , 0) ∷ []))
  nothing-to-do = ((refl , (refl , refl)) , (refl , (refl , refl))) , ((refl , (refl , refl)) , (refl , (refl , refl)))

  -- One too many. After 8 the caller allows 8 more, of which 2 are missing, and one is made.
  overrun : All-pairs λ h h′ → seen-in deep h 10 12 (work 8 ∷ move-to h′ ∷ work 8 ∷ move-to h′ ∷ [])
    ≡ (passed (suspended 2) , 8) ∷ (declined 10 4 , 0) ∷ (passed no-such-number , 1) ∷ (passed no-such-number , 0) ∷ []
  overrun = (refl , refl) , (refl , refl)
  its-neighbour : All-pairs λ h h′ → seen-in deep h 9 12 (work 8 ∷ move-to h′ ∷ work 8 ∷ one ∷ [])
    ≡ (passed (suspended 1) , 8) ∷ (declined 9 4 , 0) ∷ (passed there , 1) ∷ (passed (answered [] 9 exhausted) , 0) ∷ []
  its-neighbour = (refl , refl) , (refl , refl)

------------------------------------------------------------------------
-- Wrong on purpose

  -- CA24B's walk alone: the same verdicts, and a charge for a transition that wasn't made.
  overcharged : All-pairs λ h h′ → grant-in deep h 10 12 (work 8 ∷ work 8 ∷ []) ≡ (passed (suspended 2) , 8) ∷ (passed no-such-number , 2) ∷ []
  overcharged = (refl , refl) , (refl , refl)

  -- A credit of 9 pays for 15 transitions.
  refreshed : All-pairs λ h h′ → refreshed-in pairs h 5 9 (work 9 ∷ move-to h′ ∷ work 9 ∷ move-to h ∷ work 9 ∷ [])
    ≡ (passed there , 5) ∷ (passed (suspended 5) , 0) ∷ (passed there , 5) ∷ (passed (suspended 5) , 0) ∷ (passed there , 5) ∷ []
  refreshed = (refl , refl) , (refl , refl)
