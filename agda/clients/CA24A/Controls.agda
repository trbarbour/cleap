{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA24A, small events, with everything seen written by hand. `deep` has 9 transitions,
-- with the answers 2 and 1 after 3 and 8 of them, and `pairs` has 7 and 7, after 5 and 7 of
-- 8. The first limit is 1. Beside what is seen stands the charge.
module CA24A.Controls where

open import Kics.Base
open import Kics.Runtime using (Tree; exhausted; cut)
open import CA11J.Rounds using (_answers-within_)
open import CA11J.RoundsStores using (Keeping; list; compressed)
open import CA12A.Controls using (deep)
open import CA17A.Controls using (pairs)
open import CA20I.Counting using (more-counted)
open import CA21A.Counting using (more-countedᶜ; from-list)
open import CA23D.Limited
open import CA23D.Controls using (All-pairs; from; one)
open import CA24A.Declining
open import CA24A.Compared

the : Tree Nat → ⊤ → Tree Nat
the t _ = t

seen-by : Rule → Tree Nat → Keeping → (T C : Nat) → List Event → List (Seen Nat × Nat)
seen-by ρ t h T C es = see-all ρ (the t) 1 tt es (begun (the t) 1 tt h T C)

late-by : Tree Nat → Keeping → (T C : Nat) → List Event → List (Seen Nat × Nat)
late-by t h T C es = see-by (late (the t) 1 tt) es (begun (the t) 1 tt h T C)

stale-by : Tree Nat → Keeping → (T C : Nat) → List Event → List (Seen Nat × Nat)
stale-by t h T C es = see-by (stale (the t) 1 tt T) es (begun (the t) 1 tt h T C)

Both : (Rule → Set) → Set
Both P = P when-ready × P while-able

opaque
  unfolding more-counted more-countedᶜ from-list

  -- Five transitions, and just as many of credit left: the move is made, and the client
  -- comes back with nothing left. Now a second move is declined, and the page is still there.
  Exact-credit : Rule → Keeping → Keeping → Set
  Exact-credit ρ h h′ = seen-by ρ pairs h 5 10 (work 9 ∷ move-to h′ ∷ work 9 ∷ move-to h ∷ one ∷ [])
    ≡ (passed there , 5) ∷ (passed (suspended 5) , 0) ∷ (passed there , 5) ∷ (declined 5 0 , 0) ∷ (passed (answered (7 ∷ []) 7 cut) , 0) ∷ []
  exact-credit : Both λ ρ → All-pairs (Exact-credit ρ)
  exact-credit = ((refl , refl) , (refl , refl)) , ((refl , refl) , (refl , refl))

  -- One less: the first move is declined already.
  One-short : Rule → Keeping → Keeping → Set
  One-short ρ h h′ = seen-by ρ pairs h 5 9 (work 9 ∷ move-to h′ ∷ work 9 ∷ one ∷ [])
    ≡ (passed there , 5) ∷ (declined 5 4 , 0) ∷ (passed there , 0) ∷ (passed (answered (7 ∷ []) 7 cut) , 0) ∷ []
  one-short : Both λ ρ → All-pairs (One-short ρ)
  one-short = ((refl , refl) , (refl , refl)) , ((refl , refl) , (refl , refl))

  -- CA23D's client on the same events: it moves, stops one transition short, and has no page.
  unguarded : All-pairs λ h h′ → from pairs h 5 9 (work 9 ∷ move-to h′ ∷ work 9 ∷ one ∷ [])
    ≡ (there , 5) ∷ (suspended 5 , 0) ∷ (out-of-credit 1 , 4) ∷ (out-of-credit 1 , 0) ∷ []
  unguarded = (refl , refl) , (refl , refl)

  -- A move to the same store isn't free. Three are made, and all later ones are declined.
  Same-store : Rule → Keeping → Set
  Same-store ρ h = seen-by ρ pairs h 5 20 (work 9 ∷ move-to h ∷ work 9 ∷ move-to h ∷ work 9 ∷ move-to h ∷ work 9 ∷ move-to h ∷ move-to h ∷ one ∷ [])
    ≡ (passed there , 5) ∷ (passed (suspended 5) , 0) ∷ (passed there , 5) ∷ (passed (suspended 5) , 0) ∷ (passed there , 5) ∷ (passed (suspended 5) , 0) ∷ (passed there , 5)
    ∷ (declined 5 0 , 0) ∷ (declined 5 0 , 0) ∷ (passed (answered (7 ∷ []) 7 cut) , 0) ∷ []
  same-store : Both λ ρ → Same-store ρ list × Same-store ρ compressed
  same-store = (refl , refl) , (refl , refl)

  -- A page is new work, and costs no credit, but it raises the number: from 5 to 7 here. The
  -- credit of 6 was enough before the page, and isn't after it.
  New-page : Rule → Keeping → Keeping → Set
  New-page ρ h h′ = (seen-by ρ pairs h 5 11 (work 5 ∷ move-to h′ ∷ []) ≡ (passed there , 5) ∷ (passed (suspended 5) , 0) ∷ [])
    × (seen-by ρ pairs h 5 11 (work 5 ∷ one ∷ move-to h′ ∷ one ∷ []) ≡ (passed there , 5) ∷ (passed (answered (7 ∷ []) 7 cut) , 0) ∷ (declined 7 6 , 0) ∷ (passed (answered [] 8 exhausted) , 0) ∷ [])
  new-page : Both λ ρ → All-pairs (New-page ρ)
  new-page = (((refl , refl) , (refl , refl)) , ((refl , refl) , (refl , refl))) , (((refl , refl) , (refl , refl)) , ((refl , refl) , (refl , refl)))

  -- The number 10 for the search of nine transitions, and CA23D's credit of 12. During the
  -- replay the first rule lets the move go, and nobody ever learns that the number is wrong.
  -- The second declines it, since 4 cover the 2 that are missing and not another 10. One
  -- more transition refuses the number: `declined` was no refusal.
  Overrun-ready : Keeping → Keeping → Set
  Overrun-ready h h′ = seen-by when-ready deep h 10 12 (work 8 ∷ move-to h′ ∷ work 8 ∷ work 8 ∷ [])
    ≡ (passed (suspended 2) , 8) ∷ (passed (suspended 10) , 0) ∷ (passed (out-of-credit 6) , 4) ∷ (passed (out-of-credit 6) , 0) ∷ []
  Overrun-able : Keeping → Keeping → Set
  Overrun-able h h′ = seen-by while-able deep h 10 12 (work 8 ∷ move-to h′ ∷ work 8 ∷ move-to h′ ∷ [])
    ≡ (passed (suspended 2) , 8) ∷ (declined 10 4 , 0) ∷ (passed no-such-number , 1) ∷ (passed no-such-number , 0) ∷ []
  overrun : All-pairs Overrun-ready × All-pairs Overrun-able
  overrun = ((refl , refl) , (refl , refl)) , ((refl , refl) , (refl , refl))

  -- With the number 9, which the search has, the same events come to the number.
  its-neighbour : All-pairs λ h h′ → seen-by while-able deep h 9 12 (work 8 ∷ move-to h′ ∷ work 8 ∷ one ∷ [])
    ≡ (passed (suspended 1) , 8) ∷ (declined 9 4 , 0) ∷ (passed there , 1) ∷ (passed (answered [] 9 exhausted) , 0) ∷ []
  its-neighbour = (refl , refl) , (refl , refl)

  -- A good number can be lost by the first rule too, by a move during the replay.
  Second-move : Keeping → Keeping → Set
  Second-move h h′ = (seen-by when-ready pairs h 5 13 (work 5 ∷ move-to h′ ∷ work 4 ∷ move-to h ∷ work 9 ∷ one ∷ [])
      ≡ (passed there , 5) ∷ (passed (suspended 5) , 0) ∷ (passed (suspended 1) , 4) ∷ (passed (suspended 5) , 0) ∷ (passed (out-of-credit 1) , 4) ∷ (passed (out-of-credit 1) , 0) ∷ [])
    × (seen-by while-able pairs h 5 13 (work 5 ∷ move-to h′ ∷ work 4 ∷ move-to h ∷ work 9 ∷ one ∷ [])
      ≡ (passed there , 5) ∷ (passed (suspended 5) , 0) ∷ (passed (suspended 1) , 4) ∷ (declined 5 4 , 0) ∷ (passed there , 1) ∷ (passed (answered (7 ∷ []) 7 cut) , 0) ∷ [])
  second-move : All-pairs Second-move
  second-move = ((refl , refl) , (refl , refl)) , ((refl , refl) , (refl , refl))

  -- A client that can't come to its number has nothing to lose, so its moves aren't declined.
  -- The number 0 costs nothing, so its move is never declined.
  nothing-to-lose : (seen-by while-able deep list 9 5 (work 3 ∷ move-to compressed ∷ work 9 ∷ [])
      ≡ (passed (suspended 6) , 3) ∷ (passed (suspended 9) , 0) ∷ (passed (out-of-credit 7) , 2) ∷ [])
    × (seen-by while-able deep list 0 0 (move-to compressed ∷ one ∷ []) ≡ (passed there , 0) ∷ (passed (answered (2 ∷ []) 3 cut) , 0) ∷ [])
  nothing-to-lose = refl , refl

------------------------------------------------------------------------
-- Wrong on purpose

  -- Too late: `declined` is said, and the page is gone.
  too-late : All-pairs λ h h′ → late-by pairs h 5 9 (work 9 ∷ move-to h′ ∷ work 9 ∷ one ∷ [])
    ≡ (passed there , 5) ∷ (declined 5 4 , 0) ∷ (passed (out-of-credit 1) , 4) ∷ (passed (out-of-credit 1) , 0) ∷ []
  too-late = (refl , refl) , (refl , refl)

  -- The old number: the credit of 6 covers 5, but not the 7 of now.
  old-number : All-pairs λ h h′ → stale-by pairs h 5 11 (work 5 ∷ one ∷ move-to h′ ∷ work 9 ∷ one ∷ [])
    ≡ (passed there , 5) ∷ (passed (answered (7 ∷ []) 7 cut) , 0) ∷ (passed (suspended 7) , 0) ∷ (passed (out-of-credit 1) , 6) ∷ (passed (out-of-credit 1) , 0) ∷ []
  old-number = (refl , refl) , (refl , refl)
