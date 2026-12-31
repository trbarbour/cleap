{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA36M, closed proofs that take the type checker some time. No other module imports this one.
--
-- Two searches of five transitions, written by hand, with the first limit 3. Both begin no yes. Then the one
-- goes on with no yes yes, and the other has no answer left. After two transitions no client can tell them
-- apart. The other one needs all of the credit that is planned with the entry behind 1 and the end.
module CA36M.Closed where

open import Kics.Base
open import Kics.Runtime using (Tree ; ret ; choice ; fail)
open import CA11J.Rounds using (Request ; more)
open import CA11J.RoundsStores using () renaming (Keeping to Store)
open import CA20I.Counting using (more-counted)
open import CA20J.Checkpoint using (all-of-it)
open import CA21A.Counting using (more-countedᶜ ; from-list)
open import CA22B.Text using (Symbol)
open import CA23D.Controls using (All-pairs)
open import CA27Q.Shared as S using ()
open import CA32M.Moving
open import CA34M.Desk using (pages-told)
import CA35M.Right as Exact
open import CA35M.Controls using (yes ; no ; one-each)
open import CA36M.Partial
open import CA36M.Real using (shown ; needs ; Same-until)
open import Saved.Opening using (Queries)
open import Saved.Print using (print-it)

data Which : Set where
  lucky bare : Which

numbers-of : Which → List Nat
numbers-of lucky = 1 ∷ []
numbers-of bare          = 2 ∷ []

which : List Nat → Maybe Which
which (1 ∷ []) = just lucky
which (2 ∷ []) = just bare
which _        = nothing

there-and-back : (q : Which) → which (numbers-of q) ≡ just q
there-and-back lucky = refl
there-and-back bare          = refl

tree-of : Which → Tree Nat
tree-of lucky = choice [] (ret 1) (choice (true ∷ []) (ret 2) (ret 3))
tree-of bare          = choice [] (ret 1) (choice (true ∷ []) fail fail)

both : Queries
both = record { Query = Which ; Answer = Nat ; numbers = numbers-of ; query = which ; back = there-and-back ; tree = tree-of ; print = print-it }

wire : S.Seen both → List Symbol
wire _ = []

-- So many pages come from 1 with this credit.
come : Which → Store → (credit : Nat) → List Request → Nat
come q h C rs = pages-told (Exact.said both wire [] [] q 3 (budget C 99 999 200 1 9) 60 1 h rs)

opaque
  unfolding more more-counted more-countedᶜ from-list

  traces : (shown 3 0 9 (tree-of lucky) ≡ no ∷ yes ∷ no ∷ yes ∷ yes ∷ []) × (shown 3 0 9 (tree-of bare) ≡ no ∷ yes ∷ no ∷ no ∷ no ∷ [])
  traces = refl , refl

  same-until : Same-until 3 2 (tree-of lucky) (tree-of bare) × ((all-of-it 3 (tree-of lucky) ≡ 5) × (all-of-it 3 (tree-of bare) ≡ 5))
  same-until = (refl , (refl , (refl , (refl , refl)))) , (refl , refl)

  -- The credit for one known entry is 6 if the end is known, and 7 if it isn't: the end stops the second page.
  planned-for : (reserve 1 (shown 3 1 1 (tree-of lucky)) nothing (one-each 3) ≡ just 7) × (reserve 1 (shown 3 1 1 (tree-of lucky)) (just 4) (one-each 3) ≡ just 6)
  planned-for = refl , refl

  needed : (needs 3 1 (one-each 3) (tree-of lucky) ≡ 5) × (needs 3 1 (one-each 3) (tree-of bare) ≡ 6)
  needed = refl , refl

  -- At the desk: with 5 all three pages of the one come, and only two of the other. With 6 all come.
  at-the-desk : All-pairs λ h h′ → ((come lucky h 5 (one-each 3) ≡ 3) × (come bare h 5 (one-each 3) ≡ 2)) × ((come lucky h 6 (one-each 3) ≡ 3) × (come bare h 6 (one-each 3) ≡ 3))
  at-the-desk = (((refl , refl) , (refl , refl)) , ((refl , refl) , (refl , refl))) , (((refl , refl) , (refl , refl)) , ((refl , refl) , (refl , refl)))
