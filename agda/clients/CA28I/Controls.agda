{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA28I, small cases with everything seen written by hand. The query `the-deep` of
-- Saved.Controls has 9 transitions, with the answers 2 and 1 after 3 and 8 of them, if the first
-- limit is 1. Beside what is said stand the transitions made again, and the new ones attempted.
module CA28I.Controls where

open import Kics.Base
open import Kics.Runtime using (exhausted; cut)
open import CA11J.Rounds using (_answers-within_)
open import CA11J.RoundsStores using (Keeping; list; compressed)
open import CA20I.Counting using (more-counted)
open import CA21A.Counting using (more-countedᶜ; from-list)
open import CA22B.Text using (Symbol)
open import CA23D.Controls using (All-pairs; one)
open import CA23D.Limited hiding (refused)
open import Saved.Controls using (small; the-deep; mine)
open import Saved.Header using (as-stored; save)
import CA26H.Paged as H
open H using (out-of-pages; open-paged; text-of; _with-pages_)
open import CA28I.Veto
open import CA28I.Compared
open import CA28I.Right using (final)

Shows : Set
Shows = List (Line small) × Maybe (List Symbol)

-- What is said, and the text to store at the end.
run : (credit allowance : Nat) → Keeping → (number : Nat) → Caller small → Maybe Shows
run C P h T k = by (open-paged small C P 60 as-stored the-deep h (save mine 1 T))
  where
  by : H.Opened small the-deep → Maybe Shows
  by (H.refused _) = nothing
  by (H.opened r)  = just (see small k r , text-of small (final small k r))

-- What a wrong client says.
run-by : Way small → (allowance : Nat) → Caller small → Maybe (List (Line small))
run-by f P k = by (open-paged small 0 P 60 as-stored the-deep list (save mine 1 0))
  where
  by : H.Opened small the-deep → Maybe (List (Line small))
  by (H.refused _) = nothing
  by (H.opened r)  = just (see-by small f k r)

stored : Nat → Maybe (List Symbol)
stored T = just (save mine 1 T)

ok : H.Seen Nat → Said Nat
ok = passed

page-to : List Nat → Nat → _ → Said Nat
page-to vs T st = passed (H.passed (answered vs T st))

-- Only pages with an answer, and only those that the search ended or their own quota.
with-answer not-short : Admission Nat
with-answer (H.passed (answered [] _ _)) = false
with-answer (out-of-pages [] _)          = false
with-answer _                            = true
not-short (out-of-pages _ _) = false
not-short _                  = true

infixr 5 _by_then_
_by_then_ : Event → Admission Nat → Caller small → Caller small
e by admit then k = ask e admit λ _ → k

-- It asks for a page again, with a larger quota, for as long as it is vetoed.
insists : (quotas : List Nat) → Caller small
insists []       = done
insists (q ∷ qs) = ask (page (1 answers-within q)) with-answer λ { vetoed → insists qs ; (passed _) → done }

opaque
  unfolding more-counted more-countedᶜ from-list

  -- A page with an answer is vetoed. The same page gives the same answer afterwards, also after a
  -- move to the other store. The allowance is 13 = 5 + 5 + 3, and all of it is used.
  After-a-yield : Keeping → Keeping → Set
  After-a-yield h h′ = (run 6 13 h 3 (work 9 by none then one by none then one by all then done) ≡ just (((ok (H.passed there) , (3 , 0)) ∷ (vetoed , (0 , 5)) ∷ (page-to (1 ∷ []) 8 cut , (0 , 5)) ∷ []) , stored 8))
    × (run 6 13 h 3 (work 9 by none then one by none then move-to h′ by none then work 9 by none then one by all then done)
      ≡ just (((ok (H.passed there) , (3 , 0)) ∷ (vetoed , (0 , 5)) ∷ (ok (H.passed (suspended 3)) , (0 , 0)) ∷ (ok (H.passed there) , (3 , 0)) ∷ (page-to (1 ∷ []) 8 cut , (0 , 5)) ∷ []) , stored 8))
  after-a-yield : All-pairs After-a-yield
  after-a-yield = ((refl , refl) , (refl , refl)) , ((refl , refl) , (refl , refl))

  -- The vetoed page uses all of the allowance. The next one gets nothing, and it may be vetoed
  -- too, at no cost. The text is the one from before both.
  exact-quota : run 0 3 list 0 (one by none then one by all then one by not-short then done) ≡ just (((vetoed , (0 , 3)) ∷ (ok (out-of-pages [] 0) , (0 , 0)) ∷ (vetoed , (0 , 0)) ∷ []) , stored 0)
  exact-quota = refl
  one-more : run 0 6 list 0 (one by none then one by all then done) ≡ just (((vetoed , (0 , 3)) ∷ (page-to (2 ∷ []) 3 cut , (0 , 3)) ∷ []) , stored 3)
  one-more = refl
  one-less : run 0 5 list 0 (one by none then one by all then done) ≡ just (((vetoed , (0 , 3)) ∷ (ok (out-of-pages [] 2) , (0 , 2)) ∷ []) , stored 2)
  one-less = refl

  -- Nothing left from the beginning, vetoed and not.
  none-left : run 0 0 list 0 (one by none then one by none then one by all then done) ≡ just (((vetoed , (0 , 0)) ∷ (vetoed , (0 , 0)) ∷ (ok (out-of-pages [] 0) , (0 , 0)) ∷ []) , stored 0)
  none-left = refl

  -- The last page of the search is vetoed: the search isn't over, and its text is for 8. Then
  -- the page comes again.
  final-page : run 8 1 compressed 8 (work 9 by none then one by none then done) ≡ just (((ok (H.passed there) , (8 , 0)) ∷ (vetoed , (0 , 1)) ∷ []) , stored 8)
  final-page = refl
  final-again : run 8 2 list 8 (work 9 by none then one by none then one by all then done) ≡ just (((ok (H.passed there) , (8 , 0)) ∷ (vetoed , (0 , 1)) ∷ (page-to [] 9 exhausted , (0 , 1)) ∷ []) , stored 9)
  final-again = refl

  -- A caller that looks: no answer after 1, nor after 2 more from the beginning, and then it comes.
  looking : run 0 99 list 0 (insists (1 ∷ 2 ∷ 3 ∷ 4 ∷ [])) ≡ just (((vetoed , (0 , 1)) ∷ (vetoed , (0 , 2)) ∷ (page-to (2 ∷ []) 3 cut , (0 , 3)) ∷ []) , stored 3)
  looking = refl

  -- A page during a replay makes nothing, and may be vetoed all the same.
  during-replay : run 3 9 list 3 (one by none then work 9 by none then done) ≡ just (((vetoed , (0 , 0)) ∷ (ok (H.passed there) , (3 , 0)) ∷ []) , stored 3)
  during-replay = refl

  -- Wrong on purpose. Paid back, an allowance of 3 makes 9. Gone on with, the answer 2 is lost.
  paid-back : run-by (refunding small) 3 (asks small none (one ∷ one ∷ one ∷ [])) ≡ just ((vetoed , (0 , 3)) ∷ (vetoed , (0 , 3)) ∷ (vetoed , (0 , 3)) ∷ [])
  paid-back = refl
  gone-on : run-by (going-on small) 9 (one by none then one by all then done) ≡ just ((vetoed , (0 , 3)) ∷ (page-to (1 ∷ []) 8 cut , (0 , 5)) ∷ [])
  gone-on = refl
