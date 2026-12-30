{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA36I, two processes that may write rows in different ways. The first one shows some pages
-- in the layout of its policy and seals its text in it. A second one, with any policy, is asked to
-- go on from that text. If it answers in a layout at all (`accepted`), then:
--
--   `one-layout`   it is the layout of the first process;
--   `one-reading`  so the lines of both, one after the other, are read as one list, by the reader of
--                  that layout. The rows are those of one search that never stopped, in order. And
--                  the lines look like those of a process that never stopped.
--
-- Nothing is assumed about the second policy. The search part is CA35I.Whole.in-two.
module CA36I.Sessions where

open import Kics.Base
open import Kics.Bag using (sym; trans; cong)
open import Kics.Runtime
open import CA11J.Rounds using (Request)
open import CA11J.RoundsStores using (Keeping)
open import CA22B.Text using (Symbol)
open import CA22M.Exact using (sum; calls)
open import Saved.Header using (as-stored; within)
open import Saved.Opening using (Queries)
open import Saved.Replies
open import CA35I.Whole using (pages; rows; last-status; last-number; lines-in; text-in; whole; in-one; in-two)
open import CA36I.Layouts
open import CA36I.LayoutsRight
open import CA36I.Envelope
open import CA36I.EnvelopeRight

module _ (R : Row-queries) where
  private Q = queries-of R
  open Queries Q using (Query)

  -- The rows of a reply, as its lines show them
  rows-shown : Layout → Reply Q → List Sign
  rows-shown l r = shown l (rows (lines-in r))

  module _ (P P′ : Policy) (h h′ : Keeping) (first : Nat) (q : Query) (rs rs′ : List Request) (limit : Nat) (text : List Symbol) (ws : List Nat) where
    private
      now = Policy.now P
      one two : Reply Q
      one = reply Q (begin h first q (pages rs))
      two = reply Q (go-on h′ limit as-stored q text (calls ws ++ pages rs′))

    asked-again : Answered P′ Q
    asked-again = answer-in P′ (go-on h′ limit as-stored q (seal now text) (calls ws ++ pages rs′))

    one-layout : (l : Layout) (r : Reply Q) → asked-again ≡ written-in l r → (now ≡ l) × (two ≡ r)
    one-layout l r = accepted-in P′ (λ t → go-on h′ limit as-stored q t (calls ws ++ pages rs′)) now l text r

    one-reading : (l : Layout) (r : Reply Q) (accepted : asked-again ≡ written-in l r)
                → text-in one ≡ just text → within limit text ≡ true → last-number 0 (lines-in one) ≤ sum ws
                → (rows-shown now one ++ rows-shown l r ≡ shown now (answers (whole Q q first (rs ++ rs′))))
                × ((understood now (rows-shown now one ++ rows-shown l r) ≡ just (answers (whole Q q first (rs ++ rs′))))
                × (last-status (last-status cut (lines-in one)) (lines-in r) ≡ status (whole Q q first (rs ++ rs′))))
    one-reading l r accepted e s p = alike , (trans (cong (understood now) alike) (read-back now _) , trans (cong (λ r → last-status (last-status cut (lines-in one)) (lines-in r)) (sym (snd same))) (snd both-parts))
      where
      same = one-layout l r accepted
      both-parts = in-two Q q first h h′ rs rs′ limit text ws e s p
      alike : rows-shown now one ++ rows-shown l r ≡ shown now (answers (whole Q q first (rs ++ rs′)))
      alike = trans (cong (rows-shown now one ++_) (trans (cong (λ l → rows-shown l r) (sym (fst same))) (cong (rows-shown now) (sym (snd same)))))
        (trans (sym (shown-over now (rows (lines-in one)) (rows (lines-in two)))) (cong (shown now) (fst both-parts)))
