{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA28T, closed cases with results written by hand, and faulty rules. The query is
-- x + y = 3 with up to four of each: nothing at fuel 5, (3,0) and (0,3) at 6, all four at 7,
-- and the end of the search at 8.
module CA28T.Controls where

open import Kics.Base
open import Kics.Runtime using (Status; cut; exhausted; answers; status)
open import CA23N.Query using (result)
open import CA24H.Even using (Paid; none; ends; whole)
import CA27K.Accept as Append
open import CA27L.Insert using (Edit; insert; apply; nothing-new)
open import CA28T.Accept
open import CA28T.Safe using (module Try)

three : Query
three = adding 3 4 4

private
  a b c d : Nat × Nat
  a = 3 , 0
  b = 2 , 1
  c = 1 , 2
  d = 0 , 3

  -- A reply made from a slice for a limit
  from : Paid → Nat → Message
  from = serve three

  rows : List Message → List (Nat × Nat)
  rows rs = handed [] (heard three nothing-yet rs)

  end : List Message → Held
  end rs = last nothing-yet (heard three nothing-yet rs)

verdicts : List Step → List Verdict
verdicts []                = []
verdicts (step _ d _ ∷ ws) = d ∷ verdicts ws

private
  said : List Message → List Verdict
  said rs = verdicts (heard three nothing-yet rs)

-- All arrives, in order. The new rows go between the two that are here.
in-order : heard three nothing-yet (from none 6 ∷ from ends 7 ∷ from whole 8 ∷ [])
         ≡ step (held ends 7 cut) taken (insert 0 (a ∷ d ∷ [])) ∷ step (held whole 8 cut) taken (insert 1 (b ∷ c ∷ [])) ∷ step (held whole 9 exhausted) no-rows nothing-new ∷ []
in-order = refl

in-order-rows : rows (from none 6 ∷ from ends 7 ∷ from whole 8 ∷ []) ≡ a ∷ b ∷ c ∷ d ∷ []
in-order-rows = refl

-- The middle comes before the ends, and once more after them.
early-middle : (said (from ends 7 ∷ from none 6 ∷ from ends 7 ∷ []) ≡ gap ∷ taken ∷ taken ∷ []) × (rows (from ends 7 ∷ from none 6 ∷ from ends 7 ∷ []) ≡ a ∷ b ∷ c ∷ d ∷ [])
early-middle = refl , refl

-- The middle is delayed until all rows are here, by a patch from nothing. It adds nothing.
late-middle : (said (from none 7 ∷ from ends 7 ∷ []) ≡ taken ∷ stale ∷ []) × ((said (from none 7 ∷ from ends 8 ∷ []) ≡ taken ∷ no-rows ∷ [])
            × ((rows (from none 7 ∷ from ends 8 ∷ []) ≡ a ∷ b ∷ c ∷ d ∷ []) × (end (from none 7 ∷ from ends 8 ∷ []) ≡ held whole 9 exhausted)))
late-middle = refl , refl , refl , refl

-- Every patch arrives twice.
repeated : (said (from none 6 ∷ from none 6 ∷ from ends 7 ∷ from ends 7 ∷ []) ≡ taken ∷ stale ∷ taken ∷ stale ∷ []) × (rows (from none 6 ∷ from none 6 ∷ from ends 7 ∷ from ends 7 ∷ []) ≡ a ∷ b ∷ c ∷ d ∷ [])
repeated = refl , refl

-- As many rows at 7 and at 8, and another status, in both orders
status-alone : (end (from none 7 ∷ from whole 8 ∷ []) ≡ held whole 9 exhausted) × ((end (from none 8 ∷ from whole 7 ∷ []) ≡ held whole 9 exhausted) × (rows (from none 7 ∷ from whole 8 ∷ []) ≡ a ∷ b ∷ c ∷ d ∷ []))
status-alone = refl , refl , refl

-- x + y = 4 fits by its slice.
other-query : said (from none 6 ∷ serve (adding 4 4 4) ends 6 ∷ []) ≡ taken ∷ other ∷ []
other-query = refl

-- Two slices with other names and the same rows: the target 1, which has no middle
no-middle : heard (adding 1 2 2) nothing-yet (serve (adding 1 2 2) none 4 ∷ serve (adding 1 2 2) ends 5 ∷ [])
          ≡ step (held ends 5 exhausted) taken (insert 0 ((1 , 0) ∷ (0 , 1) ∷ [])) ∷ step (held whole 6 exhausted) taken (insert 1 []) ∷ []
no-middle = refl

-- One try isn't always enough: asked with nothing, and the two ends came before the answer.
second-try : (Try.try three 7 nothing-yet (from none 6 ∷ []) ≡ held ends 7 cut) × ((Try.try three 7 (held ends 7 cut) [] ≡ held whole 8 cut) × (Try.try three 7 nothing-yet [] ≡ held whole 8 cut))
second-try = refl , refl , refl

------------------------------------------------------------------------
-- Faulty rules

-- 1. CA27K's client passes over as many rows as it has and appends the others. That is right
-- if new answers come at the end only. Here (0,3) comes twice and (2,1) never.
appended : List (Append.Message Nat (Nat × Nat)) → List (Nat × Nat)
appended rs = Append.handed (Append.heard (λ _ _ → true) Append.trimming 0 Append.nothing-yet rs)

trimming-fails : appended (Append.message 0 0 6 (answers (result 3 4 4 6)) cut ∷ Append.message 0 0 7 (answers (result 3 4 4 7)) cut ∷ []) ≡ a ∷ d ∷ c ∷ d ∷ []
trimming-fails = refl

-- 2. The insertions without a look at their base: a repeated middle comes twice.
insert-all : List (Nat × Nat) → List Message → List (Nat × Nat)
insert-all vs []                          = vs
insert-all vs (patch _ _ _ _ e _ ∷ rs) = insert-all (apply e vs) rs

without-base : (insert-all [] (from none 6 ∷ from ends 7 ∷ from ends 7 ∷ []) ≡ a ∷ b ∷ c ∷ b ∷ c ∷ d ∷ []) × (insert-all [] (from none 6 ∷ from ends 7 ∷ []) ≡ a ∷ b ∷ c ∷ d ∷ [])
without-base = refl , refl

-- 3. "The status that arrives last holds."
last-status : Status → List Message → Status
last-status s []                          = s
last-status _ (patch _ _ _ _ _ s ∷ rs) = last-status s rs

falls-back : (last-status cut (from none 8 ∷ from whole 7 ∷ []) ≡ cut) × (status (result 3 4 4 8) ≡ exhausted)
falls-back = refl , refl

-- 4. Right labels with a wrong row are taken. `vouched` compares the rows and refuses.
forged : Message
forged = patch three ends whole 7 (insert 1 (b ∷ (9 , 9) ∷ [])) cut

forged-row : (said (from none 6 ∷ forged ∷ []) ≡ taken ∷ taken ∷ []) × ((rows (from none 6 ∷ forged ∷ []) ≡ a ∷ b ∷ (9 , 9) ∷ d ∷ []) × ((vouched forged ≡ false) × (vouched (from ends 7) ≡ true)))
forged-row = refl , refl , refl , refl

-- The right rows at a wrong place, and a wrong status
forged-others : (vouched (patch three ends whole 7 (insert 0 (b ∷ c ∷ [])) cut) ≡ false) × (vouched (patch three whole whole 7 nothing-new exhausted) ≡ false)
forged-others = refl , refl
