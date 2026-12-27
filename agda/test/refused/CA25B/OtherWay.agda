{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA25B: the comparison is claimed the other way round, for a query where the sum's
-- keys tell more (`Controls.improves`).
-- expect: UnequalTerms
-- because: Status.exhausted !=
module CA25B.OtherWay where

open import Kics.Base
open import CA20F.Controls using (wider-at)
open import CA20F.Judge using (judge)
open import CA20F.Support using (support)
open import CA20F.Use using (report-on)
open import CA19F.Program using (keys-of)
open import CA25B.Right

accepted : judge (just (keys-of (wider-at 9 3 4 2))) (report-on 99 6 9 (wider-at 9 3 4 2)) ⊑ judge (just (support (wider-at 9 3 4 2))) (report-on 99 6 9 (wider-at 9 3 4 2))
accepted = now-known

wrong : judge (just (support (wider-at 9 3 4 2))) (report-on 99 6 9 (wider-at 9 3 4 2)) ⊑ judge (just (keys-of (wider-at 9 3 4 2))) (report-on 99 6 9 (wider-at 9 3 4 2))
wrong = same-status
