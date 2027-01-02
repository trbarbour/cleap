{-# OPTIONS --safe --cubical-compatible #-}

module CA39I.Controls where

open import Kics.Base
open import Agda.Builtin.String using (String; primStringToList)
open import CA11J.Rounds using (Request; _answers-within_)
open import CA11J.RoundsStores using (list)
open import CA20I.Counting using (more-counted)
open import CA21A.Counting using (more-countedᶜ; from-list)
open import CA35I.Bundles using (Bundle; bundle; numbers-of; bundle-of; there-and-back; tree-of; bundles)
open import CA36I.Envelope using (Row-queries)
open import CA36I.Layouts using (Layout; sum-first; _in-notation_; bare)
open import CA37J.Owner using (Held; nothing-yet; command; as-needed)
open import CA37T.Owner using (the-old)
open import Saved.Opening using (Queries)
open import CA39I.Replay

-- The bundle instance from CA36I.Program, without the driver.
rows : Row-queries
rows = record { Query = Bundle ; numbers = numbers-of ; query = bundle-of ; back = there-and-back
              ; tree = tree-of ; print = Queries.print bundles }

old : Layout
old = sum-first in-notation bare

ask : List Request → End → Plan
ask rs = issue start the-old (command list 90 as-needed nothing rs)

verify : Bundle → Held → Plan → String → Bool
verify q h p s = check rows q 0 old old h p (primStringToList s)

q₁ = bundle 1 4 1
first = ask (1 answers-within 99 ∷ []) (interrupted 1 20)
three = ask (1 answers-within 99 ∷ 9 answers-within 5 ∷ 9 answers-within 99 ∷ []) (interrupted 3 40)
tied = ask (1 answers-within 99 ∷ []) (interrupted 1 29)

checkpoint = fst (run rows q₁ 0 old old nothing-yet (ask (1 answers-within 99 ∷ []) complete))
later-page = ask (9 answers-within 99 ∷ []) (interrupted 2 40)

opaque
  unfolding more-counted more-countedᶜ from-list

  right : verify q₁ nothing-yet first "0,1 | 20 cut\n" ≡ true
  right = refl

  changed : verify q₁ nothing-yet first "0,1 | 19 cut\n" ≡ false
  changed = refl

  intact : verify q₁ nothing-yet three "0,1 | 20 cut\n| 25 cut\n2,0 | 40 exhausted\n" ≡ true
  intact = refl

  missing : verify q₁ nothing-yet three "0,1 | 20 cut\n2,0 | 40 exhausted\n" ≡ false
  missing = refl

  status : verify q₁ nothing-yet first "0,1 | 20 exhausted\n" ≡ false
  status = refl

  one : verify (bundle 2 7 1) nothing-yet tied "4,0 | 29 cut\n" ≡ true
  one = refl

  another : verify (bundle 3 7 0) nothing-yet tied "4,0 | 29 cut\n" ≡ true
  another = refl

  resumed : verify q₁ checkpoint later-page "there\n2,0 | 40 exhausted\n" ≡ true
  resumed = refl
