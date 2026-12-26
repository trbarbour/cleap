{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA22O: CA19F and CA20F are taken to tell the same. With fuel for the six keys of
-- the sum CA20F knows the status. CA19F counts nine keys, and doesn't.
-- expect: UnequalTerms
-- because: Verdict.unknown CA20F.Judge.too-little-fuel !=
module CA22O.SameKnowledge where

open import Kics.Base
open import CA19F.Package using (route; tree; quick)
open import CA19F.Queries using (wider-offer)
open import CA20F.Judge using (Verdict)
open import CA20F.Controls using (four)
open import CA20F.Use using (the-sum's; ask-quick)
open import CA22O.Use
open import CA22O.Controls using (from-told)

together : Verdict
together = snd (ask-quick-by 99 6 (indexes true true) the-sum's wider-offer [] (four 4 3 4 2))

accepted : snd (ask-quick 99 6 the-sum's wider-offer [] (four 4 3 4 2)) ≡ together
accepted = refl

wrong : from-told (snd (quick 99 6 (route wider-offer [] (four 4 3 4 2)) (tree wider-offer [] (four 4 3 4 2)))) ≡ together
wrong = refl
