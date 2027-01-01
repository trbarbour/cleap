{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA37P, the source programs, and what the generator makes of them. An order pays exactly what is due, with `bundle`. What is due is typed
-- in, or it is the price and a fee, or the customer can still choose whether the fee is due.
module CA37P.Order where

open import Kics.Base
open import Kics.Source
open import Kics.Runtime hiding (run)
open import Kics.Examples
open import Link.Certify
open import Meaning.Demand hiding (join)
open import CA19F.HandOver
open import CA19F.Package using (Offer)
open import CA19F.Queries using (bundle ; R-free)

with-fee : Nat → Nat → Nat → Nat → Pair
with-fee b p e c = bundle b (p + e) c

maybe-fee : Nat → Nat → Nat → Nat → Pair
maybe-fee b p e c = bind t ⇐ (p ⁇ (p + e)) inn bundle b t c

unquoteDecl with-feeᴸ with-feeᴱ R-with-fee = certify R-free (quote with-fee) with-feeᴸ with-feeᴱ R-with-fee
unquoteDecl maybe-feeᴸ maybe-feeᴱ R-maybe-fee = certify R-with-fee (quote maybe-fee) maybe-feeᴸ maybe-feeᴱ R-maybe-fee

-- What a generated offer says of the two
unquoteDecl with-fee-offer = hand-over R-maybe-fee (quote with-fee) with-fee-offer
unquoteDecl maybe-fee-offer = hand-over R-maybe-fee (quote maybe-fee) maybe-fee-offer
