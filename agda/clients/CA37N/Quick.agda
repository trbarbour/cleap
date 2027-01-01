{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA37N, what computes, second part: CA34T's reader and CA36N's strict one, where each reference is followed in the tree and not along the
-- list. The tree is made once for a text, and only if a reference needs it. The format, the decoder and the refusals are as they were.
module CA37N.Quick where

open import Kics.Base
open import Kics.Runtime using (Decisions)
open import CA14C.Program using (map)
open import CA22B.Text using (Symbol)
open import CA32I.Saved using (Code ; Here ; same-plan)
import CA33I.Together as Several
open Several using (bundle ; header ; Spot ; Unfit)
open import CA34N.Restore using (same-run)
open import CA34T.Once using (Reference ; Shared ; Refusal ; unfit ; dangling ; joined ; followed ; decode ; this-version)
open import CA35T.Canonical using (Fault ; refused ; other-form)
open import CA36N.OnePass using (How ; Form ; in-form ; another ; nowhere ; form-of ; as-it-is)
open import CA37N.Places

private variable
  A : Set

resolved-in : Places A → List Reference → Refusal ⊎ List (Maybe A)
resolved-in t []             = inr []
resolved-in t (nothing ∷ is) = joined nothing (resolved-in t is)
resolved-in t (just i ∷ is)  = followed i (fetch t i) (resolved-in t is)

-- CA34T's `resolved`
resolved-quickly : List A → List Reference → Refusal ⊎ List (Maybe A)
resolved-quickly xs is = resolved-in (places xs) is

module _ (c : Code) (f : Nat) (δ : Decisions) {B : Set} (g : Maybe (Here c f δ) → B) where

  ----------------------------------------------------------------------
  -- CA34T's reader, which takes other forms too

  behind-quickly : Unfit ⊎ List (Maybe (Here c f δ)) → List Reference → Refusal ⊎ List (Maybe B)
  behind-quickly (inl r)  is = inl (unfit r)
  behind-quickly (inr hs) is = resolved-quickly (map g hs) is

  known-quickly : Maybe Shared → Refusal ⊎ List (Maybe B)
  known-quickly nothing                                      = inl (unfit Several.malformed)
  known-quickly (just (bundle (header v d h ε) zs , is)) = behind-quickly (Several.compared c f δ (v == this-version) (same-plan c d) (same-run f δ h ε) zs) is
    where open import Agda.Builtin.Nat using (_==_)

  seen-quickly : List Symbol → Refusal ⊎ List (Maybe B)
  seen-quickly text = known-quickly (decode text)

  ----------------------------------------------------------------------
  -- CA36N's, which takes only the one form

  module _ (how : How) where

    answered-quickly : List (Maybe (Here c f δ)) → List Reference → Form → Fault ⊎ List (Maybe B)
    answered-quickly hs is (nowhere i) = inl (refused (dangling i))
    answered-quickly hs is another     = inl other-form
    answered-quickly hs is in-form     = as-it-is how c f δ g (resolved-quickly (map g hs) is)

    if-fit-quickly : List Spot → List Reference → Unfit ⊎ List (Maybe (Here c f δ)) → Fault ⊎ List (Maybe B)
    if-fit-quickly zs is (inl r)  = inl (refused (unfit r))
    if-fit-quickly zs is (inr hs) = answered-quickly hs is (form-of how zs is)

    of-shared-quickly : Maybe Shared → Fault ⊎ List (Maybe B)
    of-shared-quickly nothing                                      = inl (refused (unfit Several.malformed))
    of-shared-quickly (just (bundle (header v d h ε) zs , is)) = if-fit-quickly zs is (Several.compared c f δ (v == this-version) (same-plan c d) (same-run f δ h ε) zs)
      where open import Agda.Builtin.Nat using (_==_)

    strictly-quickly : List Symbol → Fault ⊎ List (Maybe B)
    strictly-quickly text = of-shared-quickly (decode text)
