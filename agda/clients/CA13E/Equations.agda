{-# OPTIONS --safe --cubical-compatible #-}

-- `unfolds f`: the four equations of Link.Translate.Unfolds for the generated program
-- `f`, each by `refl`. They are the only place where a layout meets the program, so a
-- wrong place, argument or callee shows here. The macro checks them one by one and
-- names the one that fails. It isn't trusted: Agda checks the term that it makes.
module CA13E.Equations where

open import Kics.Base
open import Kics.Lift using (_>>=_; _>>_; vArg)
open import Link.Translate using (Unfolds)
open import Agda.Builtin.Reflection
open import Agda.Builtin.String using (String)

private
  -- `λ _ … _ → refl`, with that many arguments.
  refls : Nat → Term
  refls zero    = con (quote refl) []
  refls (suc n) = lam visible (abs "_" (refls n))

  -- The equations in the order of the record's fields: how many arguments, and what fails without it.
  equations : List (Nat × String)
  equations = (2 , "zero: the program at zero isn't the certified arm")
            ∷ (3 , "suc: the program at a successor isn't the certified step, with this function called there on the predecessor")
            ∷ (5 , "choice: a choice in the argument isn't passed on with both sides at the same place")
            ∷ (2 , "failure: a failing argument doesn't fail")
            ∷ []

  unknowns : List (Nat × String) → List (Arg Term)
  unknowns []       = []
  unknowns (_ ∷ es) = vArg unknown ∷ unknowns es

  each : Name → List (Nat × String) → List (Arg Term) → TC ⊤
  each f ((n , what) ∷ es) (arg _ m ∷ ms) =
    catchTC (noConstraints (unify m (refls n))) (inferType m >>= λ equation →
      typeError (strErr "the unfolding of " ∷ nameErr f ∷ strErr " at " ∷ strErr what ∷ strErr "\n" ∷ termErr equation ∷ [])) >>
    each f es ms
  each f _ _ = returnTC tt

  fields-of : Term → List (Arg Term)
  fields-of (con _ as) = visible-only as
    where
    visible-only : List (Arg Term) → List (Arg Term)
    visible-only []                                  = []
    visible-only (a@(arg (arg-info visible _) _) ∷ as) = a ∷ visible-only as
    visible-only (_ ∷ as)                            = visible-only as
  fields-of _ = []

macro
  unfolds : Name → Term → TC ⊤
  unfolds f hole =
    getDefinition (quote Unfolds) >>= λ where
      (record-type c _) →
        inferType hole >>= λ goal → checkType (con c (unknowns equations)) goal >>= λ r →
        each f equations (fields-of r) >> unify hole r
      _ → typeError (strErr "Unfolds isn't a record" ∷ [])
