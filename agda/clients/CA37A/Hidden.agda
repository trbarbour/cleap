{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA37A: private definitions of the landed selection. The theorem of this step is about what CA35B and
-- CA36A compute, and its inductions have to name their parts. As in CA18A.Hidden, a macro takes a name out of
-- the body of a public definition, and Agda checks it against the type below. If a landed file changes there,
-- this one fails. With public names it isn't needed.
module CA37A.Hidden where

open import Kics.Base
open import Kics.Lift using (_>>=_)
open import Agda.Builtin.Reflection using (Name; Term; Arg; arg; abs; Clause; Definition; TC; var; con; def; lam; pat-lam; clause;
  absurd-clause; function; getDefinition; returnTC; typeError; strErr; unify; primShowQName)
open import Agda.Builtin.String using (String; primStringEquality)
open import CA34A.Asked using (Question) renaming (Said to Answers)
open import CA35B.Language
open import CA36A.Select

private
  used    : Term → List Name
  used-in : List (Arg Term) → List Name
  used-by : List Clause → List Name
  used (def f as)                  = f ∷ used-in as
  used (con _ as)                  = used-in as
  used (var _ as)                  = used-in as
  used (lam _ (abs _ t))           = used t
  used (pat-lam cs as)             = used-by cs ++ used-in as
  used _                           = []
  used-in []                       = []
  used-in (arg _ t ∷ as)           = used t ++ used-in as
  used-by []                       = []
  used-by (clause _ _ t ∷ cs)      = used t ++ used-by cs
  used-by (absurd-clause _ _ ∷ cs) = used-by cs

  body : Definition → List Name
  body (function cs) = used-by cs
  body _             = []


  pick : String → List Name → TC Name
  pick s []       = typeError (strErr "CA37A.Hidden: not used there: " ∷ strErr s ∷ [])
  pick s (f ∷ fs) = this (primStringEquality (primShowQName f) s)
    where
    this : Bool → TC Name
    this true  = returnTC f
    this false = pick s fs

  the : Name → String → Term → TC ⊤
  the f s hole = getDefinition f >>= λ d → pick s (body d) >>= λ g → unify hole (def g [])

  macro
    the-say the-same the-settling the-try : Term → TC ⊤
    the-say      = the (quote best-list) "CA35B.Language.say"
    the-same     = the (quote tested) "CA35B.Language.same?"
    the-settling = the (quote names?) "CA35B.Language._._.by"
    the-try      = the (quote from-plan) "CA36A.Select.try"

-- A list of answers, from the questions number 0 to n - 1
say : (Nat → Question) → (Nat → Maybe Bool) → Nat → Answers → Answers
say = the-say

same? : Bool → Bool → Bool
same? = the-same

-- What `names?` makes of the result of its test
settling : (H : Condition) (b : Nat) (a : Bool) → tested H b ≡ a → Named H b ⊎ No-names H b
settling = the-settling

-- All exclusions of the list `l`, one after the other
try : (l r : Request) (b : Nat) → No-names (meant r) b → ((a : Statement) → a ∈ l → a ∈ r) → Σ (Plan r b) Works ⊎ None-of l r b
try = the-try

names?-is : (H : Condition) (b : Nat) → names? H b ≡ settling H b (tested H b) refl
names?-is H b = refl
