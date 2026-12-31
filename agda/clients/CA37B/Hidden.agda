{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA37B: three private lemmas of CA35B.Run. They speak about a condition or about the loops, and CA35B
-- uses them for requests only. As in CA18A.Hidden, a macro takes a name out of the body of a public
-- definition, and Agda checks it against the type below. If the landed file changes there, this one fails.
-- With public names it isn't needed.
module CA37B.Hidden where

open import Agda.Builtin.Nat using (_-_; _==_)
open import Kics.Base
open import Kics.Lift using (_>>=_)
open import Kics.Runtime hiding (exact; run)
open import Agda.Builtin.Reflection using (Name; Term; Arg; arg; abs; Clause; Definition; TC; var; con; def; lam; pat-lam; clause;
  absurd-clause; function; getDefinition; returnTC; typeError; strErr; unify; primShowQName)
open import Agda.Builtin.String using (String; primStringEquality)
open import CA11H.Direct using (when)
open import CA33B.Draws using (rest)
open import CA34A.Asked using (names-at)
open import CA34A.Bundle using (x-at; y-at; z-at)
open import CA35B.Guarded using (branches; if-apart)
open import CA35B.Language
open import CA35B.Rows using (Of; wanted)
open import CA35B.Run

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
  pick s []       = typeError (strErr "CA37B.Hidden: not used there: " ∷ strErr s ∷ [])
  pick s (f ∷ fs) = this (primStringEquality (primShowQName f) s)
    where
    this : Bool → TC Name
    this true  = returnTC f
    this false = pick s fs

  -- From one body to the next
  along : List String → Name → TC Name
  along []       f = returnTC f
  along (s ∷ ss) f = getDefinition f >>= λ d → pick s (body d) >>= along ss

  the : Name → List String → Term → TC ⊤
  the f ss hole = along ss f >>= λ g → unify hole (def g [])

  macro
    the-rows the-ended the-apart : Term → TC ⊤
    the-rows  = the (quote run-right) ("CA35B.Run.tested-rows" ∷ [])
    the-ended = the (quote ends) ("CA35B.Run._.by" ∷ "CA35B.Run.branches-ended" ∷ [])
    the-apart = the (quote ends) ("CA35B.Run._.by" ∷ "CA35B.Run.if-apart-ended" ∷ [])

-- Names for the condition M, and a test behind them for the rest of H
tested-rows : (s : Supply) (H M g : Condition) (b t c fuel : Nat) (n : Named M b)
            → ((x y : Nat) → (M x y && g x y) ≡ H x y)
            → (K : Nat → Nat → Nat → Outcome (Nat × Nat)) → ((x y z : Nat) → Of (when (g x y) ((x + y , z) ∷ [])) (K x y z))
            → Of (wanted H b t c) (branches t (rest (names-at s b c (list n)) (x-at s) b) (rest (names-at s b c (list n)) (y-at s)) (rest (names-at s b c (list n)) (z-at s) c) fuel K)
tested-rows = the-rows

-- Fuel that ends the loops
branches-ended : {A : Set} (δ : Decisions) (s₁ s₂ s₃ : Supply) (b t c fuel : Nat) (K : Nat → Nat → Nat → Outcome A) → ((x y z : Nat) → Exhausted (status (K x y z)))
               → (b + (b + (c + 0))) ≤ fuel → Exhausted (status (branches t (rest δ s₁ b) (rest δ s₂) (rest δ s₃ c) fuel K))
branches-ended = the-ended

if-apart-ended : {A : Set} (n : Nat) (o : Outcome A) → Exhausted (status o) → Exhausted (status (if-apart n o))
if-apart-ended = the-apart
