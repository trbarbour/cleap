{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA18A, the two definitions behind the certificate that can't be named. A proof about
-- the certificate's own reader has to say their names, since one of them needs an induction.
--
--   CA14G.Demand.∈-onto            which position goes where when what is held, the newest
--                                  first, is handed over with the oldest first
--   CA11J.RoundsCertified.pairs    a list of requests as CA14G has it
--
-- Both are private. So a macro takes each name out of the body of a public definition that
-- uses it. Agda checks what the macro returns against the types below, and the equations by
-- computation. If CA14G or CA11J changes there, this file fails.
--
-- With the two names public the macro isn't needed, and nothing else in CA18A changes.
module CA18A.Hidden where

open import Kics.Base
open import Kics.Bag using (_≅_; to)
open import Kics.Lift using (_>>=_)
open import Agda.Builtin.Reflection using (Name; Term; Arg; arg; Abs; abs; Clause; Definition; TC; var; con; def; lam; pat-lam; pi; clause;
  absurd-clause; function; getDefinition; returnTC; typeError; strErr; unify; primShowQName)
open import Agda.Builtin.String using (String; primStringEquality)
open import CA11F.Machine using (onto)
open import CA14G.Demand using (requests-behind)
open import CA11J.Rounds using (Request; _answers-within_)
open import CA11J.RoundsCertified using (accounted)

private variable
  A : Set
  v : A

private
  -- The functions that a term uses, as far as clauses, applications and lambdas go.
  used     : Term → List Name
  used-in  : List (Arg Term) → List Name
  used-by  : List Clause → List Name
  used (def f as)               = f ∷ used-in as
  used (con _ as)               = used-in as
  used (var _ as)               = used-in as
  used (lam _ (abs _ t))        = used t
  used (pat-lam cs as)          = used-by cs ++ used-in as
  used _                        = []
  used-in []                    = []
  used-in (arg _ t ∷ as)        = used t ++ used-in as
  used-by []                    = []
  used-by (clause _ _ t ∷ cs)   = used t ++ used-by cs
  used-by (absurd-clause _ _ ∷ cs) = used-by cs

  body : Definition → List Name
  body (function cs) = used-by cs
  body _             = []

  pick : String → List Name → TC Name
  pick s []       = typeError (strErr "CA18A.Hidden: not used there: " ∷ strErr s ∷ [])
  pick s (f ∷ fs) = this (primStringEquality (primShowQName f) s)
    where
    this : Bool → TC Name
    this true  = returnTC f
    this false = pick s fs

  -- The definition of that name in the body of another one.
  inside : Name → String → TC Name
  inside f s = getDefinition f >>= λ d → pick s (body d)

  macro
    the-onto : Term → TC ⊤
    the-onto hole = inside (quote requests-behind) "CA14G.Demand.handed" >>= λ h →
      inside h "CA14G.Demand.∈-onto" >>= λ f → unify hole (def f [])
    the-pairs : Term → TC ⊤
    the-pairs hole = inside (quote accounted) "CA11J.RoundsCertified.pairs" >>= λ f → unify hole (def f [])

landed-pairs : List Request → List (Nat × Nat)
landed-pairs = the-pairs

pairs-none : landed-pairs [] ≡ []
pairs-none = refl

pairs-more : (k q : Nat) (rs : List Request) → landed-pairs (k answers-within q ∷ rs) ≡ (k , q) ∷ landed-pairs rs
pairs-more k q rs = refl

landed-onto : (vs ys : List A) → v ∈ onto vs ys ≅ (v ∈ vs) ⊎ (v ∈ ys)
landed-onto = the-onto

onto-none : (ys : List A) (m : v ∈ ys) → to (landed-onto [] ys) m ≡ inr m
onto-none ys m = refl

-- The newest one goes over in front of those that went before.
onto-step : {x : A} {vs ys : List A} → (v ∈ vs) ⊎ (v ∈ (x ∷ ys)) → (v ∈ (x ∷ vs)) ⊎ (v ∈ ys)
onto-step (inl a)       = inl (inr a)
onto-step (inr (inl e)) = inl (inl e)
onto-step (inr (inr b)) = inr b

onto-more : (x : A) (vs ys : List A) (m : v ∈ onto vs (x ∷ ys)) → to (landed-onto (x ∷ vs) ys) m ≡ onto-step {vs = vs} {ys = ys} (to (landed-onto vs (x ∷ ys)) m)
onto-more x vs ys m with to (landed-onto vs (x ∷ ys)) m
... | inl a       = refl
... | inr (inl e) = refl
... | inr (inr b) = refl
