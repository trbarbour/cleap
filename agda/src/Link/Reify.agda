{-# OPTIONS --safe --cubical-compatible #-}

-- From a declaration to its source term in Meaning.Demand. The other reader of
-- declarations, Kics.Lift, isn't used to build the term, only its helpers for
-- reading terms and its check on copies.
--
-- The supported fragment is what the language of Meaning.Demand can say. Its
-- `rec` hands the step ONE result for the predecessor. So a declaration is
-- accepted if it recurses at one place at most, on the immediate predecessor,
-- with its other arguments unchanged. Two calls are two evaluations, and one
-- result used twice would be one. The rest is refused by clause.
module Link.Reify where

open import Kics.Base
open import Kics.Source
open import Kics.Lift
open import Meaning.Demand using (Ty; nat; _⊗_; Ctx; ∅; _▸_; here; there; Exp;
  var; zeroᵉ; sucᵉ; pairᵉ; _⁇ᵉ_; failᵉ; bindᵉ; call; rec; ε; _▹_)
open import Agda.Builtin.String using (String)
open import Agda.Builtin.Reflection renaming (primQNameEquality to _==ⁿ_) hiding (var; nat)
import Agda.Builtin.Reflection as R

------------------------------------------------------------------------
-- Refusals

data Reason : Set where
  recurses-twice    : Reason
  recursion-args    : Reason
  not-on-number     : Name → Reason
  no-meaning        : Name → Reason
  unsupported       : String → Reason

because : Reason → List ErrorPart
because recurses-twice    = strErr "it calls itself more than once. The source language has one result for the predecessor, which would make independent evaluations one; share a single call with `bind`" ∷ []
because recursion-args    = strErr "its recursive call must be on the immediate predecessor, with the other arguments unchanged and in their places" ∷ []
because (not-on-number c) = strErr "it matches on " ∷ nameErr c ∷ strErr ", and the source language can only take numbers apart" ∷ []
because (no-meaning f)    = strErr "it uses " ∷ nameErr f ∷ strErr ", which has no entry in the registry" ∷ []
because (unsupported t)   = strErr "this term is not in the source language: " ∷ strErr t ∷ []

Read : Set → Set
Read A = Reason ⊎ A

infixl 1 _>>=ᵒ_
_>>=ᵒ_ : {A B : Set} → Read A → (A → Read B) → Read B
inl r >>=ᵒ k = inl r
inr a >>=ᵒ k = k a

------------------------------------------------------------------------
-- Source syntax as reflected terms

tyTerm : Ty → Term
tyTerm nat     = con (quote nat) []
tyTerm (σ ⊗ τ) = con (quote _⊗_) (vArg (tyTerm σ) ∷ vArg (tyTerm τ) ∷ [])

ctxTerm : Ctx → Term
ctxTerm ∅       = con (quote ∅) []
ctxTerm (Γ ▸ τ) = con (quote _▸_) (vArg (ctxTerm Γ) ∷ vArg (tyTerm τ) ∷ [])

extend : Ctx → List Ty → Ctx
extend Γ []       = Γ
extend Γ (σ ∷ σs) = extend (Γ ▸ σ) σs

expType : List Ty → Ty → Type
expType σs τ = def (quote Exp) (vArg (ctxTerm (extend ∅ σs)) ∷ vArg (tyTerm τ) ∷ [])

con₁ : Name → Term → Term
con₁ c a = con c (vArg a ∷ [])

con₂ : Name → Term → Term → Term
con₂ c a b = con c (vArg a ∷ vArg b ∷ [])

varTerm : Nat → Term
varTerm n = con₁ (quote Exp.var) (position′ n)
  where
  position′ : Nat → Term
  position′ zero    = con (quote here) []
  position′ (suc n) = con₁ (quote there) (position′ n)

------------------------------------------------------------------------
-- Terms

-- What a term may refer to. `vars` gives, for the variables of the clause, their
-- places in the source context; `again`, in the clause of a successor, the
-- variables that a recursive call must be given.
record Scope : Set where
  constructor scope
  field
    self     : Name
    again    : Maybe (List Nat)
    vars     : List (Nat × Nat)
    codes    : List (Name × Ty)
    pairs    : List Name
    meanings : List (Name × Name)
open Scope

place-of : Nat → List (Nat × Nat) → Maybe Nat
place-of x []             = nothing
place-of x ((y , n) ∷ vs) = if x ≡ᵇ y then just n else place-of x vs

-- `d` counts the `bind`s around the term, whose variables are the newest ones on
-- both sides.
reifyVar : Scope → Nat → Nat → Read Term
reifyVar S d x with x <ᵇ d | place-of (x ∸ d) (vars S)
... | true  | _       = inr (varTerm x)
... | false | just n  = inr (varTerm (n + d))
... | false | nothing = inl (unsupported "a variable that no pattern binds")

sameVars : Nat → List Nat → List (Arg Term) → Bool
sameVars d []       []                      = true
sameVars d (x ∷ xs) (arg _ (R.var y []) ∷ as) = (y ≡ᵇ (x + d)) && sameVars d xs as
sameVars d _        _                       = false

-- The result for the predecessor is the newest variable outside the `bind`s.
reifySelf : Scope → Nat → List (Arg Term) → Read Term
reifySelf S d as with again S
... | nothing = inl recursion-args
... | just xs = if sameVars d xs as then inr (varTerm d) else inl recursion-args

data Head : Set where
  isChoice isShare isFailure isFresh isSelf : Head
  isOther : Maybe Name → Head

head : Scope → Name → Head
head S f =
  if f ==ⁿ quote _⁇_ then isChoice else
  if f ==ⁿ quote share then isShare else
  if f ==ⁿ quote failure then isFailure else
  if f ==ⁿ quote fresh then isFresh else
  if f ==ⁿ self S then isSelf else isOther (assoc f (meanings S))

codeOfName : Name → List (Name × Ty) → Read Ty
codeOfName A []             = inl (no-meaning A)
codeOfName A ((B , σ) ∷ cs) = if A ==ⁿ B then inr σ else codeOfName A cs

-- With the type of the bound term, which nothing else gives for a failure.
bindTerm : Ty → Term → Term → Term
bindTerm σ e b = con (quote bindᵉ) (hidden-arg unknown ∷ hidden-arg (tyTerm σ) ∷ vArg e ∷ vArg b ∷ [])
  where
  hidden-arg : Term → Arg Term
  hidden-arg = arg (arg-info hidden (modality relevant quantity-ω))

literal : Nat → Term
literal zero    = con (quote zeroᵉ) []
literal (suc n) = con₁ (quote sucᵉ) (literal n)

reify     : Scope → Nat → Term → Read Term
reifyArgs : Scope → Nat → Term → List (Arg Term) → Read Term

reify S d (R.var x [])     = reifyVar S d x
reify S d (lit (R.nat n))    = inr (literal n)
reify S d (con c [])       =
  if c ==ⁿ quote zero then inr (con (quote zeroᵉ) []) else inl (unsupported "this use of a constructor")
reify S d (con c (arg _ a ∷ [])) =
  if c ==ⁿ quote suc then (reify S d a >>=ᵒ λ aᴱ → inr (con₁ (quote sucᵉ) aᴱ))
  else inl (unsupported "this use of a constructor")
reify S d (con c (arg _ a ∷ arg _ b ∷ [])) =
  if elem c (pairs S)
  then (reify S d a >>=ᵒ λ aᴱ → reify S d b >>=ᵒ λ bᴱ → inr (con₂ (quote pairᵉ) aᴱ bᴱ))
  else inl (unsupported "this use of a constructor")
reify S d (def f as) with head S f | as
... | isChoice  | _ ∷ arg _ a ∷ arg _ b ∷ [] =
  reify S d a >>=ᵒ λ aᴱ → reify S d b >>=ᵒ λ bᴱ → inr (con₂ (quote _⁇ᵉ_) aᴱ bᴱ)
... | isShare   | arg _ (def A []) ∷ _ ∷ arg _ e ∷ arg _ (lam visible (abs x b)) ∷ [] =
  codeOfName A (codes S) >>=ᵒ λ σ →
  reify S d e >>=ᵒ λ eᴱ → reify S (suc d) b >>=ᵒ λ bᴱ → inr (bindTerm σ eᴱ bᴱ)
... | isFailure | []               = inr (con (quote failᵉ) [])
... | isFresh   | _ ∷ arg _ a ∷ [] = reify S d a
... | isSelf    | _                = reifySelf S d as
... | isOther (just fᴱ) | _        = reifyArgs S d (con (quote ε) []) as >>=ᵒ λ asᴱ →
                                     inr (con₂ (quote call) (def fᴱ []) asᴱ)
... | isOther nothing   | _        = inl (no-meaning f)
... | _         | _                = inl (unsupported (describe (def f as)))
reify S d t                = inl (unsupported (describe t))

reifyArgs S d done []             = inr done
reifyArgs S d done (arg _ a ∷ as) = reify S d a >>=ᵒ λ aᴱ → reifyArgs S d (con₂ (quote _▹_) done aᴱ) as

------------------------------------------------------------------------
-- Clauses

occurrences : Name → List Name → Nat
occurrences f []       = zero
occurrences f (g ∷ gs) = if f ==ⁿ g then suc (occurrences f gs) else occurrences f gs

-- The variables that the patterns bind: at their places in the context, the last
-- argument newest, above `extra` further variables. The matched argument's
-- predecessor is the newest but one.
patternVars : Nat → List (Arg Pattern) → List (Nat × Nat)
patternVars extra []                                     = []
patternVars extra (arg _ (R.var x) ∷ ps)                 = (x , (length ps + extra)) ∷ patternVars extra ps
patternVars extra (arg _ (con _ (arg _ (R.var x) ∷ [])) ∷ ps) = (x , 1) ∷ patternVars extra ps
patternVars extra (_ ∷ ps)                               = patternVars extra ps

-- What the recursive call must be given: at each place the variable there, with
-- the predecessor at the matched one.
recursiveArgs : List (Arg Pattern) → List Nat
recursiveArgs ps = map (λ { (x , _) → x }) (patternVars zero ps)

record Globals : Set where
  constructor globals
  field
    typeCodes : List (Name × Ty)
    pairCons : List Name
    known    : List (Name × Name)

-- A clause's own number, from 1, goes with its refusal.
Refused : Set
Refused = Σ Nat λ _ → Reason

at-clause : {A : Set} → Nat → Read A → Refused ⊎ A
at-clause n (inl r) = inl (n , r)
at-clause n (inr a) = inr a

body : Globals → Name → Bool → List (Arg Pattern) → Term → Read Term
body (globals cs ps ms) f step pats t =
  let u     = expandBinds t
      extra = if step then 2 else 0
      S     = scope f (if step then just (recursiveArgs pats) else nothing) (patternVars extra pats) cs ps ms
  in if 1 <ᵇ occurrences f (callees u) then inl recurses-twice else reify S zero u

data Branch : Set where
  zero-branch suc-branch : Branch
  other-branch           : Name → Branch

branch : List (Arg Pattern) → Branch
branch []                     = other-branch (quote zero)
branch (arg _ (con c _) ∷ _)  =
  if c ==ⁿ quote zero then zero-branch else if c ==ⁿ quote suc then suc-branch else other-branch c
branch (_ ∷ ps)               = branch ps

Found : Set
Found = Maybe Term × Maybe Term

-- Coverage is the host's concern: it has accepted the declaration.
branches : Globals → Name → Nat → List Clause → Refused ⊎ Found
branches G f n []                      = inr (nothing , nothing)
branches G f n (absurd-clause _ _ ∷ _) = inl (n , unsupported "an absurd clause")
branches G f n (clause _ ps t ∷ cs) with branch ps | branches G f (suc n) cs
... | other-branch c | _                = inl (n , not-on-number c)
... | _              | inl r            = inl r
... | zero-branch    | inr (z , s)      = at-clause n (body G f false ps t >>=ᵒ λ tᴱ → inr (just tᴱ , s))
... | suc-branch     | inr (z , s)      = at-clause n (body G f true ps t >>=ᵒ λ tᴱ → inr (z , just tᴱ))

-- `arity` arguments, of which the one at place `m`, if any, is matched.
reifyClauses : Globals → Name → Nat → Maybe Nat → List Clause → Refused ⊎ Term
reifyClauses G f arity nothing (clause _ ps t ∷ []) = at-clause 1 (body G f false ps t)
reifyClauses G f arity nothing _                    = inl (1 , unsupported "more than one clause without a match")
reifyClauses G f arity (just m) cs with branches G f 1 cs
... | inl r                 = inl r
... | inr (just z , just s) = inr (con (quote rec) (vArg (varTerm (arity ∸ suc m)) ∷ vArg z ∷ vArg s ∷ []))
... | inr _                 = inl (1 , unsupported "a match without both branches")
