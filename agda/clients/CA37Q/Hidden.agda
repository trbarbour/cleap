{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA37Q: private definitions of CA36A.Wider and CA37B.Choose. The theorem of this step is that a cheaper search for the
-- guard finds the same pair, and its inductions have to name the parts of the landed one. As in CA18A.Hidden,
-- a macro takes a name out of the body of a public definition, and Agda checks it against the type below. If
-- a landed file changes there, this one fails. With public names it isn't needed.
module CA37Q.Hidden where

open import Kics.Base
open import Kics.Lift using (_>>=_)
open import Kics.Runtime using (_≤_)
open import Agda.Builtin.Reflection using (Name; Term; Arg; arg; abs; Clause; Definition; TC; var; con; def; lam; pat-lam; clause;
  absurd-clause; function; getDefinition; returnTC; typeError; strErr; unify; primShowQName)
open import Agda.Builtin.String using (String; primStringEquality)
open import CA35B.Language
open import CA36A.Wider
open import CA37B.Choose using (Beyond; Route; widen)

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
  pick s []       = typeError (strErr "CA37Q.Hidden: not used there: " ∷ strErr s ∷ [])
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
    the-up-to the-try-pair the-by the-named-or the-found the-unsaid : Term → TC ⊤
    the-up-to    = the (quote decide) ("CA36A.Wider._.by" ∷ "CA36A.Wider.up-to" ∷ [])
    the-try-pair = the (quote decide) ("CA36A.Wider._.by" ∷ "CA36A.Wider.try-pair" ∷ [])
    the-by       = the (quote decide) ("CA36A.Wider._.by" ∷ "CA36A.Wider.try-pair" ∷ "CA36A.Wider._.by" ∷ [])
    the-named-or = the (quote decide) ("CA36A.Wider._.by" ∷ "CA36A.Wider.try-pair" ∷ "CA36A.Wider._.by" ∷ "CA36A.Wider._.named-or" ∷ [])
    the-found    = the (quote decide) ("CA36A.Wider._.by" ∷ "CA36A.Wider._.found" ∷ [])
    the-unsaid   = the (quote widen) ("CA37B.Choose.unsaid" ∷ [])

-- Nothing works at the pair (u , v).
Fails : Condition → (b u v : Nat) → Set
Fails H b u v = H u v ≡ false → No-names (or-pair u v H) b

up-to : {A : Set} {P : Nat → Set} (m : Nat) → ((i : Nat) → i ≤ m → A ⊎ P i) → A ⊎ ((i : Nat) → i ≤ m → P i)
up-to = the-up-to

try-pair : (H : Condition) (b u v : Nat) → u ≤ b → v ≤ u → Single H b ⊎ Fails H b u v
try-pair = the-try-pair

-- What `try-pair` makes of the pair's truth value, and then of the names
by-value : (H : Condition) (b u v : Nat) → u ≤ b → v ≤ u → (h : Bool) → H u v ≡ h → Single H b ⊎ Fails H b u v
by-value = the-by

by-named : (H : Condition) (b u v : Nat) → u ≤ b → v ≤ u → H u v ≡ false → Named (or-pair u v H) b ⊎ No-names (or-pair u v H) b → Single H b ⊎ Fails H b u v
by-named = the-named-or

try-pair-is : (H : Condition) (b u v : Nat) (u≤ : u ≤ b) (v≤ : v ≤ u) → try-pair H b u v u≤ v≤ ≡ by-value H b u v u≤ v≤ (H u v) refl
try-pair-is H b u v u≤ v≤ = refl

-- What `decide` makes of the first pair, and CA37B of the decision
None : Condition → Nat → Set
None H b = (u : Nat) → u ≤ b → (v : Nat) → v ≤ u → Fails H b u v

outcome-of : (H : Condition) (b : Nat) → No-names H b → Single H b ⊎ None H b → Named H b ⊎ Single H b ⊎ Beyond H b
outcome-of = the-found

unsaid : (r : Request) (b : Nat) → No-names (meant r) b → Named (meant r) b ⊎ Single (meant r) b ⊎ Beyond (meant r) b → Route r b
unsaid = the-unsaid
