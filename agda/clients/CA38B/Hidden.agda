{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA38B: four private lemmas of CA35B.Guarded, which hold for any pair behind the test, or for any number that is settled. As in CA37B.Hidden, a
-- macro takes a name out of the body of a public definition, and Agda checks it against the type below.
module CA38B.Hidden where

open import Kics.Base
open import Kics.Lift using (_>>=_)
open import Kics.Runtime hiding (exact; run)
open import Kics.Examples
open import Kics.Types using (Natᴸ; observeNat)
open import Agda.Builtin.Reflection using (Name; Term; Arg; arg; abs; Clause; Definition; TC; var; con; def; lam; pat-lam; clause;
  absurd-clause; function; getDefinition; returnTC; typeError; strErr; unify; primShowQName)
open import Agda.Builtin.String using (String; primStringEquality)
open import Search.Programs using (numᴸ)
open import CA11H.Workload using (minusᴸ; settledᴸ)
open import CA33B.Draws using (rest)
open import CA34A.Bundle using (x-at; y-at; z-at)
open import CA34A.Settled
open import CA35B.Except
open import CA35B.Guarded
open import CA38B.Two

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
  pick s []       = typeError (strErr "CA38B.Hidden: not used there: " ∷ strErr s ∷ [])
  pick s (f ∷ fs) = this (primStringEquality (primShowQName f) s)
    where
    this : Bool → TC Name
    this true  = returnTC f
    this false = pick s fs

  along : List String → Name → TC Name
  along []       f = returnTC f
  along (s ∷ ss) f = getDefinition f >>= λ d → pick s (body d) >>= along ss

  the : Name → List String → Term → TC ⊤
  the f ss hole = along ss f >>= λ g → unify hole (def g [])

  macro
    the-search the-guarded the-apart the-known : Term → TC ⊤
    the-search  = the (quote searched) ("CA35B.Guarded.Search.searched" ∷ [])
    the-guarded = the (quote searched) ("CA35B.Guarded._.behind" ∷ "CA35B.Guarded.guarded" ∷ [])
    the-apart   = the (quote searched) ("CA35B.Guarded._.behind" ∷ "CA35B.Guarded.settled-apart" ∷ [])
    the-known   = the (quote searched) ("CA35B.Guarded._.behind" ∷ "CA35B.Guarded.known" ∷ [])

-- The search of the ordinary test with any pair P behind it, if P's own search is K once the draws are settled
any-behind : (s : Supply) (b t c : Nat) (s₁ s₂ s₃ s₄ s₅ s₆ s₇ : Supply) (P : Pairᴸ) (K : Nat → Nat → Nat → Outcome (Nat × Nat))
           → ((x y z f : Nat) (δ : Decisions) → Settles δ (X s b c) x → Settles δ (Y s b c) y → Settles δ (Z s b c) z → search f δ (observePair P) ≡ K x y z)
           → (fuel : Nat) (δ : Decisions)
           → search fuel δ (observePair (settledᴸ s₁ (minusᴸ s₂ (numᴸ t) ((s₃ +ᴸ ((s₄ +ᴸ X s b c) (sucᴸ ((s₅ +ᴸ Y s b c) (Y s b c))))) ((s₆ +ᴸ Z s b c) ((s₇ +ᴸ Z s b c) (Z s b c))))) P))
           ≡ branches t (rest δ (x-at s) b) (rest δ (y-at s)) (rest δ (z-at s) c) fuel K
any-behind = the-search

guarded : (s : Supply) (p : Pairᴸ) (f : Nat) (δ : Decisions) (a : Natᴸ) (n : Nat) → Settles δ a n
        → search f δ (observePair (unless-zeroᴸ s a p)) ≡ if-apart n (search f δ (observePair p))
guarded = the-guarded

settled-apart : (δ : Decisions) (s : Supply) (a b : Natᴸ) (m n : Nat) → Settles δ a m → Settles δ b n → Settles δ (apartᴸ s a b) (apart m n)
settled-apart = the-apart

known : {A : Set} (k : Nat → Tree A) (a : Natᴸ) (v f : Nat) (δ : Decisions) → Settles δ a v → search f δ (observeNat a >>=ᵀ k) ≡ search f δ (k v)
known = the-known
