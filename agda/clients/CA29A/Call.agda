{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA29A: a generated function of three numbers, called with three numerals. One rule for
-- every such function, whatever it does with the three. It rests on the study's own rule for
-- calls with any number of arguments (Link.Spine). What a client brings is one translation of
-- its function, for any lifted arguments.
module CA29A.Call where

open import Kics.Base
open import Kics.Runtime
open import Kics.Types using (Natᴸ)
open import Link.Correct using (closed-correct)
open import Link.Places using (Translates)
open import Link.Read using (Lifted; observe)
open import Link.Spine using (ε⁺; _▹⁺_; call-of)
open import Meaning.Demand hiding (join)
open import Search.Certificate
open import Search.Programs using (numᴸ)
open import Search.Sources using (numᴱ)
open import Search.UpTo using (numᵗ)

Three : Ctx
Three = ∅ ▸ nat ▸ nat ▸ nat

-- `e` is the generated source term, and `f` the generated program.
module Called {τ : Ty} (e : Exp Three τ) (f : Supply → Natᴸ → Natᴸ → Natᴸ → Lifted τ) where

  source-of : (a b c : Nat) → Exp ∅ τ
  source-of a b c = call e (ε ▹ numᴱ a ▹ numᴱ b ▹ numᴱ c)

  -- The callee has the left part of the supply, as in a generated call.
  program : (a b c : Nat) → Supply → Lifted τ
  program a b c s = f (left s) (numᴸ a) (numᴸ b) (numᴸ c)

  tree : (a b c : Nat) → Tree (Val τ)
  tree a b c = observe τ (program a b c [])

  module _ (fᵗ : Translates e f) where

    -- The rule. The numerals are at the places that the generator would take.
    translated : (a b c : Nat) → Translates (source-of a b c) (program a b c)
    translated a b c s = call-of s (ε⁺ ▹⁺ numᵗ a _ ▹⁺ numᵗ b _ ▹⁺ numᵗ c _) fᵗ

    -- At every fuel each answer is a value of the source, and a complete search has all.
    certified : (a b c fuel : Nat) → Certificate {τ} (source-of a b c) (tree a b c) fuel (search fuel [] (tree a b c))
    certified a b c = certificate (tree a b c) (closed-correct (program a b c) (translated a b c []))
