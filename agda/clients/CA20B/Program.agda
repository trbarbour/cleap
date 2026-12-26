{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA20B, the program whose steps are counted, as a function from a request to what is
-- printed. A request is `<engine><plan><before> <d> <fuel>`:
--
--   engine  a  one walk, with CA19A's rows at the blocks    b  one walk, with CA19B's
--           e  each branch from the root (CA19B's `from-store`)
--           s  the search itself
--           w  what `Work` counts for one walk: looks, prices, calls of the solver
--           v  what it counts for the branches
--   plan    f  `full d`     m  `stem d`     l  `lopsided d`
--   before  n  nothing is decided     l, r  the first key is, as `false` or `true`
--
-- Otherwise the status, how many answers there are, and their sum are printed.
module CA20B.Program where

open import Kics.Base
open import Kics.Runtime
open import Asking using (number ; last ; _&_)
open import CA19B.Plan
open import CA20B.Shared
open import CA20B.Work
open import CA20B.Plans
open import Agda.Builtin.Char using (Char)
open import Agda.Builtin.String using (String ; primStringToList ; primShowNat)

plans : Char → Maybe (Nat → Plan Nat)
plans 'f' = just λ d → full d []
plans 'm' = just λ d → stem d []
plans 'l' = just lopsided
plans _   = nothing

before : Char → Maybe Decisions
before 'n' = just []
before 'l' = just (([] , false) ∷ [])
before 'r' = just (([] , true) ∷ [])
before _   = nothing

shown : Outcome Nat → String
shown (outcome vs s) = how s & " " & sum vs 0 0
  where
  how : Status → String
  how exhausted = "exhausted"
  how cut       = "cut"
  sum : List Nat → Nat → Nat → String
  sum []       n t = primShowNat n & " " & primShowNat t & "\n"
  sum (v ∷ vs) n t = sum vs (suc n) (t + v)

counted : Noted Nat → String
counted (noted _ x y z) = primShowNat x & " " & primShowNat y & " " & primShowNat z & "\n"

perform : Char → Nat → Decisions → Plan Nat → String
perform 'a' f δ p = shown (shared rows-A f δ p)
perform 'b' f δ p = shown (shared rows-B f δ p)
perform 'e' f δ p = shown (from-store f δ p)
perform 's' f δ p = shown (search f δ (tree p))
perform 'w' f δ p = counted (walked rows-B f δ p)
perform 'v' f δ p = counted (each-branch f δ (branches p))
perform _   f δ p = "not a request\n"

program : String → String
program input = read (primStringToList input)
  where
  go : Char → Maybe (Nat → Plan Nat) → Maybe Decisions → List Char → String
  go e (just make) (just δ) cs with number cs
  ... | nothing = "not a request\n"
  ... | just (d , ' ' ∷ ds) with last ds
  ...   | just f  = perform e f δ (make d)
  ...   | nothing = "not a request\n"
  go e (just make) (just δ) cs | just (_ , _) = "not a request\n"
  go _ _ _ _ = "not a request\n"
  read : List Char → String
  read (e ∷ p ∷ d ∷ ' ' ∷ cs) = go e (plans p) (before d) cs
  read _ = "not a request\n"
