{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA10B, for the compiled case in agda/ca10b: small trees whose parts report
-- when they are evaluated, and clients that ask for more or less of an outcome.
-- `report` is given by the driver. Here it can be any function with that type.
module CA10B.Observe where

open import Kics.Base
open import Kics.Runtime
open import Search.Programs using (tree; up-to)
open import CA10B.Provider
open import CA10B.Lazy using (searchᴾ)
open import Agda.Builtin.Char using (Char; primIsDigit; primCharToNat)
open import Agda.Builtin.Nat using (_-_)
open import Agda.Builtin.String

private
  infixr 5 _&_
  _&_ : String → String → String
  _&_ = primStringAppend

module _ (report : {A : Set} → String → A → A) where

  -- A subtree reports when it is entered, and a value when it is computed.
  at : {A : Set} → String → Tree A → Tree A
  at = report

  leaf : String → Nat → Tree Nat
  leaf s n = at s (ret (report ("=" & s) n))

  -- Two children with two leaves each; and one with a longer way on one side only.
  balanced deep-right deep-left : Tree Nat
  balanced = choice []
    (at "L" (choice (left []) (leaf "LL" 0) (leaf "LR" 1)))
    (at "R" (choice (right []) (leaf "RL" 2) (leaf "RR" 3)))
  deep-right = choice [] (leaf "L" 0) (at "R" (choice (right []) (leaf "RL" 2) (leaf "RR" 3)))
  deep-left  = choice [] (at "L" (choice (left []) (leaf "LL" 0) (leaf "LR" 1))) (leaf "R" 3)

showStatus : Status → String
showStatus exhausted = "exhausted"
showStatus cut       = "cut"

showAll : List Nat → String
showAll []       = ""
showAll (n ∷ ns) = " " & primShowNat n & showAll ns

count : List Nat → Nat
count []       = 0
count (_ ∷ ns) = suc (count ns)

first last : List Nat → String
first []       = " none"
first (n ∷ _)  = " " & primShowNat n
last []           = " none"
last (n ∷ [])     = " " & primShowNat n
last (_ ∷ m ∷ ns) = last (m ∷ ns)

filled : List Nat → String
filled []      = "none"
filled (_ ∷ _) = "some"

-- What the client asks for.
observe-by : Char → Outcome Nat → String
observe-by 's' o = showStatus (status o)
observe-by 'e' o = filled (answers o)
observe-by 'c' o = primShowNat (count (answers o))
observe-by 'f' o = "first" & first (answers o)
observe-by 'l' o = "last" & last (answers o)
observe-by 'a' o = "all" & showAll (answers o)
observe-by 'b' o = showStatus (status o) & showAll (answers o)
observe-by _   o = "?"

-- One line of input: the scheduler, the tree, the observation and the fuel.
program : ({A : Set} → String → A → A) → String → String
program report input = go (primStringToList input)
  where
  number : Char → Nat
  number c = primCharToNat c - 48
  tree-of : Char → Tree Nat
  tree-of 'b' = balanced report
  tree-of 'r' = deep-right report
  tree-of 'l' = deep-left report
  tree-of c   = tree (up-to (number c))
  by : Char → Nat → Tree Nat → Outcome Nat
  by 'R' = λ n t → searchᴿ n [] t
  by 'P' = λ n t → searchᴾ n [] t
  by _   = λ n t → search n [] t
  go : List Char → String
  go (d ∷ t ∷ o ∷ n ∷ _) = observe-by o (by d (number n) (tree-of t)) & "\n"
  go _                   = "?\n"

-- With a `report` that says nothing, the driver's text is known here.
_ : program (λ _ a → a) "Rbb2" ≡ "exhausted 3 2 1 0\n"
_ = refl
_ : program (λ _ a → a) "Lbb2" ≡ "exhausted 0 1 2 3\n"
_ = refl
_ : program (λ _ a → a) "Pbb2" ≡ "exhausted 3 2 1 0\n"
_ = refl
_ : program (λ _ a → a) "Rrb1" ≡ "cut 0\n"
_ = refl
_ : program (λ _ a → a) "R3b3" ≡ "exhausted 0 1 2 3\n"
_ = refl
