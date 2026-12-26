{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA22A, compiled ways back to a saved place. A request of the command line is
--
--   <way><tree> <n> <first> <T> <wanted> <quota>
--
-- a search by rounds of that tree from the limit `first`, brought to the place after T
-- transitions, and then one request there. It prints the answers, and whether anything is
-- left. The tree is built inside the program, and nobody else holds it.
--
--   way    o  CA20J's: a request for T answers within T, and the answers are never looked at
--          s  `back-to`, which drops each answer at once
--          f  as o, but it goes through the list of the old answers first. Wrong on purpose
--          e  as o, and it prints the old answers again. Wrong on purpose
--
--   tree   h  one answer, 0, of price n, beside trees of height 40 that only fail (CA14G.Workloads)
--          c  a complete tree of height n whose leaves are all the answer 1 (the same)
--          k  a complete tree of height n, whose answers are computed and all differ: at the
--             end of each path its first choice comes again (CA17D.Workloads)
--
-- No proof is imported.
module CA22A.Program where

open import Kics.Base
open import Kics.Runtime using (Tree)
open import Asking using (number; last; _&_)
open import CA10F.Program using (showStatus)
open import CA14G.Workloads using (hidden; flood)
open import CA17D.Workloads using (broom; close)
open import CA11J.Rounds
open import CA22A.Replay
open import Agda.Builtin.Char using (Char)
open import Agda.Builtin.String using (String; primStringToList; primShowNat)

values : List Nat → String
values []       = ""
values (v ∷ vs) = primShowNat v & " " & values vs

page : Request → Session Nat → String
page r x = shown (more r x)
  where
  shown : List Nat × Session Nat → String
  shown (vs , y) = values vs & "; " & showStatus (state-of y) & "\n"

ordinary short walked printed : (first : Nat) → Tree Nat → Nat → Request → String
ordinary first t T r = go (more (T answers-within T) (by-rounds first t))
  where
  go : List Nat × Session Nat → String
  go (_ , x) = page r x
short first t T r = page r (back-to first t T)
walked first t T r = go (more (T answers-within T) (by-rounds first t))
  where
  through : List Nat → String → String
  through []       text = text
  through (_ ∷ vs) text = through vs text
  go : List Nat × Session Nat → String
  go (vs , x) = through vs (page r x)
printed first t T r = go (more (T answers-within T) (by-rounds first t))
  where
  go : List Nat × Session Nat → String
  go (vs , x) = values vs & page r x

tree : Char → Maybe (Nat → Tree Nat)
tree 'h' = just (λ n → hidden n 40 [])
tree 'c' = just (λ n → flood n [])
tree 'k' = just (λ n → broom 0 (close n))
tree _   = nothing

way : Char → Maybe ((first : Nat) → Tree Nat → Nat → Request → String)
way 'o' = just ordinary
way 's' = just short
way 'f' = just walked
way 'e' = just printed
way _   = nothing

program : String → String
program input = read (primStringToList input)
  where
  numbers : Nat → List Char → Maybe (List Nat)
  numbers zero       cs = nothing
  numbers (suc zero) cs with last cs
  ... | just n  = just (n ∷ [])
  ... | nothing = nothing
  numbers (suc m) cs with number cs
  ... | just (n , ' ' ∷ ds) = after (numbers m ds)
    where
    after : Maybe (List Nat) → Maybe (List Nat)
    after (just ns) = just (n ∷ ns)
    after nothing   = nothing
  ... | _ = nothing

  go : Maybe ((first : Nat) → Tree Nat → Nat → Request → String) → Maybe (Nat → Tree Nat) → Maybe (List Nat) → String
  go (just f) (just t) (just (n ∷ first ∷ T ∷ k ∷ q ∷ [])) = f first (t n) T (k answers-within q)
  go _        _        _                                   = "not a request\n"

  read : List Char → String
  read (c ∷ w ∷ ' ' ∷ cs) = go (way c) (tree w) (numbers 5 cs)
  read _                  = "not a request\n"
