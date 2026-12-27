{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA26S, EXECUTABLE SUPPORT: what is printed for one line of the input. A line is
-- `<task> <e> <m> <t> <b> <c> <fuel> <g> <k>`: the worths less 1, the target, the bounds, a
-- fuel, and k more grants of g each. All tasks but `d` search for the line once.
--
--   o  the prepared numbers and nothing else: the first search
--   c  the count for each of the k + 1 fuels, from the prepared numbers
--   w  the same by walking CA25L's list, which is made once
--   p  the same by walking the points from the prepared numbers, also made once
--   d  the same by the two draws, anew for each fuel
--   u  the update for each of the k grants
module CA26S.Program where

open import Kics.Base
open import Kics.Runtime using (answers)
open import Asking using (_&_)
open import CA12D.Program using (numbers)
open import CA13D.General using (size)
open import CA24G.Runs using (sift)
open import CA25L.Draws using (request₂)
open import CA25L.Enumerate using (line₂)
open import CA26S.Line
open import Agda.Builtin.Char using (Char)
open import Agda.Builtin.String using (String; primStringToList; primShowNat)

shown : Nat → String
shown n = primShowNat n & " "

-- The fuels are fuel, fuel + g, and so on.
each : (Nat → String) → (fuel g k : Nat) → String
each f fuel g zero    = f fuel & "\n"
each f fuel g (suc k) = f fuel & each f (fuel + g) g k

numbers-of : Found → String
numbers-of none              = "none\n"
numbers-of (found x y k j n) = shown x & shown y & shown k & shown j & shown n & "\n"

by-count : (b c : Nat) → Found → (fuel g k : Nat) → String
by-count b c f = each λ fuel → shown (counted b c fuel f)

by-walk : (b c : Nat) → List (Nat × Nat) → (fuel g k : Nat) → String
by-walk b c vs = each λ fuel → shown (size (sift (passes b c fuel) vs))

by-draws : (e m t b c fuel g k : Nat) → String
by-draws e m t b c = each λ fuel → shown (size (answers (request₂ e m t b c fuel)))

pairs : List (Nat × Nat) → String
pairs []             = ""
pairs ((x , y) ∷ vs) = primShowNat x & "," & shown y & pairs vs

told : Update → String
told (behind vs)          = "behind " & pairs vs & ";"
told (ahead vs)           = "ahead " & pairs vs & ";"
told (within-parts u v w) = "parts " & pairs u & "/ " & pairs v & "/ " & pairs w & ";"

by-update : (b c : Nat) → Found → (fuel g k : Nat) → String
by-update b c f fuel g zero    = "\n"
by-update b c f fuel g (suc k) = told (update b c fuel (fuel + g) f) & by-update b c f (fuel + g) g k

respond : Char → Maybe (List Nat) → String
respond 'o' (just (k ∷ g ∷ fuel ∷ c ∷ b ∷ t ∷ m ∷ e ∷ [])) = numbers-of (prepare e m t b c)
respond 'c' (just (k ∷ g ∷ fuel ∷ c ∷ b ∷ t ∷ m ∷ e ∷ [])) = by-count b c (prepare e m t b c) fuel g k
respond 'w' (just (k ∷ g ∷ fuel ∷ c ∷ b ∷ t ∷ m ∷ e ∷ [])) = by-walk b c (line₂ e m t b c) fuel g k
respond 'p' (just (k ∷ g ∷ fuel ∷ c ∷ b ∷ t ∷ m ∷ e ∷ [])) = by-walk b c (points (prepare e m t b c)) fuel g k
respond 'd' (just (k ∷ g ∷ fuel ∷ c ∷ b ∷ t ∷ m ∷ e ∷ [])) = by-draws e m t b c fuel g k
respond 'u' (just (k ∷ g ∷ fuel ∷ c ∷ b ∷ t ∷ m ∷ e ∷ [])) = by-update b c (prepare e m t b c) fuel g k
respond _   _                                              = "not a request\n"

-- The numbers arrive with the last one first.
program : String → String
program line = read (primStringToList line)
  where
  read : List Char → String
  read (task ∷ cs) = respond task (numbers 8 cs [])
  read []          = "not a request\n"
