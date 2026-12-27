{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA30A, EXECUTABLE SUPPORT: what the compiled comparison prints for each line of its
-- input. The verified core doesn't import it. A request is a way to ask, perhaps some
-- decisions, and six numbers: the parcel of `Caller` (t a b c), the budget and the fuel.
--
--   c  CA19F.Certified, fresh without decisions and otherwise after them
--   i  CA19F.Client       n  CA19F.Improved       both only without decisions
--   o  the ordinary search
--
-- There is a digit for each key of the draws, in their order: 0 is open, 1 for the first side
-- and 2 for the other one. The reply is the status and the list.
module CA30A.Program where

open import Kics.Base
open import Kics.Runtime using (Outcome; outcome; Status; exhausted; cut; ID; Decisions; ident; left; right; search)
open import Meaning.Demand using (Ctx)
open import Asking using (_&_)
open import CA12D.Program using (numbers; lines)
import CA19F.Client as Client
import CA19F.Improved as Improved
open import CA19F.Certified using (tree)
open import CA30A.Caller
open import Agda.Builtin.Char using (Char)
open import Agda.Builtin.String using (String; primStringToList; primShowNat)

letter : Status → String
letter exhausted = "e"
letter cut       = "c"

listed : List (Nat × Nat) → String
listed []             = "\n"
listed ((x , y) ∷ xs) = " (" & primShowNat x & "," & primShowNat y & ")" & listed xs

text : Outcome (Nat × Nat) → String
text (outcome xs s) = letter s & listed xs

bad : String
bad = "not a request\n"

-- The keys of `upTo` at a supply, as in Kics.Examples, and those of the three draws
keys-upTo : List Bool → Nat → List ID
keys-upTo s zero    = []
keys-upTo s (suc n) = ident s ∷ keys-upTo (left (right s)) n

keys : Nat → Nat → Nat → List ID
keys a b c = keys-upTo (left (left [])) a ++ (keys-upTo (left (left (right []))) b ++ keys-upTo (left (left (right (right [])))) c)

module _ (t a b c k m : Nat) where

  fresh : Char → String
  fresh 'c' = text (ask-stamps [] k m t a b c)
  fresh 'i' = text (Client.ask k m stamps-offer [] (arguments t a b c))
  fresh 'n' = text (Improved.ask k m stamps-offer [] (arguments t a b c))
  fresh 'o' = text (search m [] (tree stamps-offer [] (arguments t a b c)))
  fresh _   = bad

  later : Char → Decisions → String
  later 'c' δ = text (ask-stamps-after [] k m t a b c δ)
  later 'o' δ = text (search m δ (tree stamps-offer [] (arguments t a b c)))
  later _   δ = bad

  -- One digit for each key
  read : Char → List Char → List ID → Decisions → String
  read w []         []       δ = later w δ
  read w ('0' ∷ ds) (i ∷ is) δ = read w ds is δ
  read w ('1' ∷ ds) (i ∷ is) δ = read w ds is ((i , false) ∷ δ)
  read w ('2' ∷ ds) (i ∷ is) δ = read w ds is ((i , true) ∷ δ)
  read _ _          _        _ = bad

  asked : Char → List Char → String
  asked w [] = fresh w
  asked w ds = read w ds (keys a b c) []

-- The numbers arrive with the last one first.
respond : Char → List Char → Maybe (List Nat) → String
respond w ds (just (m ∷ k ∷ c ∷ b ∷ a ∷ t ∷ [])) = asked t a b c k m w ds
respond _ _  _                                   = bad

line : List Char → String
line []       = ""
line (w ∷ cs) = split cs []
  where
  back : List Char → List Char → List Char
  back []       ds = ds
  back (c ∷ cs) ds = back cs (c ∷ ds)
  split : List Char → List Char → String
  split []         ds = bad
  split (' ' ∷ cs) ds = respond w (back ds []) (numbers 6 (' ' ∷ cs) [])
  split (c ∷ cs)   ds = split cs (c ∷ ds)

program : String → String
program input = each (lines (primStringToList input))
  where
  each : List (List Char) → String
  each []       = ""
  each (l ∷ ls) = line l & each ls
