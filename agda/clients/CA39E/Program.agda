{-# OPTIONS --safe --cubical-compatible #-}

-- Executable support. CA37R's regions, order and opening bounds. Each
-- region gets the same grant list separately, to isolate the view.
module CA39E.Program where

open import Kics.Base
open import CA12D.Program using (lines)
open import CA13H.Language using (Var)
open import CA15C.Finite using (size)
open import CA26F.Program using (_&_ ; numbers)
open import CA27F.Union using (Block)
open import CA29D.Forest using (Family)
open import CA30R.Ledger using (Limits ; lowest ; highest ; from-to)
open import CA31E.Resume using (meets)
open import CA32D.Many using (if-gaining)
open import CA36D.Client using (each-region)
open import CA36D.Regions using (regions ; as-family ; plus)
open import CA36R.Program using (Request ; request)
open import CA37G.Packed using (turns ; started)
open import CA37G.Program using (firsts)
open import CA37R.Parts using (blocks-of ; left-by ; sum-of)
open import CA38H.View using (View ; from-ledger ; blank ; place-of ; apart)
open import CA38G.Labels using (single)
open import CA38H.OfBlocks using (counting)
open import CA38H.Program using (after ; before ; with-known ; entries ; served ; no-request)
open import CA39E.Local using (module Restrict ; slots)
open import Agda.Builtin.Char using (Char)
open import Agda.Builtin.String using (String ; primStringToList)

private variable
  j n : Nat

positions : List (Var n) → List Nat
positions [] = []
positions (x ∷ xs) = place-of x ∷ positions xs

-- Setup forces the full view via entries. The additional sweep asks
-- about every unordered pair once, after the same setup.
sweep : View n → List (Var n) → Nat
sweep V [] = 0
sweep {n} V (a ∷ xs) = against a xs + sweep V xs
  where
  against : Var n → List (Var n) → Nat
  against i [] = 0
  against i (b ∷ bs) with apart V (single (place-of i)) (single (place-of b))
  ... | false = against i bs
  ... | true = suc (against i bs)

module _ {j n : Nat} (as : Family (Block j) n) (V : View n) (gs : List (Nat × Nat)) where
  one : Char → List (Var n) → Limits → List Nat
  one mode g k = dispatch mode (meets k)
    where
    local = blocks-of as g
    W = Restrict.local-view (as-family g) V
    l = lowest k
    h = highest k
    view : View (size g) → List Nat
    view U = with-known U (counting U gs l h local) 0 []
    dispatch : Char → Bool → List Nat
    dispatch _ true = []
    dispatch 'P' false = []
    dispatch 'S' false = size (entries W) ∷ []
    dispatch 'R' false = size (entries W) ∷ sweep W (slots (size g)) ∷ []
    dispatch 'V' false = view W
    dispatch 'Z' false = view W ++ entries W
    dispatch 'B' false = view blank
    dispatch _ false = before (turns (firsts gs) (started l h local)) 0 []

  opened : Char → Limits → Limits → List (List (Var n) × Limits) → List Nat
  opened mode w b [] = []
  opened mode w b ((g , k) ∷ rest) =
    let bound = left-by w (plus b (sum-of as rest)) k
        answer = one mode g bound
    in size g ∷ (positions g ++ (lowest bound ∷ highest bound ∷ size answer ∷
       (answer ++ opened mode w (plus b k) rest)))

report : Char → Request → List Nat
report mode (request j n as p b c gs) =
  after (λ ns t k paid → lowest k ∷ highest k ∷ paid ∷
    opened as (from-ledger t) gs mode k (from-to 0 0) (each-region if-gaining ns t (regions t))) as p b c

line : List Char → String
line [] = ""
line (e ∷ cs) with numbers (suc (size cs)) cs
... | nothing = no-request
... | just ns = served (report e) ns

program : String → String
program input = every (lines (primStringToList input))
  where
  every : List (List Char) → String
  every [] = ""
  every (l ∷ ls) = line l & every ls
