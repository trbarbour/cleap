{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA29T, EXECUTABLE SUPPORT: what the compiled comparison prints for each line of its
-- input. The verified core doesn't import it. A request is three letters for what is asked,
-- the guard and the keys, and then the draws, such as `lad .0,...,1 0`. A draw is a character
-- for each place, as in CA28C.Program: . open, 0 its value was selected, 1 it goes on.
--
--   b  the bill     c  the count of open keys     h  how many of them are hidden
--   l  the least fuel with which the ordinary search ends, from 0 on
--   o  the status of one ordinary search with the bill as fuel
--   q  for the query `wider t u b c`, with the places of x, w and y, and the number t: the
--      bill without the unused draw w, the bill with it, and the least fuel
--
--   guard   a  none    z  only 0 goes on    n  0 doesn't    m  the first draw must have its largest value
--   keys    d  all different    s  every draw has the keys of the first    o  each starts one place later
module CA29T.Program where

open import Kics.Base
open import Kics.Runtime hiding (run)
open import Asking using (_&_)
open import CA12D.Program using (numbers; lines)
open import CA19F.Package using (tree)
open import CA19F.Queries using (wider-offer)
open import CA27O.Controls using (four)
open import CA28C.Price using (ladder)
open import CA28C.Program using (bad; line; place; turned; count; first-made; least)
open import CA29T.Price
open import Agda.Builtin.Char using (Char)
open import Agda.Builtin.String using (String; primStringToList; primShowNat)

Places : Set
Places = List (Maybe Bool)

-- The draws up to the space, the last one first, and what follows from there
words : List Char → Places → List Places → Maybe (List Places × List Char)
words []         ps ws = nothing
words (' ' ∷ cs) ps ws = just (turned ps [] ∷ ws , ' ' ∷ cs)
words (',' ∷ cs) ps ws = words cs [] (turned ps [] ∷ ws)
words (c ∷ cs)   ps ws = by (place c)
  where
  by : Maybe (Maybe Bool) → Maybe (List Places × List Char)
  by nothing  = nothing
  by (just p) = words cs (p ∷ ps) ws

in-order : List Places → List Places → List Places
in-order []       vs = vs
in-order (w ∷ ws) vs = in-order ws (w ∷ vs)

counts : List Places → List Nat
counts []       = []
counts (w ∷ ws) = count w ∷ counts ws

same-rows later-rows : List Nat → Supply → Rows
same-rows  []       s = []
same-rows  (n ∷ ns) s = ladder n s ∷ same-rows ns s
later-rows []       s = []
later-rows (n ∷ ns) s = ladder n s ∷ later-rows ns (left (right s))

rows-for : Char → List Nat → Maybe Rows
rows-for 'd' ns = just (plan ns [])
rows-for 's' ns = just (same-rows ns [])
rows-for 'o' ns = just (later-rows ns [])
rows-for _   ns = nothing

-- The decisions of the later draws are newer.
decide : Rows → List Places → Decisions → Decisions
decide (is ∷ rows) (w ∷ ws) δ = decide rows ws (first-made is w δ)
decide _           _        δ = δ

is-zero : Nat → Bool
is-zero zero    = true
is-zero (suc _) = false

not-so : Bool → Bool
not-so true  = false
not-so false = true

equal : Nat → Nat → Bool
equal zero    zero    = true
equal (suc a) (suc b) = equal a b
equal _       _       = false

guard-for : Char → List Nat → Maybe (List Nat → Bool)
guard-for 'a' ns = just always
guard-for 'z' ns = just λ { [] → true ; (v ∷ _) → is-zero v }
guard-for 'n' ns = just λ { [] → true ; (v ∷ _) → not-so (is-zero v) }
guard-for 'm' []       = just always
guard-for 'm' (n ∷ _) = just λ { (v ∷ []) → equal v n ; _ → true }
guard-for _   ns = nothing

total : List Nat → Nat
total []       = 0
total (n ∷ ns) = n + total ns

shown : Status → String
shown exhausted = "exhausted\n"
shown cut       = "cut\n"

respond : Char → Char → Char → List Places → Maybe (List Nat) → String
respond 'q' _ _ (x ∷ w ∷ y ∷ []) (just (t ∷ [])) =
  primShowNat (bill δ (x-row ∷ y-row ∷ [])) & " " & primShowNat (bill δ rows) & " " & line (least δ (tree wider-offer [] (four t (count w) (count x) (count y))) (total (counts (x ∷ w ∷ y ∷ []))) 0)
  where
  x-row = ladder (count x) (left (left []))
  w-row = ladder (count w) (left (left (right [])))
  y-row = ladder (count y) (left (left (right (right []))))
  rows  = x-row ∷ w-row ∷ y-row ∷ []
  δ     = decide rows (x ∷ w ∷ y ∷ []) []
respond d g k ws (just (_ ∷ [])) = by d (guard-for g (counts ws)) (rows-for k (counts ws))
  where
  by : Char → Maybe (List Nat → Bool) → Maybe Rows → String
  by d (just go) (just rows) = asked d
    where
    δ = decide rows ws []
    T = drawn go (λ vs → vs) rows []
    asked : Char → String
    asked 'b' = line (bill δ rows)
    asked 'c' = line (counted δ rows)
    asked 'h' = line (unseen δ rows)
    asked 'l' = line (least δ T (total (counts ws)) 0)
    asked 'o' = shown (status (search (bill δ rows) δ T))
    asked _   = bad
  by _ _ _ = bad
respond _ _ _ _ _ = bad

program : String → String
program input = each (lines (primStringToList input))
  where
  by : Char → Char → Char → Maybe (List Places × List Char) → String
  by d g k nothing          = bad
  by d g k (just (ws , cs)) = respond d g k (in-order ws []) (numbers 1 cs [])
  each : List (List Char) → String
  each []                               = ""
  each ([] ∷ ls)                        = each ls
  each ((d ∷ g ∷ k ∷ ' ' ∷ cs) ∷ ls)    = by d g k (words cs [] []) & each ls
  each (_ ∷ ls)                         = bad & each ls
