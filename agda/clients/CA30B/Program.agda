{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA30B, EXECUTABLE SUPPORT: what the compiled comparison prints for each line of its
-- input. The verified core doesn't import it. A request is a query, a question, perhaps
-- some decisions, and four numbers: the target, two bounds and the fuel.
--
--   p t b c  `both-after`      o t b c  `one-after`      s t 0 0  `spare-after`
--   d t b 0  CA19F's `weighed`    b t b c  CA19F's `bundle`    c t b c  CA11H's `change`
--   x t 0 0  CA29S's `crossed`    r t b 0  its `kept-and-read`    k t b 0  its `kept-only`
--
--   f  the status of the ordinary search     g  that of the guard alone
--   w  is there a witness?
--
-- The decisions are written as in CA28O.Program.
module CA30B.Program where

open import Kics.Base
open import Kics.Runtime using (Status; Decisions; status; search)
open import Search.Programs using (numᴸ)
open import Asking using (_&_)
open import CA12D.Program using (numbers; lines)
open import CA19F.Package using (Route; hints-for; plain; route)
open import CA19F.Queries using (change-offer; bundle-offer; weighed-offer)
open import CA27B.Right using (guard-at)
open import CA28O.Program using (bad; letter; decide-by; keys-in)
open import CA29S.Program using (answer)
open import CA29S.Queries using (crossed-offer; kept-and-read-offer; kept-only-offer)
open import CA29S.Weighed using (weighed-args)
open import CA30B.Controls using (args; witnessed?)
open import CA30B.Guard using (alone)
open import CA30B.Queries
open import Agda.Builtin.Char using (Char)
open import Agda.Builtin.String using (String; primStringToList)

reply : Char → Nat → Decisions → Route → String
reply 'f' m δ (hints-for t P) = letter (status (search m δ (guard-at t P))) & "\n"
reply 'g' m δ (hints-for t P) = letter (status (search m δ (alone t P))) & "\n"
reply 'w' m δ r               = answer (witnessed? δ r)
reply _   _ _ _               = bad

asked : Char → Nat → List Char → Route → String
asked w m ds r = by (decide-by ds (keys-in r))
  where
  by : Maybe Decisions → String
  by nothing  = bad
  by (just δ) = reply w m δ r

-- The numbers arrive with the last one first.
respond : Char → Char → List Char → Maybe (List Nat) → String
respond q w ds (just (m ∷ c ∷ b ∷ t ∷ [])) = by q
  where
  by : Char → String
  by 'p' = asked w m ds (route both-after-offer [] (args t b c))
  by 'o' = asked w m ds (route one-after-offer [] (args t b c))
  by 's' = asked w m ds (route spare-after-offer [] (tt , numᴸ t))
  by 'd' = asked w m ds (route weighed-offer [] (weighed-args b t))
  by 'b' = asked w m ds (route bundle-offer [] (args b t c))
  by 'c' = asked w m ds (route change-offer [] (args t b c))
  by 'x' = asked w m ds (route crossed-offer [] (tt , numᴸ t))
  by 'r' = asked w m ds (route kept-and-read-offer [] (weighed-args b t))
  by 'k' = asked w m ds (route kept-only-offer [] (weighed-args b t))
  by _   = bad
respond _ _ _ _ = bad

line : List Char → String
line []           = ""
line (q ∷ [])     = bad
line (q ∷ w ∷ cs) = split cs []
  where
  -- The digits come back in their order.
  back : List Char → List Char → List Char
  back []       ds = ds
  back (c ∷ cs) ds = back cs (c ∷ ds)
  split : List Char → List Char → String
  split []         ds = bad
  split (' ' ∷ cs) ds = respond q w (back ds []) (numbers 4 (' ' ∷ cs) [])
  split (c ∷ cs)   ds = split cs (c ∷ ds)

program : String → String
program input = each (lines (primStringToList input))
  where
  each : List (List Char) → String
  each []       = ""
  each (l ∷ ls) = line l & each ls
