{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA31A, EXECUTABLE SUPPORT: what the compiled comparison prints for each line of its
-- input. The verified core doesn't import it. A request is a problem, a way, perhaps answers
-- to the first questions, and five numbers: t, b, c, the solver's budget and the fuel.
--
--   f  the guide's `fit`      j  `joined`      h  `heavy`, with two units of connector
--   c  CA19F.Certified        i  CA19F.Client, only without answers        g  the guide's search
--   y  yes                    n  no
module CA31A.Program where

open import Kics.Base
open import Kics.Runtime
open import Kics.Types using (Natᴸ; Pairᴸ)
open import Asking using (_&_)
open import CA12D.Program using (numbers; lines)
import CA19F.Client as Installed
open import CA19F.Certified using (tree)
open import CA30A.Program using (text; bad)
open import CA31A.Stock hiding (numbers)
open import CA31A.Stock using () renaming (numbers to three)
open import Agda.Builtin.Char using (Char)
open import Agda.Builtin.String using (String; primStringToList)

data Problem : Set where
  fits joins weighs : Problem

data Way : Set where
  certified installed guide : Way

-- What the answers mean is read off the tree of the problem.
module _ (t b c k m : Nat) where

  its-tree : Problem → Tree (Nat × Nat)
  its-tree fits   = tree fit-offer start (three t b c)
  its-tree joins  = tree joined-offer start (three t b c)
  its-tree weighs = tree heavy-offer start (three t b c)

  fresh : Problem → Way → Outcome (Nat × Nat)
  fresh fits   certified = ask-fit k t b c m
  fresh joins  certified = ask-joined k t b c m
  fresh weighs certified = ask-heavy k t b c m
  fresh fits   installed = Installed.ask k m fit-offer start (three t b c)
  fresh joins  installed = Installed.ask k m joined-offer start (three t b c)
  fresh weighs installed = Installed.ask k m heavy-offer start (three t b c)
  fresh fits   guide     = ask fitᴸ t b c m
  fresh joins  guide     = ask joinedᴸ t b c m
  fresh weighs guide     = ask heavyᴸ t b c m

  after : Problem → Decisions → Outcome (Nat × Nat)
  after fits   = fit-after k t b c m
  after joins  = joined-after k t b c m
  after weighs = heavy-after k t b c m

  reply : Problem → Way → List Answer → String
  reply p w         []         = text (fresh p w)
  reply p certified as@(_ ∷ _) = text (after p (answered as (its-tree p)))
  reply p guide     as@(_ ∷ _) = text (search m (answered as (its-tree p)) (its-tree p))
  reply p installed (_ ∷ _)    = bad

problem : Char → Maybe Problem
problem 'f' = just fits
problem 'j' = just joins
problem 'h' = just weighs
problem _   = nothing

way : Char → Maybe Way
way 'c' = just certified
way 'i' = just installed
way 'g' = just guide
way _   = nothing

-- The numbers arrive with the last one first, and the answers too.
respond : Maybe Problem → Maybe Way → List Answer → Maybe (List Nat) → String
respond (just p) (just w) as (just (m ∷ k ∷ c ∷ b ∷ t ∷ [])) = reply t b c k m p w (back as [])
  where
  back : List Answer → List Answer → List Answer
  back []       bs = bs
  back (a ∷ as) bs = back as (a ∷ bs)
respond _ _ _ _ = bad

line : List Char → String
line []           = ""
line (_ ∷ [])     = bad
line (p ∷ w ∷ cs) = split cs []
  where
  split : List Char → List Answer → String
  split ('y' ∷ cs) as = split cs (yes ∷ as)
  split ('n' ∷ cs) as = split cs (no ∷ as)
  split (' ' ∷ cs) as = respond (problem p) (way w) as (numbers 5 (' ' ∷ cs) [])
  split _          as = bad

program : String → String
program input = each (lines (primStringToList input))
  where
  each : List (List Char) → String
  each []       = ""
  each (l ∷ ls) = line l & each ls
