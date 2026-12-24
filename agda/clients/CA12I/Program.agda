{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA12I, EXECUTABLE SUPPORT: the measured program, as a function from a request to
-- what is printed. It reaches Agda.Builtin.Strict through CA10F.Program, so no module
-- of the verified core may import it. A request is `<way><join><member><demand> <n> <fuel>`:
--
--   way     i two inserts, the landed search   p one path, used twice   b both states at once
--           l the runtime's list, for reference
--   join    s strict (the runtime's)   w waiting
--   member  those of CA10J.Program, and
--           x  200 long sparse keys      h  one decision at a long key, read 200 times
--           w  a choice at depth n, with 64 more on its left
--   demand  r v 1 as in CA10J.Program    c the tally of CA12I.Count
--
-- No proof is imported.
module CA12I.Program where

open import Kics.Base
open import Kics.Runtime
open import Meaning.Demand using (nat)
open import Asking using (number; last; _&_)
open import CA10D.Trie using (leaf)
open import CA10J.Program using (Work; work; works; joins; Demand; demand; show; counts)
open import CA10J.Searches using (Join; list) renaming (searchBy to search-in)
open import CA12I.Count using (Tally; tally; along)
open import CA12I.Descent
open import CA12I.Workloads
open import Agda.Builtin.Char using (Char)
open import Agda.Builtin.String using (String; primStringToList; primShowNat)

member : Char → Nat → Maybe Work
member 'x' n = just (work nat (sparse n 200))
member 'h' n = just (work nat (again n 200))
member 'w' n = just (work nat (leftward n 65))
member c   n = works c n

Engine : Set₁
Engine = {A : Set} → Join → Nat → Tree A → Outcome A

data Chosen : Set where
  reference : Chosen
  one-trie  : Way → Chosen

chosen : Char → Maybe Chosen
chosen 'l' = just reference
chosen 'i' = just (one-trie inserts)
chosen 'p' = just (one-trie path)
chosen 'b' = just (one-trie at-once)
chosen _   = nothing

engine : Chosen → Engine
engine reference    j n t = search-in list j n t
engine (one-trie w) j n t = searchBy w j n t

showTally : Tally → String
showTally (tally c s v b d q h) =
  primShowNat c & " " & primShowNat s & " " & primShowNat v & " " & primShowNat b & " " & primShowNat d & " " & primShowNat q & " " & primShowNat h & "\n"

perform : Chosen → Join → Work → Demand → Nat → String
perform e j (work τ t) counts fuel = showTally (along fuel leaf t)
perform e j (work τ t) d      fuel = show τ d (λ n → engine e j n t) t fuel

program : String → String
program input = read (primStringToList input)
  where
  with-numbers : Maybe Chosen → Maybe Join → Char → Maybe Demand → Maybe (Nat × List Char) → String
  with-numbers (just e) (just j) m (just d) (just (n , ' ' ∷ cs)) with member m n | last cs
  ... | just x | just fuel = perform e j x d fuel
  ... | _      | _         = "not a request\n"
  with-numbers _ _ _ _ _ = "not a request\n"

  read : List Char → String
  read (e ∷ j ∷ m ∷ d ∷ ' ' ∷ cs) = with-numbers (chosen e) (joins j) m (demand d) (number cs)
  read _                          = "not a request\n"
