{-# OPTIONS --cubical-compatible #-}

-- Step CA10D, the isolated driver (run.sh). A request is
--
--     <store> <mode> <tree> <a> <b> <fuel>
--
-- store: `l` the runtime's list, `t` the trie. mode: `a` prints status and answers in
-- order, `f` prints status, number and sum, which forces every answer, and `c`
-- prints the counts of CA10D.Workloads. tree: `u` is `upTo a`; `b` is `bushy a` in a
-- call that is `b` deep; `r` is `reread a b`; `s` searches `bushy a` from `b`
-- different first numbers, one search after another. Its mode `a` prints status and
-- answers of each search in turn, and it has no mode `c`.
module Main where

open import Kics.Base
open import Kics.Runtime
open import Search.Programs using (up-to; tree)
open import Asking using (number; _&_)
open import CA10D.Trie using (leaf)
open import CA10D.Workloads
open import Agda.Builtin.Char using (Char)
open import Agda.Builtin.IO
open import Agda.Builtin.String

{-# FOREIGN GHC import qualified Data.Text.IO as T #-}
postulate interact : (String → String) → IO ⊤
{-# COMPILE GHC interact = T.interact #-}

numbers : Nat → List Char → List Nat
numbers zero    _          = []
numbers (suc k) (' ' ∷ cs) with number cs
... | just (n , ds) = n ∷ numbers k ds
... | nothing       = []
numbers (suc k) _          = []

kind : Char → Maybe Kind
kind 'l' = just list
kind 't' = just trie
kind _   = nothing

grow : Char → Nat → Nat → Maybe (Tree Nat)
grow 'u' a b = just (tree (up-to a))
grow 'b' a b = just (bushy a 0 (deep b))
grow 'r' a b = just (reread a b)
grow _   a b = nothing

ended : Status → String
ended exhausted = "exhausted"
ended cut       = "cut"

listed : List Nat → String
listed []       = "\n"
listed (n ∷ ns) = " " & primShowNat n & listed ns

total : Nat → Nat → List Nat → Nat × Nat
total k s []       = k , s
total k s (n ∷ ns) = total (suc k) (s + n) ns

forced : Status → Nat × Nat → String
forced p (k , s) = ended p & " " & primShowNat k & " " & primShowNat s & "\n"

both-totals : Nat × Nat → Nat × Nat → Nat × Nat
both-totals (k , s) (k′ , s′) = k + k′ , s + s′

many : Kind → Nat → Nat → Nat → Status → Nat × Nat → String
many d a zero    fuel p t = forced p t
many d a (suc b) fuel p t with searchWith d fuel (bushy a b [])
... | outcome vs q = many d a b fuel (both q p) (both-totals t (total 0 0 vs))

-- The pieces in order, with a space between two. It joins neighbours in rounds: joining
-- one piece at a time would copy the text once for each piece. `n` bounds the rounds.
neighbours : List String → List String
neighbours (x ∷ y ∷ xs) = (x & " " & y) ∷ neighbours xs
neighbours xs           = xs

joined : Nat → List String → String
joined _       []       = ""
joined _       (x ∷ []) = x
joined zero    (x ∷ xs) = x & " " & joined zero xs
joined (suc n) xs       = joined n (neighbours xs)

shown : List Nat → List String
shown []       = []
shown (n ∷ ns) = primShowNat n ∷ shown ns

each : Kind → Nat → Nat → Nat → List String
each d a zero    fuel = []
each d a (suc b) fuel = one (searchWith d fuel (bushy a b [])) ∷ each d a b fuel
  where
  one : Outcome Nat → String
  one (outcome vs p) = joined 64 (ended p ∷ shown vs)

counted : Steps → String
counted (steps a b c d e) =
  "lookups " & primShowNat a & " bindings " & primShowNat b & " calls " & primShowNat c & " visited " & primShowNat d & " copied " & primShowNat e & "\n"

respond : Maybe Kind → Char → Char → List Nat → String
respond (just d) 'f' 's' (a ∷ b ∷ fuel ∷ []) = many d a b fuel exhausted (0 , 0)
respond (just d) 'a' 's' (a ∷ b ∷ fuel ∷ []) = joined 64 (each d a b fuel) & "\n"
respond (just d) m   w   (a ∷ b ∷ fuel ∷ []) with grow w a b | m
... | just t | 'a' = printed (searchWith d fuel t)
  where
  printed : Outcome Nat → String
  printed (outcome vs p) = ended p & listed vs
... | just t | 'f' = summed (searchWith d fuel t)
  where
  summed : Outcome Nat → String
  summed (outcome vs p) = forced p (total 0 0 vs)
... | just t | 'c' = counted (count fuel [] leaf t)
... | _      | _   = "not a request\n"
respond _ _ _ _ = "not a request\n"

program : String → String
program input with primStringToList input
... | d ∷ ' ' ∷ m ∷ ' ' ∷ w ∷ cs = respond (kind d) m w (numbers 3 cs)
... | _                          = "not a request\n"

main : IO ⊤
main = interact program
