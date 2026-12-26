{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA23G, EXECUTABLE SUPPORT: what the compiled comparison prints for each line of its
-- input. The verified core doesn't import it. A request is a query, a way, what is asked,
-- and four numbers: the width n of a block, how many blocks m come before it, the fuel,
-- and how many answers q, such as `wra 10 0 10 1`.
--
--   w  n different keys, no condition     l  all n bits are true, so the last row is the only one
--   z  no solution     r  each key twice     d  the first key was decided to be true
--   p  m blocks without a solution, behind conditionals, and then the block of `w`
--   g  m blocks with one solution each, and then the block of `w`
--
--   s  the search     o  CA19B's solver     r  the reader
--   e  the control: the solver's list, turned round twice     b  the control: turned round once
--   a  the answers     t  the status
--   n  the answers behind the first q, at most q (o and r only)
--   c  the steps of the solver by `Cost.solver-dives`, for all blocks together (r only)
module CA23G.Program where

open import Kics.Base
open import Kics.Runtime using (ID ; Decisions ; Status ; exhausted ; cut ; Outcome ; answers ; status ; search)
open import Asking using (_&_)
open import CA12D.Program using (numbers ; lines)
open import CA14C.Program hiding (program)
open import CA19B.Plan
open import CA19B.Told using (told)
open import CA23G.Cursor
open import CA23G.Reader
open import CA23G.Cost using (solver-dives)
open import CA23G.Controls using (key-no ; keys-from ; all-true ; turned ; twice-turned)
open import Agda.Builtin.Char using (Char)
open import Agda.Builtin.String using (String ; primStringToList ; primShowNat)

bad : String
bad = "not a request\n"

------------------------------------------------------------------------
-- The queries

bits : (n : Nat) → Bits n → List Bool
bits zero    _       = []
bits (suc n) (b , ρ) = b ∷ bits n ρ

-- Each key at two places, one behind the other
twice-each : (k n : Nat) → Keys n
twice-each k zero          = tt
twice-each k (suc zero)    = key-no k , tt
twice-each k (suc (suc n)) = key-no k , key-no k , twice-each (suc k) n

never-true : (n : Nat) → Guards n
never-true zero    = bit true ≐ bit false ∷ []
never-true (suc n) = var (inl tt) ≐ bit true ∷ var (inl tt) ≐ bit false ∷ []

over : (n : Nat) → Keys n → Guards n → Plan (List Bool)
over n ks gs = block n ks gs (bits n)

behind : (m : Nat) → Nat → Plan (List Bool) → Plan (List Bool) → Plan (List Bool)
behind zero    k p q = q
behind (suc m) k p q = split (key-no k) p (behind m (suc k) p q)

record Query : Set where
  constructor query
  field
    before : Decisions
    plan   : Plan (List Bool)

query-of : Char → (n m : Nat) → Maybe Query
query-of 'w' n m = just (query [] (over n (keys-from 0 n) []))
query-of 'l' n m = just (query [] (over n (keys-from 0 n) (all-true n)))
query-of 'z' n m = just (query [] (over n (keys-from 0 n) (never-true n)))
query-of 'r' n m = just (query [] (over n (twice-each 0 n) []))
query-of 'd' n m = just (query ((key-no 0 , true) ∷ []) (over n (keys-from 0 n) []))
query-of 'p' n m = just (query [] (behind m n (over n (keys-from 0 n) (never-true n)) (over n (keys-from 0 n) [])))
query-of 'g' n m = just (query [] (behind m n (over n (keys-from 0 n) (all-true n)) (over n (keys-from 0 n) [])))
query-of _   n m = nothing

------------------------------------------------------------------------
-- What is printed

showStatus : Status → String
showStatus exhausted = "exhausted\n"
showStatus cut       = "cut\n"

shown-bits : List Bool → String
shown-bits []           = " "
shown-bits (false ∷ bs) = "0" & shown-bits bs
shown-bits (true ∷ bs)  = "1" & shown-bits bs

listing : List (List Bool) → String
listing []         = "\n"
listing (bs ∷ bss) = shown-bits bs & listing bss

all-dives : Decisions → List (Branch (List Bool)) → Nat
all-dives δ []       = 0
all-dives δ (β ∷ βs) = by (enter δ (route β)) + all-dives δ βs
  where
  by : Entry → Nat
  by nothing        = 0
  by (just (t , ε)) = solver-dives (width β) (told (width β) ε (keys β) ++ guards β)

module _ (f : Nat) (δ : Decisions) (p : Plan (List Bool)) (q : Nat) where

  asked : Char → Char → String
  asked 's' 'a' = listing (firsts q (answers (search f δ (tree p))))
  asked 's' 't' = showStatus (status (search f δ (tree p)))
  asked 'o' 'a' = listing (firsts q (answers (from-store f δ p)))
  asked 'o' 't' = showStatus (status (from-store f δ p))
  asked 'o' 'n' = listing (firsts q (without q (answers (from-store f δ p))))
  asked 'r' 'a' = listing (read f δ p q)
  asked 'r' 't' = showStatus (ends f δ p)
  asked 'r' 'n' = listing (ask (shown f δ) (after f δ) q (later-on (shown f δ) (after f δ) q (start-reading f δ p)))
  asked 'r' 'c' = primShowNat (all-dives δ (branches p)) & "\n"
  asked 'e' 'a' = listing (firsts q (twice-turned (answers (from-store f δ p))))
  asked 'b' 'a' = listing (firsts q (turned [] (answers (from-store f δ p))))
  asked _   _   = bad

respond : Char → Char → Char → Maybe (List Nat) → String
respond q w d (just (c ∷ f ∷ m ∷ n ∷ [])) = by (query-of q n m)
  where
  by : Maybe Query → String
  by nothing            = bad
  by (just (query δ p)) = asked f δ p c w d
respond _ _ _ _ = bad

program : String → String
program input = each-line (lines (primStringToList input))
  where
  each-line : List (List Char) → String
  each-line []                      = ""
  each-line ([] ∷ ls)               = each-line ls
  each-line ((q ∷ w ∷ d ∷ cs) ∷ ls) = respond q w d (numbers 4 cs []) & each-line ls
  each-line (_ ∷ ls)                = bad & each-line ls
