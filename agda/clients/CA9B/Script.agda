{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA9B. A first-order notation for clients, so that a compiled program can
-- take the client as its input. That all lawful stores print the same is proved in
-- CA9B.ScriptProof, about this very `program`.
module CA9B.Script where

open import Kics.Base
open import CA9B.Keys
open import CA9B.Contract
open import CA9B.Stores
open import CA9B.Clients
open import Agda.Builtin.Char using (Char; primIsDigit; primCharToNat)
open import Agda.Builtin.Nat using (_-_; _==_)
open import Agda.Builtin.String

data Command : Set where
  write : Key → Nat → Command                -- wx1: write 1 at x
  read  : Key → Command                      -- rx: read x
  when  : Key → Nat → Key → Nat → Command    -- cx1y2: if x holds 1, write 2 at y
  copy  : Key → Key → Command                -- mxy: if x holds a value, write it at y

holds : Nat → Maybe Nat → Bool
holds n nothing  = false
holds n (just m) = n == m

-- The answers of the reads, last first
Answers : Set
Answers = List (Maybe Nat)

-- A client that carries out the commands, then reads both keys.
client : List Command → Answers → Client Key Nat Answers
client []                 as = ask x λ a → ask y λ b → done (b ∷ a ∷ as)
client (write k v ∷ cs)   as = put k v (client cs as)
client (read k ∷ cs)      as = ask k λ a → client cs (a ∷ as)
client (when k n j v ∷ cs) as = ask k λ a → if-holds (holds n a)
  where
  if-holds : Bool → Client Key Nat Answers
  if-holds true  = put j v (client cs as)
  if-holds false = client cs as
client (copy k j ∷ cs)    as = ask k λ where
  nothing  → client cs as
  (just v) → put j v (client cs as)

------------------------------------------------------------------------
-- Reading and printing

key : Char → Maybe Key
key 'x' = just x
key 'y' = just y
key _   = nothing

digit : Char → Maybe Nat
digit c with primIsDigit c
... | true  = just (primCharToNat c - 48)
... | false = nothing

_and_ : Maybe Command → Maybe (List Command) → Maybe (List Command)
just c and just cs = just (c ∷ cs)
_      and _       = nothing

parse : List Char → Maybe (List Command)
parse []          = just []
parse ('\n' ∷ []) = just []
parse ('r' ∷ k ∷ cs) with key k
... | just k' = just (read k') and parse cs
... | nothing = nothing
parse ('w' ∷ k ∷ v ∷ cs) with key k | digit v
... | just k' | just v' = just (write k' v') and parse cs
... | _       | _       = nothing
parse ('m' ∷ k ∷ j ∷ cs) with key k | key j
... | just k' | just j' = just (copy k' j') and parse cs
... | _       | _       = nothing
parse ('c' ∷ k ∷ n ∷ j ∷ v ∷ cs) with key k | digit n | key j | digit v
... | just k' | just n' | just j' | just v' = just (when k' n' j' v') and parse cs
... | _       | _       | _       | _       = nothing
parse _ = nothing

showAnswer : Maybe Nat → String
showAnswer nothing  = "-"
showAnswer (just n) = primShowNat n

show : Answers → String → String
show []       end = end
show (a ∷ as) end = show as (primStringAppend (showAnswer a) end)

output : Store Key Nat → List Command → String
output S cs = show (fst (run S (client cs []) (Store.empty S))) "\n"

-- The first letter of the input names the store.
store : Char → Maybe (Store Key Nat)
store 'l' = just (lists _≟_ Nat)
store 't' = just (tables _≟_ Nat)
store 'r' = just (rows _≟_ (x ∷ y ∷ []) Nat)
store 'n' = just (normals _≟_ (x ∷ y ∷ []) Nat)
store 'a' = just (appending _≟_ Nat)
store _   = nothing

answer : Maybe (Store Key Nat) → Maybe (List Command) → String
answer (just S) (just cs) = output S cs
answer _        _         = "not an input\n"

program : String → String
program input with primStringToList input
... | []     = "not an input\n"
... | c ∷ cs = answer (store c) (parse cs)
