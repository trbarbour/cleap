{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA21L, EXECUTABLE SUPPORT: what the compiled comparison prints for each line of its
-- input. The verified core doesn't import it. A request has three letters and six numbers.
--
-- With a query first, the numbers are t, u, b, c, the solver's budget and the fuel:
--   c  `change`     b  `bundle` and d  `weighed-in`, with a draw that depends on another     w  `wider`
--   l  CA19F's `quick`                   i  the same with the indexed list
--   n  CA19F's settled outcome           g  CA19G's search with CA19F's list and no index
--   h  the same with the solver's index  x  with the indexed list and the solver's index
--   m  with the indexed list alone
--   a  the answers     s  the status     b  both     v  the number of answers, their sum and the status
--
-- With `k` first, a list of keys alone: its kind, the shape of the keys, how many different
-- ones, how often each, and how many rounds, each with other keys. The last number isn't used.
--   l  CA19F's `distinct`     i  the indexed one     z  no gathering, for the cost of the rest
--   a  the kept keys as bits     v  a sum over all rounds, of each key's bits times its position
module CA21L.Program where

open import Kics.Base
open import Kics.Runtime using (ID; Outcome; outcome; Status; Tree; exhausted; cut)
open import Search.Programs using (numᴸ)
open import Asking using (_&_)
open import CA12D.Program using (numbers; lines)
open import CA15E.Prune using (Told; it-is; not-known)
open import CA19F.Package using (Route; hints-for; plain; route; tree; quick; whole)
open import CA19F.Program using (distinct; keys-of)
open import CA19F.Queries using (change-offer; bundle-offer; wider-offer; weighed-offer)
open import CA21L.Distinct
open import CA21L.Use
open import Agda.Builtin.Nat using (_*_; _==_; div-helper; mod-helper)
open import Agda.Builtin.Char using (Char)
open import Agda.Builtin.String using (String; primStringToList; primShowNat)

Result : Set
Result = List (Nat × Nat) × Told

bad : String
bad = "not a request\n"

showTold : Told → String
showTold (it-is exhausted) = "exhausted"
showTold (it-is cut)       = "cut"
showTold not-known         = "not-known"

listed : List (Nat × Nat) → String
listed []             = ""
listed ((x , y) ∷ xs) = " (" & primShowNat x & "," & primShowNat y & ")" & listed xs

sums : (number total : Nat) → List (Nat × Nat) → String
sums n s []             = primShowNat n & " " & primShowNat s
sums n s ((x , y) ∷ xs) = next (suc n) (s + (x + y))
  where
  next : Nat → Nat → String
  next zero    s = ""
  next (suc n) s = sums (suc n) s xs

shown : Char → Result → String
shown 'a' q = listed (fst q) & "\n"
shown 's' q = showTold (snd q) & "\n"
shown 'b' q = listed (fst q) & " " & showTold (snd q) & "\n"
shown 'v' q = sums 0 0 (fst q) & " " & showTold (snd q) & "\n"
shown _   q = bad

settled : Outcome (Nat × Nat) → Result
settled (outcome xs s) = xs , it-is s

asked : Char → Char → (k m : Nat) → Route → Tree (Nat × Nat) → String
asked 'l' d k m r               T = shown d (quick k m r T)
asked 'i' d k m r               T = shown d (quick-indexed k m r T)
asked 'n' d k m r               T = shown d (settled (whole k m r T))
asked 'x' d k m r               T = shown d (settled (whole-indexed k m r T))
asked 'g' d k m (hints-for n P) T = shown d (settled (whole-with k m false (keys-of P) n P))
asked 'h' d k m (hints-for n P) T = shown d (settled (whole-with k m true (keys-of P) n P))
asked 'm' d k m (hints-for n P) T = shown d (settled (whole-with k m false (keys-indexed P) n P))
asked _   d k m r               T = bad

------------------------------------------------------------------------
-- Lists of keys

-- The generator's keys for one draw, each two bits longer than the one before
steps : Nat → ID → ID
steps zero    i = i
steps (suc n) i = false ∷ true ∷ steps n i

-- Short keys: a number in binary, the last bit first, with an end that no other key has.
-- The builtin division, because one that counts down would cost more than the lists do.
half : Nat → Nat
half n = div-helper 0 1 n 1

odd : Nat → Bool
odd n = mod-helper 0 1 n 1 == 1

binary : (width : Nat) → Nat → ID → ID
binary zero    n i = i
binary (suc w) n i = odd n ∷ binary w (half n) i

key-at : (shape round n : Nat) → ID
key-at zero    round n = steps n (false ∷ binary 20 round [])
key-at (suc _) round n = binary 10 n (binary 20 round [])

prepend : Nat → ID → List ID → List ID
prepend zero    i is = is
prepend (suc n) i is = i ∷ prepend n i is

-- `n` more keys, from the one with this number on
each-again : (key : Nat → ID) (from n times : Nat) → List ID
each-again key a zero    c = []
each-again key a (suc n) c = prepend c (key a) (each-again key (suc a) n c)

in-turn : (key : Nat → ID) (from n : Nat) → List ID → List ID
in-turn key a zero    is = is
in-turn key a (suc n) is = key a ∷ in-turn key (suc a) n is

by-rounds : (key : Nat → ID) (n times : Nat) → List ID
by-rounds key n zero    = []
by-rounds key n (suc c) = in-turn key 0 n (by-rounds key n c)

keys-for : (kind shape n times round : Nat) → List ID
keys-for zero    s n c r = each-again (key-at s r) 0 n c
keys-for (suc _) s n c r = by-rounds (key-at s r) n c

bits-shown : ID → String
bits-shown []          = " "
bits-shown (false ∷ i) = "0" & bits-shown i
bits-shown (true ∷ i)  = "1" & bits-shown i

keys-shown : List ID → String
keys-shown []       = "\n"
keys-shown (i ∷ is) = bits-shown i & keys-shown is

-- One for each bit, and one more for a `true`. So every way computes every bit that it keeps.
weight : ID → Nat → Nat
weight []          n = n
weight (false ∷ i) n = weight i (suc n)
weight (true ∷ i)  n = weight i (suc (suc n))

weigh-keys : (place total : Nat) → List ID → Nat
weigh-keys p s []       = s
weigh-keys p s (i ∷ is) = next (s + p * weight i 0)
  where
  next : Nat → Nat
  next zero    = weigh-keys (suc p) zero is
  next (suc s) = weigh-keys (suc p) (suc s) is

rounds : (List ID → List ID) → (Nat → List ID) → (n total : Nat) → Nat
rounds f is zero    s = s
rounds f is (suc n) s = next (s + weigh-keys 1 0 (f (is n)))
  where
  next : Nat → Nat
  next zero    = rounds f is n zero
  next (suc s) = rounds f is n (suc s)

lists : Char → (List ID → List ID) → (Nat → List ID) → Nat → String
lists 'a' f is n = keys-shown (f (is n))
lists 'v' f is n = primShowNat (rounds f is n 0) & "\n"
lists _   f is n = bad

listing : Char → Char → (kind shape n times rounds : Nat) → String
listing 'l' d k s n c r = lists d distinct (keys-for k s n c) r
listing 'i' d k s n c r = lists d distinct-indexed (keys-for k s n c) r
listing 'z' d k s n c r = lists d (λ is → is) (keys-for k s n c) r
listing _   d k s n c r = bad

------------------------------------------------------------------------

-- The numbers arrive with the last one first.
respond : Char → Char → Char → Maybe (List Nat) → String
respond q e d (just (m ∷ k ∷ c ∷ b ∷ u ∷ t ∷ [])) = by q
  where
  by : Char → String
  by 'c' = let γ = ((tt , numᴸ t) , numᴸ b) , numᴸ c in asked e d k m (route change-offer [] γ) (tree change-offer [] γ)
  by 'b' = let γ = ((tt , numᴸ b) , numᴸ t) , numᴸ c in asked e d k m (route bundle-offer [] γ) (tree bundle-offer [] γ)
  by 'd' = let γ = (tt , numᴸ b) , numᴸ t in asked e d k m (route weighed-offer [] γ) (tree weighed-offer [] γ)
  by 'w' = let γ = (((tt , numᴸ t) , numᴸ u) , numᴸ b) , numᴸ c in asked e d k m (route wider-offer [] γ) (tree wider-offer [] γ)
  by 'k' = listing e d t u b c k
  by _   = bad
respond _ _ _ _ = bad

program : String → String
program input = each (lines (primStringToList input))
  where
  each : List (List Char) → String
  each []                      = ""
  each ([] ∷ ls)               = each ls
  each ((q ∷ e ∷ d ∷ cs) ∷ ls) = respond q e d (numbers 6 cs []) & each ls
  each (_ ∷ ls)                = bad & each ls
