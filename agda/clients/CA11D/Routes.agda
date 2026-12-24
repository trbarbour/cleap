{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA11D, compiled with its evidence. A request is <route> <program> <n> <fuel> <extra>.
-- Programs: u `upTo n`, z the pair of zeros (n is ignored), t `triangle n`, i independent draws.
-- The first four routes give CA10A's position client, unchanged, two certified runs, the
-- second with `extra` more fuel:
--
--   o  the trie that waits, read by its own walk, placed in the right-first list
--   n  the same run with the induced certificate, placed there
--   b  the right-first run, placed in the trie's list
--   s  the reference (list, strict, left-first), placed in the right-first list
--
-- The square needs no finished target. It prints where each answer goes on the two ways:
--
--   q  the trie's run: more fuel and then the other order; the other order and then more fuel
--
-- And four requests without numbers place a run in the finished right-first list, with the
-- labels as they are (y) or changed (x): `x i`, `y i` the cut draws; `x z`, `y z` the zeros.
module CA11D.Routes where

open import Kics.Base
open import Kics.Runtime
open import Meaning.Demand using (Val)
open import Asking using (number; last; showOutcome; _&_)
open import CA10A.Answers using (Answers)
open import CA10A.Consumer
open import CA10A.Served using (showPlaces)
open import CA10J.Linked
open import CA10J.RightFirst
open import CA10J.Searches using (trie; waiting)
open import CA10J.Agreement using (answers-by)
open import CA10J.Places using (programs)
open import CA11D.Maps
open import CA11D.Square
open import CA11D.Operational
open import CA11D.Controls using (draws; zeros; module Draws; module Zeros)
open import Agda.Builtin.Char using (Char)
open import Agda.Builtin.String using (String; primStringToList)

Run : Linked → Set
Run p = Provided {ty p} (source p)

own induced leftmost rightmost : (p : Linked) → Nat → Run p
own       p n = provided _ (trie-first p n)
induced   p n = provided _ (answers-by trie waiting p n)
leftmost  p n = provided _ (left-first p n)
rightmost p n = provided _ (right-first p n)

client : (p : Linked) → Run p → Run p → String
client p a b = showOutcome (ty p) (result a) & showOutcome (ty p) (result b) & showPlaces (places a b)

more : (n k : Nat) → n ≤ (n + k)
more zero    k = tt
more (suc n) k = more n k

way : {p : Linked} {r s : Outcome (Val (ty p))} {a : Answers {ty p} (source p) r} {b : Answers {ty p} (source p) s} → a ⇒ b → String
way {r = r} {s} f = showPlaces (just (each-position (answers r) λ m → index (answers s) (move f m)))

both-ways : Linked → (fuel extra : Nat) → String
both-ways p n k =
  showOutcome (ty p) (trieward p n) & showOutcome (ty p) (rightward p (n + k))
  & way {p} (grow-trie p n (n + k) (more n k) then turn-trie p (n + k)) & way {p} (turn-trie p n then grow-right p n (n + k) (more n k))

route : Char → Linked → (fuel extra : Nat) → String
route 'o' p n k = client p (own p n) (rightmost p (n + k))
route 'n' p n k = client p (induced p n) (rightmost p (n + k))
route 'b' p n k = client p (rightmost p n) (own p (n + k))
route 's' p n k = client p (leftmost p n) (rightmost p (n + k))
route 'q' p n k = both-ways p n k
route _   _ _ _ = "not a request\n"

program : String → String
program input = read (primStringToList input)
  where
  extra : Char → Maybe Linked → Maybe (Nat × List Char) → String
  extra c (just p) (just (fuel , ' ' ∷ cs)) with last cs
  ... | just k  = route c p fuel k
  ... | nothing = "not a request\n"
  extra _ _ _ = "not a request\n"

  read : List Char → String
  read ('y' ∷ ' ' ∷ 'i' ∷ _) = client draws (leftmost draws 2) (rightmost draws 3)
  read ('x' ∷ ' ' ∷ 'i' ∷ _) = client draws (provided _ Draws.relabelled) (rightmost draws 3)
  read ('y' ∷ ' ' ∷ 'z' ∷ _) = client zeros (leftmost zeros 1) (rightmost zeros 1)
  read ('x' ∷ ' ' ∷ 'z' ∷ _) = client zeros (provided _ Zeros.exchanged) (rightmost zeros 1)
  read (c ∷ ' ' ∷ w ∷ ' ' ∷ cs) with number cs
  ... | just (n , ' ' ∷ ds) = extra c (programs w n) (number ds)
  ... | _                   = "not a request\n"
  read _ = "not a request\n"
