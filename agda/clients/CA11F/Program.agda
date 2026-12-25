{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA11F, the measured program, as a function from a request to what is printed.
-- A request is `<engine><member><demand> <n> <fuel> <quota>`:
--
--   engine  s CA11B's strict reference   w the same with CA10C's waiting join   (both ignore the quota)
--           m the machine, in slices of `quota` transitions until it is drained
--   member  b `left-deep n`, whose search has the most pending   e `barren n`, without an answer   or one of those of CA10J.Program: t triangle, i independent, u `upTo n`, d three choices after n calls, ...
--   demand  v status, how many answers there are, and their sum
--           c the same, but the answers are taken out and added up after every slice (m only)
--           1 the first answer (m goes on until a pause at which there is one)
--           p how many slices there were, and the most items pending at a pause (m only)
--           t what every slice adds, and what is pending after it (m only)
--
-- It is executable support, not core: like CA10F.Program it reaches Agda.Builtin.Strict. No proof is imported.
module CA11F.Program where

open import Kics.Base
open import Kics.Runtime
open import Meaning.Demand using (Ty; nat; Val)
open import Asking using (number; last; showValue; _&_)
open import CA10C.Postponed using (postponed)
open import CA10F.Program using (totals; showStatus)
open import CA10J.Program using (Work; work; works)
open import CA11B.Strict using (strict)
open import CA11F.Machine
open import Agda.Builtin.Char using (Char)
open import Agda.Builtin.Nat using (_<_)
open import Agda.Builtin.Strict using (primForce)
open import Agda.Builtin.String using (String; primStringToList; primShowNat)

-- HANDWRITTEN trees. All choices are fresh. The search of the first goes down n choices
-- before it meets a leaf, so each of them has its right side pending.
left-deep barren : Nat → ID → Tree Nat
left-deep zero    i = ret 0
left-deep (suc n) i = choice i (left-deep n (false ∷ i)) (ret (suc n))
barren    zero    i = fail
barren    (suc n) i = choice i fail (barren n (true ∷ i))

members : Char → Nat → Maybe Work
members 'b' n = just (work nat (left-deep n []))
members 'e' n = just (work nat (barren n []))
members m   n = works m n

-- More slices than any run here has. A drained state ends the run before.
many : Nat
many = 1000000000000

showTotals : Status → Nat × Nat → String
showTotals s (count , sum) = showStatus s & " " & primShowNat count & " " & primShowNat sum & "\n"

showPhase : Phase → String
showPhase paused       = "paused"
showPhase (finished s) = showStatus s

showFirst : (τ : Ty) → List (Val τ) → String
showFirst τ []      = "none\n"
showFirst τ (v ∷ _) = showValue τ v & "\n"

larger : Nat → Nat → Nat
larger a b with a < b
... | true  = b
... | false = a

module _ (τ : Ty) (q : Nat) where

  -- Each loop has its own bound on the slices, and looks at the state only between them.
  collecting : Nat → State (Val τ) → Nat → Nat → String
  collecting zero    σ count sum = "too many slices\n"
  collecting (suc m) σ count sum with collect (resume q σ)
  ... | vs , ρ with totals τ vs count sum | phase ρ
  ...   | count′ , sum′ | finished s = showTotals s (count′ , sum′)
  ...   | count′ , sum′ | paused     = collecting m ρ count′ sum′

  first : Nat → State (Val τ) → String
  first zero    σ = "too many slices\n"
  first (suc m) σ with resume q σ
  ... | ρ with so-far ρ | phase ρ
  ...   | v ∷ _ | _          = showValue τ v & "\n"
  ...   | []    | finished _ = "none\n"
  ...   | []    | paused     = first m ρ

  pauses : Nat → State (Val τ) → Nat → Nat → String
  pauses zero    σ slice most = "too many slices\n"
  pauses (suc m) σ slice most with resume q σ
  ... | ρ with phase ρ
  ...   | finished _ = primShowNat (suc slice) & " " & primShowNat most & "\n"
  ...   | paused     = primForce (larger most (pending ρ)) λ most′ → primForce (suc slice) λ slice′ → pauses m ρ slice′ most′

  trace : Nat → State (Val τ) → String
  trace zero    σ = "too many slices\n"
  trace (suc m) σ with collect (resume q σ)
  ... | vs , ρ = all vs & showPhase (phase ρ) & " " & primShowNat (pending ρ) & more (phase ρ)
    where
    all : List (Val τ) → String
    all []       = ""
    all (v ∷ vs) = showValue τ v & " " & all vs
    more : Phase → String
    more paused       = "; " & trace m ρ
    more (finished _) = "\n"

searching : Char → (τ : Ty) → Outcome (Val τ) → String
searching 'v' τ o with totals τ (answers o) 0 0
... | t = showTotals (status o) t
searching '1' τ o = showFirst τ (answers o)
searching _   τ o = "not a request\n"

machine : Char → (τ : Ty) → Nat → State (Val τ) → String
machine 'v' τ q σ with slices many q σ
... | ρ with phase ρ
...   | paused     = "too many slices\n"
...   | finished s = showTotals s (totals τ (so-far ρ) 0 0)
machine 'c' τ q σ = collecting τ q many σ 0 0
machine '1' τ q σ = first τ q many σ
machine 'p' τ q σ = pauses τ q many σ 0 0
machine 't' τ q σ = trace τ q many σ
machine _   τ q σ = "not a request\n"

perform : Char → Char → Work → Nat → Nat → String
perform 's' d (work τ t) fuel q       = searching d τ (strict fuel [] t)
perform 'w' d (work τ t) fuel q       = searching d τ (postponed fuel [] t)
perform 'm' d (work τ t) fuel (suc q) = machine d τ (suc q) (start fuel [] t)
perform _   _ _          _    _       = "not a request\n"

program : String → String
program input = read (primStringToList input)
  where
  quota : Char → Char → Work → Maybe (Nat × List Char) → String
  quota e d w (just (fuel , ' ' ∷ cs)) with last cs
  ... | just q  = perform e d w fuel q
  ... | nothing = "not a request\n"
  quota _ _ _ _ = "not a request\n"

  fuels : Char → Char → Char → Maybe (Nat × List Char) → String
  fuels e m d (just (n , ' ' ∷ cs)) with members m n
  ... | just w  = quota e d w (number cs)
  ... | nothing = "not a request\n"
  fuels _ _ _ _ = "not a request\n"

  read : List Char → String
  read (e ∷ m ∷ d ∷ ' ' ∷ cs) = fuels e m d (number cs)
  read _                      = "not a request\n"
