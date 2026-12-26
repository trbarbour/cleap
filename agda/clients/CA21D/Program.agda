{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA21D, a compiled client. A line of its input is
--
--   <client><tree> <n> <first> <allowance> <calls> <digits> <number>
--
-- a stored number for the search by rounds of that tree from the limit `first`. The number
-- may have at most so many digits. The client checks it in at most so many calls, each with
-- that allowance, and prints the verdict and how many calls it made. A success has the
-- answers and the status.
--
--   client  c  goes on from each pause
--           j  a copy of CA20J's `resume`, in one go, whatever the allowance is
--           a  begins again at each call, with the allowances so far together
--           o  goes on, but puts all answers so far in order at each pause
--           d  takes one from the number at each transition
--           r  only reads the number, and says whether it is 0
--   tree    h  one answer, 0, of price n, beside trees of height 40 that only fail (CA14G.Workloads)
--           c  a complete tree of height n whose leaves are all the answer 1 (the same)
--
-- No proof is imported.
module CA21D.Program where

open import Kics.Base
open import Kics.Runtime
open import Meaning.Demand using (nat)
open import Asking using (number; showValue; _&_)
open import CA10F.Program using (showStatus)
open import CA14G.Machine using (onto; module Keep)
open import CA14G.Workloads using (hidden; flood)
open import CA11J.Rounds
open import CA21D.Checking
open import CA21D.Reading using (Read; read; too-long; no-number) renaming (number to is-number)
open import Agda.Builtin.Char using (Char; primCharToNat)
open import Agda.Builtin.String using (String; primStringToList; primShowNat)
open Keep using (Search; search′; state; tick)

values : List Nat → String
values []       = ""
values (v ∷ vs) = showValue nat v & " " & values vs

said : {first : Nat} {t : Tree Nat} {T : Nat} → Checked first t T → String
said (success (vs , y)) = "success " & values vs & showStatus (state-of y)
said invalid            = "invalid"
said (pending _)        = "pending"

module _ {first : Nat} {t : Tree Nat} {T : Nat} where

  -- At most so many calls. Each result goes to a function as its argument.
  calling : (Checked first t T → Checked first t T) → (calls so-far : Nat) → Checked first t T → String
  calling call (suc k) n v@(pending _) = calling call k (suc n) (call v)
  calling call _       n v             = said v & "; calls " & primShowNat n & "\n"

  in-order : Checked first t T → Checked first t T
  in-order (pending (r left-from search′ g (state vs k ws))) = pending (r left-from search′ g (state (onto (onto vs []) []) k ws))
  in-order v                                                 = v

  -- With the number itself as the counter.
  by-ones : (w R : Nat) → Search Nat → Checked first t T
  by-ones w       zero    s                                   = success (paused s)
  by-ones w       (suc r) (search′ g (state vs [] []))        = invalid
  by-ones zero    (suc r) s                                   = pending (r left-from s)
  by-ones (suc w) (suc r) s@(search′ g (state vs [] (_ ∷ _))) = by-ones w r (tick by-one s)
  by-ones (suc w) (suc r) s@(search′ g (state vs (_ ∷ _) _))  = by-ones w r (tick by-one s)

  opaque
    down : Nat → Checked first t T → Checked first t T
    down w (pending (r left-from s)) = by-ones w (suc r) s
    down w v                         = v

  again : (w calls so-far allowed : Nat) → Checked first t T → String
  again w (suc k) n allowed v@(pending _) = again w k (suc n) (w + allowed) (continue (w + allowed) (start first t T))
  again w _       n allowed v             = said v & "; calls " & primShowNat n & "\n"

-- CA20J's, without its proofs.
last-one : List Nat × Session Nat → Maybe (List Nat × Session Nat)
last-by : Status → List Nat → Session Nat → Maybe (List Nat × Session Nat)
last-one (vs , y) = last-by (state-of y) vs y
last-by exhausted vs y = nothing
last-by cut       vs y = joined (more (1 answers-within 1) y)
  where
  joined : List Nat × Session Nat → Maybe (List Nat × Session Nat)
  joined (ws , z) = just ((vs ++ ws) , z)

resume : (first : Nat) → Tree Nat → Nat → Maybe (List Nat × Session Nat)
resume first t zero    = just ([] , by-rounds first t)
resume first t (suc T) = last-one (more (T answers-within T) (by-rounds first t))

at-once : Maybe (List Nat × Session Nat) → String
at-once (just (vs , y)) = "success " & values vs & showStatus (state-of y) & "; calls 1\n"
at-once nothing         = "invalid; calls 1\n"

none : String
none = "not a request\n"

checking : Char → (first : Nat) (t : Tree Nat) (T w calls : Nat) → String
checking 'c' first t T w k = calling (continue w) k 0 (start first t T)
checking 'j' first t T w k = at-once (resume first t T)
checking 'a' first t T w k = again w k 0 0 (start first t T)
checking 'o' first t T w k = calling (λ v → in-order (continue w v)) k 0 (start first t T)
checking 'd' first t T w k = calling (down w) k 0 (start first t T)
checking 'r' first t zero    w k = "read 0\n"
checking 'r' first t (suc _) w k = "read\n"
checking _   first t T w k = none

tree : Char → Nat → Maybe (Tree Nat)
tree 'h' n = just (hidden n 40 [])
tree 'c' n = just (flood n [])
tree _   n = nothing

program : String → String
program input = begin-with (primStringToList input)
  where
  codes : List Char → List Nat
  codes []        = []
  codes ('\n' ∷ _) = []
  codes (c ∷ cs)  = primCharToNat c ∷ codes cs

  -- So many numbers, each with a blank after it, and the rest.
  numbers : Nat → List Char → Maybe (List Nat × List Char)
  numbers zero    cs = just ([] , cs)
  numbers (suc k) cs with number cs
  ... | just (n , ' ' ∷ ds) = with-first (numbers k ds)
    where
    with-first : Maybe (List Nat × List Char) → Maybe (List Nat × List Char)
    with-first (just (ns , es)) = just ((n ∷ ns) , es)
    with-first nothing          = nothing
  ... | _ = nothing

  with-number : Char → Tree Nat → (first w calls : Nat) → Read → String
  with-number c t first w k (is-number T) = checking c first t T w k
  with-number c t first w k too-long      = "too long\n"
  with-number c t first w k no-number     = "no number\n"

  perform : Char → Char → Maybe (List Nat × List Char) → String
  perform c x (just ((n ∷ first ∷ w ∷ k ∷ limit ∷ []) , cs)) with tree x n
  ... | just t  = with-number c t first w k (read limit (codes cs))
  ... | nothing = none
  perform _ _ _ = none

  begin-with : List Char → String
  begin-with (c ∷ x ∷ ' ' ∷ cs) = perform c x (numbers 5 cs)
  begin-with _                  = none
