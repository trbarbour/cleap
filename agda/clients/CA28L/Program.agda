{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA28L, EXECUTABLE SUPPORT: what is printed for one line of the input. A line is
-- `<task> <e> <m> <t> <b> <c> <k> <g>`: the worths less 1, the target, the bounds, and two
-- numbers. All tasks but `s` search for the line once.
--
--   o  the prepared numbers and nothing else: the first search
--   l  the least fuels for k, k + 1, up to k + g solutions, or - where there is none
--   b  the same by halving the fuels from 0 to b + c, with CA26S's count at each one
--   w  the same, with the price of each solution looked up in the list of the points
--   e  how many solutions there are, the fuel at which the last one comes, and the end
--   s  how many answers the search gives with the fuel k, and 1 if it is complete: the
--      generated one for the worths 1 and 2, 2 and 3, 3 and 2, 1 and 1, and else the draws
module CA28L.Program where

open import Kics.Base
open import Kics.Runtime using (Outcome; outcome; exhausted; cut)
open import Asking using (_&_)
open import CA11H.Workload using (tied) renaming (result to change)
open import CA12D.Program using (numbers)
open import CA13D.Arithmetic using (_≤ᵇ_; _-_; choose; quotient)
open import CA13D.General using (size)
open import CA23N.Query using () renaming (result to two-numbers)
open import CA24G.Price using (price)
open import CA25L.Draws using (request₂)
open import CA26L.Query using (small-first; large-first) renaming (result to offer)
open import CA26S.Line using (Found; none; found; prepare; points; counted; number)
open import CA28L.Least
open import Agda.Builtin.Char using (Char)
open import Agda.Builtin.String using (String; primStringToList; primShowNat)

shown : Maybe Nat → String
shown nothing  = "- "
shown (just n) = primShowNat n & " "

each : (Nat → Maybe Nat) → (k g : Nat) → String
each f k zero    = shown (f k) & "\n"
each f k (suc g) = shown (f k) & each f (suc k) g

numbers-of : Found → String
numbers-of none              = "none\n"
numbers-of (found x y k j n) = primShowNat x & " " & primShowNat y & " " & primShowNat k & " " & primShowNat j & " " & primShowNat n & "\n"

------------------------------------------------------------------------
-- By halving. High is always enough. The first number only shows that it ends: any number
-- from high - low on will do, since each step brings the two closer by 1 or more.

module _ (enough : Nat → Bool) where

  halving : (n low high : Nat) → Nat
  halving zero    low high = high
  halving (suc n) low high = choose (high ≤ᵇ low) high (by (quotient (low + high) 1))
    where
    by : Nat → Nat
    by middle = choose (enough middle) (halving n low middle) (halving n (suc middle) high)

halved : (b c : Nat) → Found → Nat → Maybe Nat
halved b c l k = choose (k ≤ᵇ number l) (just (halving (λ g → k ≤ᵇ counted b c g l) (b + c) 0 (b + c))) nothing

------------------------------------------------------------------------
-- By the list

looked-up : (b c : Nat) → List (Nat × Nat) → Nat → Nat
looked-up b c []       i       = 0
looked-up b c (v ∷ vs) zero    = price b c v
looked-up b c (v ∷ vs) (suc i) = looked-up b c vs i

walked : (e m b c : Nat) → List (Nat × Nat) → Nat → Maybe Nat
walked e m b c vs zero    = just 0
walked e m b c vs (suc i) = by (size vs)
  where
  by : Nat → Maybe Nat
  by zero    = nothing
  by (suc n) = choose (i ≤ᵇ n) (just (cheapest e m b c (looked-up b c vs) n i)) nothing

------------------------------------------------------------------------

searched : (e m t b c fuel : Nat) → Outcome (Nat × Nat)
searched 0 1 t b c = change tied t b c
searched 1 2 t b c = offer small-first t b c
searched 2 1 t b c = offer large-first t c b
searched 0 0 t b c = two-numbers t b c
searched e m t b c = request₂ e m t b c

found-by : Outcome (Nat × Nat) → String
found-by (outcome vs exhausted) = primShowNat (size vs) & " 1\n"
found-by (outcome vs cut)       = primShowNat (size vs) & " 0\n"

ends : (e m b c : Nat) → Found → String
ends e m b c l = primShowNat (number l) & " " & shown (last-one e m b c l) & primShowNat (finish b c) & "\n"

respond : Char → Maybe (List Nat) → String
respond 'o' (just (g ∷ k ∷ c ∷ b ∷ t ∷ m ∷ e ∷ [])) = numbers-of (prepare e m t b c)
respond 'l' (just (g ∷ k ∷ c ∷ b ∷ t ∷ m ∷ e ∷ [])) = each (least e m b c (prepare e m t b c)) k g
respond 'b' (just (g ∷ k ∷ c ∷ b ∷ t ∷ m ∷ e ∷ [])) = each (halved b c (prepare e m t b c)) k g
respond 'w' (just (g ∷ k ∷ c ∷ b ∷ t ∷ m ∷ e ∷ [])) = each (walked e m b c (points (prepare e m t b c))) k g
respond 'e' (just (g ∷ k ∷ c ∷ b ∷ t ∷ m ∷ e ∷ [])) = ends e m b c (prepare e m t b c)
respond 's' (just (g ∷ k ∷ c ∷ b ∷ t ∷ m ∷ e ∷ [])) = found-by (searched e m t b c k)
respond _   _                                       = "not a request\n"

-- The numbers arrive with the last one first.
program : String → String
program line = read (primStringToList line)
  where
  read : List Char → String
  read (task ∷ cs) = respond task (numbers 7 cs [])
  read []          = "not a request\n"
