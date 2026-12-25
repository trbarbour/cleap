{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA11J, long paths: what the strict `join` needs where a search goes very deep. A
-- request is `<engine><shape><demand> <n> <fuel>`:
--
--   engine  as in CA11J.Program, and `rr` for Kics.Runtime's own `search`
--   shape   r n choices, each below the right side of the one before, with an answer at each left side
--           l the same with the sides exchanged
--           x and y are r and l with a failure in place of each answer but the last
--           f a full tree with 2^n answers
--   demand  s the status   1 the first answer   v the sum of the answers, and then the status
--
-- Names are numbers in binary, so that they stay short. No proof is imported.
module CA11J.Deep where

open import Kics.Base
open import Kics.Runtime
open import Asking using (number; last)
open import CA10D.Workloads using (bushy)
open import CA10F.Program using (showStatus)
open import CA11J.Engines
open import CA11J.Program using (engine)
open import Agda.Builtin.Char using (Char)
open import Agda.Builtin.Nat using (_+_)
open import Agda.Builtin.Strict using (primForce)
open import Agda.Builtin.String using (String; primStringToList; primShowNat)

next-name : ID → ID
next-name []          = true ∷ []
next-name (false ∷ i) = true ∷ i
next-name (true ∷ i)  = false ∷ next-name i

-- `side k` is what stands beside the path at the choice that has k more below it.
rightward leftward : (Nat → Tree Nat) → Nat → ID → Tree Nat
rightward side zero    i = ret 0
rightward side (suc n) i = choice i (side (suc n)) (rightward side n (next-name i))
leftward side zero    i = ret 0
leftward side (suc n) i = choice i (leftward side n (next-name i)) (side (suc n))

shape : Char → Nat → Maybe (Tree Nat)
shape 'r' n = just (rightward ret n [])
shape 'l' n = just (leftward ret n [])
shape 'x' n = just (rightward (λ _ → fail) n [])
shape 'y' n = just (leftward (λ _ → fail) n [])
shape 'f' n = just (bushy n 0 [])
shape _   _ = nothing

_ : search 3 [] (rightward ret 3 []) ≡ outcome (3 ∷ 2 ∷ 1 ∷ 0 ∷ []) exhausted
_ = refl
_ : search 3 [] (leftward ret 3 []) ≡ outcome (0 ∷ 1 ∷ 2 ∷ 3 ∷ []) exhausted
_ = refl
_ : search 2 [] (leftward (λ _ → fail) 3 []) ≡ outcome [] cut
_ = refl

sum-from : Nat → List Nat → Nat
sum-from s []       = s
sum-from s (x ∷ xs) = primForce (s + x) λ s′ → sum-from s′ xs

-- What is printed comes in pieces, one after the other. In a single string the compiler
-- would be free to compute the status before the sum.
show : Char → Outcome Nat → List String
show 's' o = showStatus (status o) ∷ []
show '1' o with answers o
... | []    = "none" ∷ []
... | v ∷ _ = primShowNat v ∷ []
show 'v' o = primShowNat (sum-from 0 (answers o)) ∷ " " ∷ showStatus (status o) ∷ []
show _   o = "not a request" ∷ []

searcher : Char → Char → Maybe (Nat → Tree Nat → Outcome Nat)
searcher 'r' 'r' = just λ n t → search n [] t
searcher a   b   = mapMaybe (λ e → search-by e) (engine a b)

program : String → List String
program input = read (primStringToList input)
  where
  with-numbers : Maybe (Nat → Tree Nat → Outcome Nat) → Char → Char → Maybe (Nat × List Char) → List String
  with-numbers (just go) w d (just (n , ' ' ∷ cs)) with shape w n | last cs
  ... | just t | just fuel = show d (go fuel t)
  ... | _      | _         = "not a request" ∷ []
  with-numbers _ _ _ _ = "not a request" ∷ []

  read : List Char → List String
  read (a ∷ b ∷ w ∷ d ∷ ' ' ∷ cs) = with-numbers (searcher a b) w d (number cs)
  read _                          = "not a request" ∷ []
