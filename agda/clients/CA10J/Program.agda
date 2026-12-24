{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA10J, the measured program, as a function from a request to what is printed.
-- A request is `<store><join><member><demand> <n> <fuel>`:
--
--   store   l the runtime's list   t the trie           join   s strict (the runtime's)   w waiting
--   member  t f s i u  CA10F's family, built by the generator    m its mapped first field
--           d  CA10J.Late: three choices after n calls, so with very long identities
--           g  CA10C's chain with the words of `upTo n`, laid out in memory as the query lays them out
--           p  the same words, each a list of its own
--   demand  r every answer   v every number (status, count, sum)   1 the first answer alone   c the steps of CA10D's count
--
-- No proof is imported.
module CA10J.Program where

open import Kics.Base
open import Kics.Runtime
open import Meaning.Demand using (Ty; nat; Val)
open import Asking using (number; last; showValue; showOutcome; _&_)
open import CA10C.Chains using (chain; nested; always; along; prefix)
open import CA10D.Trie using (leaf)
open import CA10D.Workloads using (count; Steps; steps)
import CA10F.Workload as W
open import CA10F.Program using (totals; showStatus)
open import CA10J.Late using (late-tree)
open import CA10J.Searches
open import Agda.Builtin.Char using (Char)
open import Agda.Builtin.String using (String; primStringToList; primShowNat)

record Work : Set where
  constructor work
  field
    ty   : Ty
    tree : Tree (Val ty)

works : Char → Nat → Maybe Work
works 't' n = just (work _ (W.tree W.full n))
works 'f' n = just (work _ (W.tree W.lazy-first n))
works 's' n = just (work _ (W.tree W.lazy-second n))
works 'i' n = just (work _ (W.tree W.independent n))
works 'u' n = just (work _ (W.tree W.chain n))
works 'm' n = just (work nat (W.mapped-first n))
works 'd' n = just (work nat (late-tree n))
works 'g' n = just (work nat (chain (nested always 0 (false ∷ []) n)))
works 'p' n = just (work nat (chain (along prefix 0 n)))
works _   _ = nothing

store : Char → Maybe Store
store 'l' = just list
store 't' = just trie
store _   = nothing

joins : Char → Maybe Join
joins 's' = just strict
joins 'w' = just waiting
joins _   = nothing

data Demand : Set where
  render values first counts : Demand

demand : Char → Maybe Demand
demand 'r' = just render
demand 'v' = just values
demand '1' = just first
demand 'c' = just counts
demand _   = nothing

showCounts : Steps → String
showCounts (steps a b c d e) = primShowNat a & " " & primShowNat b & " " & primShowNat c & " " & primShowNat d & " " & primShowNat e & "\n"

show : (τ : Ty) → Demand → (Nat → Outcome (Val τ)) → Tree (Val τ) → Nat → String
show τ render o t fuel = showOutcome τ (o fuel)
show τ values o t fuel with o fuel
... | r with totals τ (answers r) 0 0
...   | count , sum = showStatus (status r) & " " & primShowNat count & " " & primShowNat sum & "\n"
show τ first  o t fuel with answers (o fuel)
... | []    = "none\n"
... | v ∷ _ = showValue τ v & "\n"
show τ counts o t fuel = showCounts (count fuel [] leaf t)

perform : Store → Join → Work → Demand → Nat → String
perform s j (work τ t) d fuel = show τ d (λ n → searchBy s j n t) t fuel

program : String → String
program input = read (primStringToList input)
  where
  with-numbers : Maybe Store → Maybe Join → Char → Maybe Demand → Maybe (Nat × List Char) → String
  with-numbers (just s) (just j) w (just d) (just (n , ' ' ∷ cs)) with works w n | last cs
  ... | just x | just fuel = perform s j x d fuel
  ... | _      | _         = "not a request\n"
  with-numbers _ _ _ _ _ = "not a request\n"

  read : List Char → String
  read (s ∷ j ∷ w ∷ d ∷ ' ' ∷ cs) = with-numbers (store s) (joins j) w (demand d) (number cs)
  read _                          = "not a request\n"
