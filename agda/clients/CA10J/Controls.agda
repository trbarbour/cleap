{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA10J, the controls: what the joined facts don't say, and which faults the
-- shared workload catches that `upTo` doesn't.
module CA10J.Controls where

open import Kics.Base
open import Kics.Bag
open import Kics.Runtime
open import Search.Programs using (two-zeros; up-to)
open import Search.Sources using (source-of)
open import CA10A.Answers
open import CA10B.Provider
open import CA10B.Mirror using (mirror)
open import CA10C.Chains using (unlooked)
open import CA10D.Trie using (searchᵗ)
open import CA10D.Controls using (leaking)
import CA10F.Workload as W
open import CA10J.Linked
open import CA10J.RightFirst
open import CA10J.Searches

------------------------------------------------------------------------
-- Equal lists with different occurrences. Both searches give the pair of zeros twice,
-- so no client of the values can tell them apart. The labels can: the front of the one
-- list is the back of the other.

zeros : Linked
zeros = query two-zeros

same-lists : leftward zeros 1 ≡ rightward zeros 1
same-lists = refl

front back : (0 , 0) ∈ answers (rightward zeros 1)
front = inl refl
back  = inr (inl refl)

front-to-back : placed zeros 1 1 tt (inl refl) ≡ back
front-to-back = placed-mirrors zeros 1 tt (inl refl)

not-in-place : placed zeros 1 1 tt (inl refl) ≡ front → ⊥
not-in-place e with trans (sym front-to-back) e
... | ()

------------------------------------------------------------------------
-- What the order still decides. At one budget the two searches return the same
-- occurrences (CA10J.Progress.across-one-budget), but a client that stops at the first
-- answer gets another one.

lopsided : Tree Nat
lopsided = choice (false ∷ []) (choice (false ∷ false ∷ []) (ret 0) (ret 1))
                               (choice (true ∷ false ∷ []) (ret 2) (choice (true ∷ true ∷ false ∷ []) (ret 3) (ret 4)))

cut-alike : (search 2 [] lopsided ≡ outcome (0 ∷ 1 ∷ 2 ∷ []) cut) × (searchᴿ 2 [] lopsided ≡ outcome (2 ∷ 1 ∷ 0 ∷ []) cut)
cut-alike = refl , refl

------------------------------------------------------------------------
-- Faults in a store. CA10D's mutant hands the decisions of one side to the other. On
-- `upTo` it is right at every size that was tried; on the shared workload it isn't.

leaks-unseen : leaking 5 (W.tree W.chain 5) ≡ search 5 [] (W.tree W.chain 5)
leaks-unseen = refl

leaks-seen : leaking 3 (W.tree W.full 2) ≡ search 3 [] (W.tree W.full 2) → ⊥
leaks-seen ()

------------------------------------------------------------------------
-- CA10C's control without lookups bounds what a store can gain on `upTo`. It has no
-- such meaning on the shared workload: there it takes a decided choice for an open one,
-- and searches another program.

bound-on-chain : unlooked 5 (W.tree W.chain 5) ≡ search 5 [] (W.tree W.chain 5)
bound-on-chain = refl

no-bound : unlooked 9 (W.tree W.full 1) ≡ search 9 [] (W.tree W.full 1) → ⊥
no-bound ()
