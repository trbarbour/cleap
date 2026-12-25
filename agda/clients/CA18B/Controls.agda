{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA18B, closed cases with expected results written by hand. At most four coins of
-- one and two coins of two are paid, if nothing else is said. The unknowns are the keys
-- `x4 .. x1` and `y2 y1`. `true` at `x4` means "not four".
module CA18B.Controls where

open import Kics.Base
open import Kics.Bag using (trans; sym; cong)
open import Kics.Runtime hiding (run)
open import Kics.Types
open import CA11H.Workload using (tied; tree; redrawnᴱ) renaming (result to outcome-of)
open import CA15E.Prune
open import CA15E.Sound
open import CA18B.Syntax
open import CA18B.Hints
open import CA18B.Numbers using (Bits)
open import CA18B.Payment
import CA18B.Fee as Fee
open import CA18B.Forgiving using (forgivingᴱ) renaming (tree-of to forgiving-tree)

ks : List ID
ks = keys-of 4 2

x4 x3 x2 x1 y2 y1 : ID
x4 = false ∷ false ∷ false ∷ []
x3 = false ∷ true ∷ x4
x2 = false ∷ true ∷ x3
x1 = false ∷ true ∷ x2
y2 = false ∷ false ∷ true ∷ false ∷ []
y1 = false ∷ true ∷ y2

keys-seen : ks ≡ x4 ∷ x3 ∷ x2 ∷ x1 ∷ y2 ∷ y1 ∷ []
keys-seen = refl

go : (t k m : Nat) → Report 6 (Nat × Nat)
go t k m = pruned t 4 2 k m

said : (t k m : Nat) → Told
said t k m = status-known 6 (key ks) k (go t k m)

reference-nodes : (t m : Nat) → Nat
reference-nodes t m = nodes m [] (tree tied t 4 2)

root-bits : Nat → Bits
root-bits t = bits (numbers t 4 2) (just t) (items (Guard.sum payment))

skips : {n : Nat} {A : Set} → List (Skip n A) → List (Nat × Decisions)
skips []       = []
skips (u ∷ us) = (fuel u , decisions u) ∷ skips us

------------------------------------------------------------------------
-- 1. Satisfiable. Four units leave everything open at the start. After `x = 3` or
-- `x = 1` no `y` fits, so these subtrees go before `y` is read. After `x = 4` the bits of
-- `y` are known.

pays-four : (root-bits 4 ≡ just []) × (found (go 4 99 6) ≡ (4 , 0) ∷ (2 , 1) ∷ (0 , 2) ∷ [])
          × (outcome-of tied 4 4 2 6 ≡ outcome ((4 , 0) ∷ (2 , 1) ∷ (0 , 2) ∷ []) exhausted)
pays-four = refl , refl , refl

four-skipped : skips (skipped (go 4 99 6)) ≡
    (4 , (y2 , false) ∷ (x4 , false) ∷ [])
  ∷ (3 , (y1 , false) ∷ (y2 , true) ∷ (x4 , false) ∷ [])
  ∷ (4 , (x3 , false) ∷ (x4 , true) ∷ [])
  ∷ (2 , (y2 , false) ∷ (x2 , false) ∷ (x3 , true) ∷ (x4 , true) ∷ [])
  ∷ (1 , (y1 , true) ∷ (y2 , true) ∷ (x2 , false) ∷ (x3 , true) ∷ (x4 , true) ∷ [])
  ∷ (2 , (x1 , false) ∷ (x2 , true) ∷ (x3 , true) ∷ (x4 , true) ∷ [])
  ∷ (1 , (y2 , true) ∷ (x1 , true) ∷ (x2 , true) ∷ (x3 , true) ∷ (x4 , true) ∷ [])
  ∷ []
four-skipped = refl

four-work : (visits (go 4 99 6) ≡ 30) × (looked (go 4 99 6) ≡ 32) × (reference-nodes 4 6 ≡ 67)
four-work = refl , refl , refl

-- Eight units need every coin, and the root says so.
pays-eight : (root-bits 8 ≡ just ((x4 , false) ∷ (y2 , false) ∷ [])) × (found (go 8 99 6) ≡ (4 , 2) ∷ [])
pays-eight = refl , refl

------------------------------------------------------------------------
-- 2. Contradictory. Nine units can't be paid. The root is skipped, before any choice.

too-much : (root-bits 9 ≡ nothing) × (found (go 9 99 6) ≡ []) × (skips (skipped (go 9 99 6)) ≡ (6 , []) ∷ [])
         × (visits (go 9 99 6) ≡ 0) × (looked (go 9 99 6) ≡ 2) × (said 9 99 6 ≡ it-is exhausted) × (reference-nodes 9 6 ≡ 54)
too-much = refl , refl , refl , refl , refl , refl , refl

------------------------------------------------------------------------
-- 3. Cut before the failure. With fuel 3 the reference is cut, and the pruned search
-- walks nothing, so its own status is `exhausted`. It says that it doesn't know. The
-- reference must then be searched for the status, all of it here.

cut-first : (outcome-of tied 9 4 2 3 ≡ outcome [] cut) × (walked (go 9 99 3) ≡ exhausted) × (said 9 99 3 ≡ not-known)
          × (settled-report 9 4 2 99 3 ≡ outcome [] cut) × (reference-nodes 9 3 ≡ 19)
cut-first = refl , refl , refl , refl , refl

-- Cut in the part that is walked: the status is known without more search.
cut-seen : (said 4 99 3 ≡ it-is cut) × (found (go 4 99 3) ≡ (4 , 0) ∷ [])
cut-seen = refl , refl

------------------------------------------------------------------------
-- 4. Undecided. A solver without budget refutes nothing, and the answers stay. One that
-- may look at one constraint at a time doesn't see the contradiction at the root. It sees
-- it one choice later, because a budget is given again at each choice.

no-budget : (found (go 4 0 6) ≡ found (go 4 99 6)) × (skips (skipped (go 4 0 6)) ≡ []) × (visits (go 4 0 6) ≡ 67) × (looked (go 4 0 6) ≡ 0)
no-budget = refl , refl , refl , refl

one-at-a-time : (skips (skipped (go 9 1 6)) ≡ (5 , (x4 , false) ∷ []) ∷ (5 , (x4 , true) ∷ []) ∷ [])
              × (visits (go 9 1 6) ≡ 1) × (looked (go 9 1 6) ≡ 3)
one-at-a-time = refl , refl , refl

------------------------------------------------------------------------
-- 5. The hint of a branch, moved above its sibling. After `x = 4` the hint says `y = 0`.
-- Above the choice of `x4` it loses the two other answers. So it isn't justified there.

raise : {n : Nat} {A : Set} → Hinted n A → Hinted n A
raise (under cs (choice i (under ds l) r)) = under cs (under ds (choice i l r))
raise h                                    = h

in-place moved : Hinted 6 (Nat × Nat)
in-place = hinted (Guard.sum payment) 4 (numbers 4 4 2) (pairᴸ (ones 4) (twos 2)) ks
moved    = raise in-place

moved-loses : (found (begin 6 (key ks) 99 6 moved) ≡ (4 , 0) ∷ []) × (erase moved ≡ erase in-place)
moved-loses = refl , refl

private
  number-of : {A : Set} → List A → Nat
  number-of []       = 0
  number-of (_ ∷ xs) = suc (number-of xs)

  one-isn't-three : 1 ≡ 3 → ⊥
  one-isn't-three ()

moved-unjustified : Justified 6 (key ks) moved → ⊥
moved-unjustified j = one-isn't-three (cong number-of (same-answers 6 (key ks) 99 6 moved j))

------------------------------------------------------------------------
-- 6. Where the guard is lost. The generated trees for nine and for ten units are equal,
-- because all their leaves fail. So nothing that reads only the tree finds the target.

lost : tree tied 9 4 2 ≡ tree tied 10 4 2
lost = refl

private
  nine-isn't-ten : 9 ≡ 10 → ⊥
  nine-isn't-ten ()

no-target : (read : Tree (Nat × Nat) → Nat) → ((t : Nat) → read (tree tied t 4 2) ≡ t) → ⊥
no-target read right = nine-isn't-ten (trans (sym (right 9)) (trans (cong read lost) (right 10)))

------------------------------------------------------------------------
-- 7. What the reader leaves alone. In `redrawn` the sum has a draw of its own. In
-- `forgiving` the subtraction stops at zero, so an overpaid sum passes.

left-alone : (guard-of redrawnᴱ ≡ nothing) × (guard-of forgivingᴱ ≡ nothing)
left-alone = refl , refl

-- The hint for zero units, put over `forgiving` all the same, loses an answer.
misread : Hinted 1 (Nat × Nat)
misread = under (announce one-key (bits (numbers 0 1 0) (just 0) (items (Guard.sum payment)))) (plain (numbers 0 1 0) one-key T T)
  where
  one-key = keys-of 1 0
  T = forgiving-tree 0 1 0

misread-loses : (answers (search 1 [] (forgiving-tree 0 1 0)) ≡ (1 , 0) ∷ (0 , 0) ∷ []) × (found (begin 1 (key (keys-of 1 0)) 99 1 misread) ≡ (0 , 0) ∷ [])
misread-loses = refl , refl

------------------------------------------------------------------------
-- 8. The second guard. Five units with the fee: `x + 2y = 4` again. This guard reads `y`
-- first, so the same three payments come in the opposite order.

with-fee : found (Fee.pruned 5 4 2 99 6) ≡ (0 , 2) ∷ (2 , 1) ∷ (4 , 0) ∷ []
with-fee = refl
