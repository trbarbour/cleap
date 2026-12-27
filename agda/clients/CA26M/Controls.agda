{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA26M, closed cases with counts written by hand, and what goes wrong without each premise.
module CA26M.Controls where

open import Kics.Base
open import Kics.Runtime
open import Kics.Types
open import Link.Read using (Envᴸ)
open import Meaning.Demand using (Ctx ; ∅ ; _▸_ ; nat)
open import Search.Programs using (numᴸ)
open import Kics.Examples using (upToᴸ)
open import CA10F.Workload using (triangleᴸ ; looseᴸ)
open import CA21N.Programs using (capturedᴸ ; besideᴸ ; besideᴱ)
open import CA24N.Reuse using (its-keys)
open import CA26M.Count
open import CA26M.Order
open import CA26M.Forecast
open import CA26M.Programs

fields : Pairᴸ → Tree Nat × Tree Nat
fields (pairᴸ a b)     = observeNat a , observeNat b
fields (choiceᴾ i l r) = fail , fail
fields failᴾ           = fail , fail

-- Records, and successes of the first tree. Noted down are the keys of the second tree.
counts : Nat → Decisions → Tree Nat × Tree Nat → Nat × Nat
counts n δ (t , u) = records (its-keys u) n δ t , successes n δ t

at : (Supply → Natᴸ → Pairᴸ) → Nat → Tree Nat × Tree Nat
at f p = fields (f (left []) (numᴸ p))

------------------------------------------------------------------------
-- The number 2 and enough fuel. `x` is 2, 1 or 0.

-- x = 2 has three successes below it, 1 has two and 0 has one.
of-captured : counts 9 [] (at capturedᴸ 2) ≡ (3 , 6)
of-captured = refl

-- Each x has three.
of-early : counts 9 [] (at earlyᴸ 2) ≡ (3 , 9)
of-early = refl

of-triangle : counts 9 [] (at triangleᴸ 2) ≡ (3 , 3)
of-triangle = refl

-- Nothing is shared.
of-loose : counts 9 [] (at looseᴸ 2) ≡ (1 , 3)
of-loose = refl

-- SHARED KEYS ALONE DON'T TELL. `early` and `late` have the same number of successes, and both
-- decide on the two keys of `x`. The late ones are decided for each success anew.
of-late : counts 9 [] (at lateᴸ 2) ≡ (9 , 9)
of-late = refl

------------------------------------------------------------------------
-- The fuel. With two units each success of `captured 2` has a record of its own. With three all
-- six are found: 2 is chosen with one unit, and then two are left for the three below it.

two-units : counts 2 [] (at capturedᴸ 2) ≡ (2 , 2)
two-units = refl

three-units : counts 3 [] (at capturedᴸ 2) ≡ (3 , 6)
three-units = refl

------------------------------------------------------------------------
-- The environment. The criterion is asked about `beside x` with a caller who says that `x` holds
-- nothing but choices. For `suc (upTo 2)` that isn't true. Then `tops x` has one way, and there
-- are more records.

flat-number : Shape ∅
flat-number = shape any true nothing

no-word : Shape ∅
no-word = shape any false nothing

with-the-word : forecast besideᴱ (tt , flat-number) ≡ shared-first
with-the-word = refl

without-it : forecast besideᴱ (tt , no-word) ≡ unknown
without-it = refl

hidden : Natᴸ
hidden = sucᴸ (upToᴸ (right []) (numᴸ 2))

-- x = 3, 2 or 1 after the first field's own first choice, and again after it goes on
word-needed : (counts 9 [] (fields (besideᴸ (left []) hidden)) ≡ (6 , 9)) × (successes 9 [] (tops hidden) ≡ 1)
word-needed = refl , refl

------------------------------------------------------------------------
-- The criterion is careful. Under a `suc` the shared draws come first too, and it doesn't say so.

too-careful : (counts 9 [] (at under-sucᴸ 2) ≡ (3 , 6))
too-careful = refl
