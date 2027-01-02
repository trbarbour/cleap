{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA38B: `bundle` without two branches. As in CA35B.Except, the tests stand behind the ordinary one, around the
-- pair, one inside the other. So the search asks no question for them. The function is translated and certified.
module CA38B.Two where

open import Kics.Base
open import Kics.Source
open import Kics.Runtime
open import Kics.Examples
open import Kics.Types using (Natᴸ)
open import Link.Certify
open import Search.Programs using (numᴸ)
open import CA11H.Workload using (minus; settled)
open import CA34A.Bundle using (x-at; y-at; z-at)
open import CA35B.Except

except-two : Nat → Nat → Nat → Nat → Nat → Nat → Nat → Pair
except-two b t c u v u′ v′ = bind x ⇐ upTo b inn (bind y ⇐ upTo x inn (bind z ⇐ upTo c inn
  settled (minus t ((x + suc (y + y)) + (z + (z + z))))
    (unless-zero (apart x u + apart y v) (unless-zero (apart x u′ + apart y v′) (pair (x + y) z)))))

unquoteDecl except-twoᴸ except-twoᴱ R-except-two = certify R-except (quote except-two) except-twoᴸ except-twoᴱ R-except-two

two-at : (s : Supply) (b t c u v u′ v′ : Nat) → Tree (Nat × Nat)
two-at s b t c u v u′ v′ = observePair (except-twoᴸ s (numᴸ b) (numᴸ t) (numᴸ c) (numᴸ u) (numᴸ v) (numᴸ u′) (numᴸ v′))

------------------------------------------------------------------------
-- What stands behind the ordinary test, with its places in the supply

module _ (s : Supply) (b c : Nat) where

  X Y Z : Natᴸ
  X = upToᴸ (x-at s) (numᴸ b)
  Y = upToᴸ (y-at s) X
  Z = upToᴸ (z-at s) (numᴸ c)

-- The places of a guard's call at the place n: the guard, the sum of the distances, the two distances
guard-place both-place x-place y-place : Supply → Supply
guard-place n = left (left n)
both-place  n = left (left (right (left n)))
x-place     n = left (left (right (left (right (left n)))))
y-place     n = left (left (right (right (left (right (left n))))))

first-place second-place pair-place : Supply → Supply
first-place  s = right (right (right (right (right s))))
second-place s = right (first-place s)
pair-place   s = left (left (left (right (second-place s))))

module _ (s : Supply) (b c : Nat) where

  -- How far the draws are from u and v
  distance : (n : Supply) (u v : Nat) → Natᴸ
  distance n u v = (both-place n +ᴸ apartᴸ (x-place n) (X s b c) (numᴸ u)) (apartᴸ (y-place n) (Y s b c) (numᴸ v))

  the-pair : Pairᴸ
  the-pair = pairᴸ ((pair-place s +ᴸ X s b c) (Y s b c)) (Z s b c)

  behind-second : (u′ v′ : Nat) → Pairᴸ
  behind-second u′ v′ = unless-zeroᴸ (guard-place (second-place s)) (distance (second-place s) u′ v′) the-pair

  behind-both : (u v u′ v′ : Nat) → Pairᴸ
  behind-both u v u′ v′ = unless-zeroᴸ (guard-place (first-place s)) (distance (first-place s) u v) (behind-second u′ v′)
