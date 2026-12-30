{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA35B: `bundle` without one branch. The test "x is u and y is v" stands behind the ordinary
-- test, around the pair. So the search asks no question for it, and x and y are still there. All
-- functions are translated and certified on top of CA19F's registry.
module CA35B.Except where

open import Kics.Base
open import Kics.Source
open import Kics.Runtime
open import Kics.Examples
open import Link.Certify
open import CA11H.Workload using (minus; settled)
open import CA19F.Queries using (R-bundle)

one-down : Nat → Nat
one-down zero    = zero
one-down (suc n) = n

-- m less n, or 0
less-by : Nat → Nat → Nat
less-by m zero    = m
less-by m (suc n) = one-down (less-by m n)

-- How far two numbers are apart
apart : Nat → Nat → Nat
apart m n = less-by m n + less-by n m

-- The pair, unless the number is zero
unless-zero : Nat → Pair → Pair
unless-zero zero    p = pair failure failure
unless-zero (suc _) p = p

except : Nat → Nat → Nat → Nat → Nat → Pair
except b t c u v = bind x ⇐ upTo b inn (bind y ⇐ upTo x inn (bind z ⇐ upTo c inn
  settled (minus t ((x + suc (y + y)) + (z + (z + z)))) (unless-zero (apart x u + apart y v) (pair (x + y) z))))

unquoteDecl one-downᴸ one-downᴱ R-down = certify R-bundle (quote one-down) one-downᴸ one-downᴱ R-down
unquoteDecl less-byᴸ less-byᴱ R-less-by = certify R-down (quote less-by) less-byᴸ less-byᴱ R-less-by
unquoteDecl apartᴸ apartᴱ R-apart = certify R-less-by (quote apart) apartᴸ apartᴱ R-apart
unquoteDecl unless-zeroᴸ unless-zeroᴱ R-unless = certify R-apart (quote unless-zero) unless-zeroᴸ unless-zeroᴱ R-unless
unquoteDecl exceptᴸ exceptᴱ R-except = certify R-unless (quote except) exceptᴸ exceptᴱ R-except
