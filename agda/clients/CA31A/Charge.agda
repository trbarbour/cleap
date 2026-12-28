{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA31A, where the generator stops: the connector charge q arrives at run time, and a long
-- piece takes 3 + q. That needs a product of two numbers, and the packages have sums only.
-- The offer says so and has no package, so the certified call is the ordinary search. Its
-- answers are right and nothing is pruned. With a charge that is written out, as in `joined`
-- and `heavy`, there is a package.
module CA31A.Charge where

open import Kics.Base
open import Kics.Source
open import Kics.Runtime
open import Kics.Examples
open import Link.Certify
open import Search.Programs using (numᴸ)
open import CA11H.Workload using (minus; settled)
open import CA19F.HandOver using (hand-over)
open import CA19F.Package using (ordinary)
open import CA19F.Queries using (_×ⁿ_; R-×)
open import CA19F.Certified
open import CA31A.Stock using (numbers; start; ask-joined; ask-heavy)

charged : Nat → Nat → Nat → Nat → Pair
charged t b c q = bind x ⇐ upTo b inn (bind y ⇐ upTo c inn settled (minus t (x + ((y + (y + y)) + (y ×ⁿ q)))) (pair x y))

unquoteDecl chargedᴸ chargedᴱ R-charged = certify R-× (quote charged) chargedᴸ chargedᴱ R-charged
unquoteDecl charged-offer = hand-over R-charged (quote charged) charged-offer

no-package : charged-offer ≡ ordinary "a number is not a sum of variables and units"
no-package = refl

-- Without a package there is nothing to show about the draws, and the evidence is `tt`.
ask-charged : (t b c q fuel : Nat) → Outcome (Nat × Nat)
ask-charged t b c q fuel = ask-chain charged-offer start (numbers t b c , numᴸ q) ((((tt , a-numeral t refl) , a-numeral b refl) , a-numeral c refl) , a-numeral q refl) tt 9 fuel

only-the-search : (t b c q fuel : Nat) → ask-charged t b c q fuel ≡ search fuel [] (tree charged-offer start (numbers t b c , numᴸ q))
only-the-search t b c q fuel = refl

-- The same answers as the two problems with a written charge
one-and-two : (ask-charged 4 4 2 1 6 ≡ ask-joined 9 4 4 2 6) × (ask-charged 5 4 2 2 6 ≡ ask-heavy 9 5 4 2 6)
one-and-two = refl , refl
