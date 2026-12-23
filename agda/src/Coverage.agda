{-# OPTIONS --safe --cubical-compatible #-}

-- What is known about each entry of the registry. Agda checks that every entry
-- has a line, so a new one needs its own. The kind is written by hand: where the
-- proof is, or that there is none.
module Coverage where

open import Kics.Base
open import Kics.Bag using (each; one)
open import Kics.Examples hiding (one)
import Kics.Examples as X
open import Link.Certify using (Registry; FunLink)
open import Agda.Builtin.Reflection using (Name)

data Evidence : Set where
  reusable   : Evidence  -- open: a proof for all arguments, that callers use (Link.Double, Reuse)
  composed   : Evidence  -- closed: the statement, from the reusable proofs (Reuse)
  finite     : Evidence  -- closed: the statement, by computing both bags (Agreement)
  structural : Evidence  -- open: only the comparison by `certify`

coverage : List (Σ Name λ _ → Evidence)
coverage =
    (quote _+_ , reusable) ∷ (quote coin , composed) ∷ (quote X.one , structural) ∷ (quote upTo , structural)
  ∷ (quote twice , structural) ∷ (quote double , reusable) ∷ (quote sharedCoin , composed) ∷ (quote freshCoins , finite)
  ∷ (quote sharedByCall , composed) ∷ (quote ignoredCoin , finite) ∷ (quote ignoredFailure , finite) ∷ (quote sharedPair , composed)
  ∷ (quote doubleRec , finite) ∷ (quote contracted , composed) ∷ (quote upToThree , finite) ∷ (quote differentBinders , structural)
  ∷ (quote failedSum , finite) ∷ (quote unusedFailure , finite) ∷ (quote freshPair , finite) ∷ (quote twoWayPair , finite)
  ∷ (quote shared , structural) ∷ (quote sharedOnce , finite) ∷ (quote weigh , structural) ∷ (quote weighed , finite)
  ∷ (quote letFresh , finite) ∷ (quote boundFresh , composed) ∷ (quote orderedPair , composed) ∷ (quote again , reusable)
  ∷ (quote other , reusable) ∷ (quote againAlone , composed) ∷ (quote otherAlone , composed) ∷ (quote withAgain , composed)
  ∷ (quote withOther , composed) ∷ (quote withDouble , composed) ∷ (quote twoOthers , composed) ∷ (quote isZero , structural)
  ∷ (quote sucFailure , finite) ∷ (quote zeroTest , finite) ∷ (quote failedTest , finite) ∷ []

-- The registry has its newest entry first.
newest-first : List Name → List (Σ Name λ _ → Evidence) → List Name
newest-first done []             = done
newest-first done ((f , _) ∷ cs) = newest-first (f ∷ done) cs

every-entry : newest-first [] coverage ≡ each (Registry.functions links) (λ l → one (FunLink.source l))
every-entry = refl
