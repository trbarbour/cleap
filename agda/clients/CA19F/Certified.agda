{-# OPTIONS --safe --cubical-compatible #-}

-- One pruned search in place of the ordinary one, for whoever can show that a query is a
-- chain: each draw is `upTo` with a numeral, or a numeral itself, and then comes the test.
-- Import it in place of CA19F.Client. That stays the default, and it asks for no evidence.
--
--   ask-chain o s γ d c k m           the outcome of `search m []`, with a budget of k
--   ask-chain-after o s γ d c k m δ   the outcome of `search m δ`, after the decisions δ
--
-- The status is always told: where the pruned search leaves it open, it is "cut". This is
-- true of chains only, so a caller hands over two pieces of evidence. Nothing looks for them.
--
--   d : Drawn-all Δ γ       every argument is a numeral or an `upTo` of one
--   c : Chain-offer o s γ   so is every draw of the program, with these arguments
--
-- Both are lists, one `a-numeral n refl` or `an-upTo _ n refl` for each number, and hold for
-- all numbers n at once. A closed draw up to 0 is `a-numeral 0 refl`. CA30A.Caller shows
-- both for a query of its own. An offer without a package has the trivial `c`, and gets the
-- ordinary search.
--
-- The search is that of step CA28O and the evidence that of CA27B. Nothing is defined here.
module CA19F.Certified where

open import CA19F.Package public using (Offer; tree)
open import CA27B.Chains public using (Drawn-number; a-numeral; an-upTo; Drawn-all; Chain-offer)
open import CA28O.Chains public using (ask-chain; ask-chain-after)

-- chain-right:       ask-chain o s γ d c k m ≡ search m [] (tree o s γ)
-- chain-after-right: ask-chain-after o s γ d c k m δ ≡ search m δ (tree o s γ)
open import CA28O.ChainsRight public using (chain-right; chain-after-right)
