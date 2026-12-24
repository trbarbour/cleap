{-# OPTIONS --safe --cubical-compatible #-}

-- Two declarations of this step's own, certified by the unchanged generator into a
-- registry of this step's own. Their values are the same and their binders are not.
-- And one entry of the study whose text suggests something else than it means.
module CA12H.Programs where

open import Kics.Base
open import Kics.Source
open import Kics.Runtime
open import Kics.Examples
open import Kics.Bag using (cong)
open import Link.Certify
open import Meaning.Demand using (Exp; ∅; _▸_; nat; var; here; there; bindᵉ; call; ε)
open import Meaning.Answers using (results)
open import CA12H.Entries using (sourceOf; programOf)
open import CA12H.Origins using (origins)
open import CA12H.Shape using (shape)
import CA12H.Expected as Hand

outer inner : Nat
outer = bind x ⇐ coin inn (bind y ⇐ fresh coin inn x)
inner = bind x ⇐ coin inn (bind y ⇐ fresh coin inn y)

unquoteDecl outerᴸ outerᴱ R-outer = certify links (quote outer) outerᴸ outerᴱ R-outer
unquoteDecl innerᴸ innerᴱ R-inner = certify R-outer (quote inner) innerᴸ innerᴱ R-inner

own-links : Registry
own-links = R-inner

------------------------------------------------------------------------
-- Expected, by hand

two-draws : Exp (∅ ▸ nat ▸ nat) nat → Exp ∅ nat
two-draws b = bindᵉ (call Hand.coin ε) (bindᵉ (weak Hand.coin) b)
  where
  weak : Exp ∅ nat → Exp (∅ ▸ nat) nat
  weak c = call c ε

outer-source : sourceOf own-links outer ≡ two-draws (var (there here))
outer-source = refl
inner-source : sourceOf own-links inner ≡ two-draws (var here)
inner-source = refl

------------------------------------------------------------------------
-- What tells the two apart

-- Not the answers, not even with their multiplicity and order.
_ : results (sourceOf own-links outer) ≡ 0 ∷ 1 ∷ []
_ = refl
_ : results (sourceOf own-links inner) ≡ 0 ∷ 1 ∷ []
_ = refl

-- Not the origins either. Each program looks at one draw, and which of two equal
-- draws it is, is a matter of names.
same-look : origins (observeNat (programOf own-links outer [])) ≡ origins (observeNat (programOf own-links inner []))
same-look = refl

-- The source terms do.
different-binder : sourceOf own-links outer ≡ sourceOf own-links inner → ⊥
different-binder e = differ (cong shape e)
  where
  differ : shape outerᴱ ≡ shape innerᴱ → ⊥
  differ ()

-- And so do the identities, for one who knows where the generator puts things: what is
-- bound at the left, the body at the right, a callee at the left (Link.Places).
outer-place : observeNat (programOf own-links outer []) ≡ choice (left (left [])) (ret 0) (ret 1)
outer-place = refl
inner-place : observeNat (programOf own-links inner []) ≡ choice (left (left (right []))) (ret 0) (ret 1)
inner-place = refl

------------------------------------------------------------------------
-- letFresh = let x = fresh coin in x + x. One who reads `x` as one draw expects the
-- term of sharedCoin. The entry has that of freshCoins. All checks of the registry
-- accept it, rightly: it is what the elaborated declaration means.

let-entry : sourceOf links letFresh ≡ Hand.freshCoins
let-entry = refl
let-isn't-shared : sourceOf links letFresh ≡ Hand.sharedCoin → ⊥
let-isn't-shared e = differ (cong shape e)
  where
  differ : shape letFreshᴱ ≡ shape Hand.sharedCoin → ⊥
  differ ()
