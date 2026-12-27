{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA28O, closed cases, each computed by Agda: where "cut" is right, the two ways in
-- which it would be wrong, and what is told there.
module CA28O.Controls where

open import Kics.Base
open import Kics.Runtime hiding (run; Verdict)
open import Kics.Types using (Pairᴸ)
open import Link.Places using (Curried)
open import Link.Read using (Envᴸ)
open import Meaning.Demand using (Ctx; nat; _⊗_; Exp)
open import CA15E.Assignments using (Assignment; Agrees)
open import CA18B.Hints using (size)
open import CA19F.Package using (Offer; Route; hints-for; plain; route; tree)
open import CA19F.Program using (Point)
open import CA19F.Queries using (change-offer; bundle-offer)
open import CA20F.Judge using (Verdict; it-is; unknown; too-little-fuel)
open import CA20F.Support using (support)
open import CA20F.Use using (the-sum's)
import CA20F.Use as Short
open import CA22L.Cost using (price)
open import CA27B.Controls using (three; x₀)
open import CA27B.Right using (Through; guard-at; sum-paid)
open import CA28O.Chains
open import CA28O.Preset
open import CA28O.Use
open import CA28O.Way

module _ {Δ : Ctx} {e : Exp Δ (nat ⊗ nat)} {f : Supply → Curried Δ Pairᴸ} (k m : Nat) (δ : Decisions) (o : Offer e f) (γ : Envᴸ Δ) (p : Assignment) where

  -- The ordinary search, the verdict of CA20F's evidence after the decisions are taken, and
  -- what is told with this path
  seen : Status × Verdict × Verdict
  seen = status (search m δ (tree o [] γ)) , snd (one-search k m (route-after δ (route o [] γ)) (tree-after δ (tree o [] γ))) , snd (ask-tried-after k m o [] γ δ p)

------------------------------------------------------------------------
-- 1. A chain. `change` with `x` up to 2 and `y` up to 1 has three keys, and nothing pays 9.

below-the-price : seen 9 2 [] change-offer (three 9 2 1) all-on ≡ (cut , unknown too-little-fuel , it-is cut)
below-the-price = refl

at-the-price : seen 9 3 [] change-offer (three 9 2 1) all-on ≡ (exhausted , it-is exhausted , it-is exhausted)
at-the-price = refl

-- The whole outcome, with answers. Four is paid in two ways, and fuel for two keys finds one.
some-answers : (ask-change 9 2 [] 4 2 1 ≡ search 2 [] (tree change-offer [] (three 4 2 1))) × (ask-change 9 2 [] 4 2 1 ≡ outcome ((2 , 1) ∷ []) cut)
some-answers = refl , refl

------------------------------------------------------------------------
-- 2. A draw that depends on another one: four keys, and no path has more than three. The
-- search ends with fuel for three, and "cut" would be wrong.

unfounded : (seen 9 3 [] bundle-offer (three 2 0 0) all-on ≡ (exhausted , unknown too-little-fuel , unknown too-little-fuel))
          × (told (snd (one-search 9 3 (route bundle-offer [] (three 2 0 0)) (tree bundle-offer [] (three 2 0 0)))) ≡ cut)
unfounded = refl , refl

at-route : Route → (Nat → Point → Set) → Set
at-route (hints-for t P) F = F t P
at-route plain           F = ⊤

-- A path would have made the search pay the price.
unpaid : (r : Route) (m : Nat) (δ : Decisions) (e : Assignment) → Agrees δ e
       → at-route r λ t P → Exhausted (status (search m δ (guard-at t P))) → (price (support P) δ ≤ m → ⊥) → Through δ e P → ⊥
unpaid (hints-for t P) m δ e a x n h = n (sum-paid t P m δ e a h x)
unpaid plain           m δ e a       = tt

-- No path gives a certificate. If one did, the search would have paid for four keys.
no-way : (e : Assignment) → at-route (route bundle-offer [] (three 2 0 0)) λ _ P → Through [] e P → ⊥
no-way e = unpaid (route bundle-offer [] (three 2 0 0)) 3 [] e (λ _ _ ()) tt λ ()

-- With `x` up to 1 there is one, but it isn't the way that goes on: `y` has a key only if
-- `x` stops. The user names the path.
stops-first : Assignment
stops-first = but-at x₀

branching-less : (seen 9 1 [] bundle-offer (three 1 9 0) stops-first ≡ (cut , unknown too-little-fuel , it-is cut))
               × (seen 9 1 [] bundle-offer (three 1 9 0) all-on ≡ (cut , unknown too-little-fuel , unknown too-little-fuel))
branching-less = refl , refl

------------------------------------------------------------------------
-- 3. `x` was decided for its first value. The next key of `x` is open, and no path that
-- agrees with the decision asks for it. A search with fuel for one key ends, and the price
-- is two.

stopped : Decisions
stopped = (x₀ , false) ∷ []

prices : Decisions → Route → Nat
prices δ (hints-for _ P) = price (support P) δ
prices δ plain           = 0

blocked : (status (search 1 stopped (tree change-offer [] (three 9 2 1))) ≡ exhausted) × (prices stopped (route change-offer [] (three 9 2 1)) ≡ 2)
blocked = refl , refl

no-way-before : (e : Assignment) → Agrees stopped e → at-route (route change-offer [] (three 9 2 1)) λ _ P → Through stopped e P → ⊥
no-way-before e a = unpaid (route change-offer [] (three 9 2 1)) 1 stopped e a tt λ ()

-- With the decision taken first, `x` is a numeral. The price is one, and the way is open.
unblocked : (prices [] (route-after stopped (route change-offer [] (three 9 2 1))) ≡ 1)
          × (seen 9 1 stopped change-offer (three 9 2 1) all-on ≡ (exhausted , it-is exhausted , it-is exhausted))
          × (seen 9 0 stopped change-offer (three 9 2 1) all-on ≡ (cut , unknown too-little-fuel , it-is cut))
unblocked = refl , refl , refl

-- After the other decision the way was open before, too.
went-on : (prices ((x₀ , true) ∷ []) (route change-offer [] (three 9 2 1)) ≡ 2)
        × (seen 9 1 ((x₀ , true) ∷ []) change-offer (three 9 2 1) all-on ≡ (cut , unknown too-little-fuel , it-is cut))
went-on = refl , refl

-- A decision can open a way as well: with `x` decided, `y` is a chain.
opened : seen 9 1 stopped bundle-offer (three 2 9 0) all-on ≡ (cut , unknown too-little-fuel , it-is cut)
opened = refl

-- An empty fuel, and a budget of nothing
least : (seen 0 0 [] change-offer (three 9 2 1) all-on ≡ (cut , it-is cut , it-is cut)) × (ask-change 0 0 [] 0 0 0 ≡ outcome ((0 , 0) ∷ []) exhausted)
least = refl , refl
