{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA30B, closed cases: CA29S's converse fails for a query whose answer has a key that
-- its guard didn't meet, and it holds for the same guard with another answer. A key that
-- only the answer has is outside the premises.
module CA30B.Controls where

open import Kics.Base
open import Kics.Runtime hiding (run; Verdict)
open import Kics.Types
open import Link.Read using (Envᴸ)
open import Meaning.Demand using (∅; _▸_; nat)
open import Search.Programs using (numᴸ)
open import CA15E.Assignments using (Assignment; Agrees)
open import CA18B.Justified using (Coveredᵀ)
open import CA19F.Package using (Route; hints-for; plain; route; tree)
open import CA19F.Program using (Point)
open import CA20F.Judge using (Verdict; it-is; unknown; too-little-fuel)
open import CA20F.Support using (support)
open import CA22L.Cost using (price)
open import CA27B.Right using (guard-at)
open import CA28O.Way using (Decided)
open import CA29S.Controls using (at-route; prices; seen; shown)
open import CA29S.Exact using (all-listed)
open import CA29S.Meet using (Witness)
open import CA30B.Behind
open import CA30B.Guard
open import CA30B.Queries

-- What is paid, and how far the two draws go
args : Nat → Nat → Nat → Envᴸ (∅ ▸ nat ▸ nat ▸ nat)
args t b c = ((tt , numᴸ t) , numᴸ b) , numᴸ c

-- The search with this fuel, and the search of the guard alone
both-searches : Nat → Decisions → Route → Status × Status
both-searches m δ (hints-for t P) = status (search m δ (guard-at t P)) , status (search m δ (alone t P))
both-searches m δ plain           = exhausted , exhausted

covered? : Route → Bool
covered? (hints-for t P) = by (all-listed (support P) (guard-at t P))
  where
  by : Maybe _ → Bool
  by (just _) = true
  by nothing  = false
covered? plain = true

-- If the guard alone ends with fuel for all open keys but one, no path is a witness.
no-witness : (r : Route) (m : Nat) (δ : Decisions) → at-route r λ t P → price (support P) δ ≡ suc m → status (search m δ (alone t P)) ≡ exhausted
           → (e : Assignment) → Agrees δ e → Witness δ e P → ⊥
no-witness (hints-for t P) m δ p x e a w = by _ (witness-alone t P m δ e p a w) x
  where
  by : (s : Status) → s ≡ cut → s ≡ exhausted → ⊥
  by cut       _ ()
  by exhausted () _
no-witness plain           m δ = tt

------------------------------------------------------------------------
-- 1. THE COUNTEREXAMPLE. `x` says whether the guard reads `u` or `v`, and the answer has both.
-- Three keys, all of them in the evidence. Nothing is due, so `u` or `v` has to be 0. The
-- path that pays with one of them then asks for the other one, and so it asks for all three.
-- All premises of `guard-path` hold: the keys, the price and the cut.

breaks : Route
breaks = route both-after-offer [] (args 0 1 1)

premises : (covered? breaks ≡ true) × (prices [] breaks ≡ 3) × (both-searches 2 [] breaks ≡ (cut , exhausted))
premises = refl , refl , refl

-- And no path is a witness.
no-way : at-route breaks λ t P → (e : Assignment) → Agrees [] e → Witness [] e P → ⊥
no-way = no-witness breaks 2 [] refl refl

-- What the search gives instead: a path that pays, and the key that only the answer asks for
the-key : (r : Route) (m : Nat) (δ : Decisions) → at-route r λ t P → price (support P) δ ≤ suc m → status (search m δ (guard-at t P)) ≡ cut → Maybe ID
the-key (hints-for t P) m δ h x = by (all-listed (support P) (guard-at t P))
  where
  only : (e : Assignment) → Witness δ e P ⊎ Only-behind t δ e P → Maybe ID
  only e (inl _)       = nothing
  only e (inr (i , _)) = just i
  by : Maybe _ → Maybe ID
  by nothing  = nothing
  by (just c) = let e , _ , w = resolved t P m δ c h x in only e w
the-key plain           m δ = tt

-- It is the key of `v`: the path found reads `u`.
of-v : ID
of-v = false ∷ false ∷ true ∷ []

behind-the-guard : the-key breaks 2 [] tt refl ≡ just of-v
behind-the-guard = refl

-- CA29S's client knows it all the same: it walks the path that pays, and that one is cut.
client : seen 9 2 [] both-after-offer (args 0 1 1) (λ _ → true) ≡ (cut , it-is cut , it-is cut)
client = refl

------------------------------------------------------------------------
-- 2. The neighbours, with the same guard

-- Nothing pays 9, so nobody gets to the answer.
unpaid : both-searches 2 [] (route both-after-offer [] (args 9 1 1)) ≡ (exhausted , exhausted)
unpaid = refl

-- The answer repeats what the guard has read.
one-only : (both-searches 2 [] (route one-after-offer [] (args 0 1 1)) ≡ (exhausted , exhausted))
         × (both-searches 1 [] (route one-after-offer [] (args 0 1 1)) ≡ (cut , cut))
one-only = refl , refl

-- `v` has no key. Then there is a witness, and the two searches agree again.
one-side : (prices [] (route both-after-offer [] (args 0 1 0)) ≡ 2) × (both-searches 1 [] (route both-after-offer [] (args 0 1 0)) ≡ (cut , cut))
one-side = refl , refl

------------------------------------------------------------------------
-- 3. After a decision. `x` was decided for `u`, so the guard hides the key of `v`. The
-- answer asks for it, and the same happens with two open keys.

x₀ : ID
x₀ = false ∷ false ∷ true ∷ true ∷ []

for-u : Decisions
for-u = (x₀ , false) ∷ []

decided-first : (prices for-u breaks ≡ 2) × (both-searches 1 for-u breaks ≡ (cut , exhausted))
decided-first = refl , refl

no-way-after : at-route breaks λ t P → (e : Assignment) → Agrees for-u e → Witness for-u e P → ⊥
no-way-after = no-witness breaks 1 for-u refl refl

------------------------------------------------------------------------
-- 4. A key that only the answer has. The guard's draws exclude each other, so a path meets two
-- of its three keys, and then the answer asks for `w`, which isn't in the evidence. The
-- search is cut with fuel for two, but not because of the evidence. Without the premise about
-- the keys the converse would be wrong.

spare : Route
spare = route spare-after-offer [] (tt , numᴸ 0)

not-covered : (covered? spare ≡ false) × (prices [] spare ≡ 3) × (both-searches 2 [] spare ≡ (cut , exhausted))
not-covered = refl , refl , refl

no-way-spare : at-route spare λ t P → (e : Assignment) → Agrees [] e → Witness [] e P → ⊥
no-way-spare = no-witness spare 2 [] refl refl

------------------------------------------------------------------------
-- 5. Is there a witness? One search of the guard says it.

witnessed? : Decisions → Route → Bool
witnessed? δ (hints-for t P) = shown (some-witness? t P δ)
witnessed? δ plain           = true

decided-by-one-search : (witnessed? [] breaks ≡ false) × (witnessed? [] (route both-after-offer [] (args 0 1 0)) ≡ true) × (witnessed? for-u breaks ≡ false)
decided-by-one-search = refl , refl , refl
