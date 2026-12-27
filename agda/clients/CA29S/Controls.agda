{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA29S, closed cases, each computed by Agda: a repeated key that does no harm, and the
-- ways in which one would: two draws that no path meets together, a key that a decision
-- hides, and a path that doesn't agree with the decisions.
module CA29S.Controls where

open import Kics.Base
open import Kics.Bag using (subst)
open import Kics.Runtime hiding (run; Verdict)
open import Kics.Types using (Pairᴸ; Natᴸ; choiceᴺ)
open import Link.Places using (Curried)
open import Link.Read using (Envᴸ)
open import Meaning.Demand using (Ctx; ∅; _▸_; nat; _⊗_; Exp)
open import Search.Programs using (numᴸ)
open import CA15E.Assignments using (Assignment; Agrees)
open import CA19F.Package using (Offer; Route; hints-for; plain; route; tree)
open import CA19F.Program using (Point)
open import CA19F.Queries using (weighed-offer; bundle-offer)
open import CA20F.Judge using (Verdict; it-is; unknown; too-little-fuel)
open import CA20F.Support using (support)
open import CA22L.Cost using (price)
open import CA27B.Controls using (three)
open import CA27B.Numbers using (go-on; AlongC)
open import CA27B.Right using (Through; guard-at)
open import CA28O.Preset
open import CA28O.Use using (one-search; told)
import CA28O.Use as Landed
open import CA28O.Way using (Decided; all-on)
open import CA29S.Exact using (all-listed; guard-path)
open import CA29S.Meet
open import CA29S.Queries
open import CA29S.Use
open import CA29S.Weighed using (weighed-args; ask-weighed)

module _ {Δ : Ctx} {e : Exp Δ (nat ⊗ nat)} {f : Supply → Curried Δ Pairᴸ} (k m : Nat) (δ : Decisions) (o : Offer e f) (γ : Envᴸ Δ) (p : Assignment) where

  -- The ordinary search, and what is told with this path: by CA28O, and here
  seen : Status × Verdict × Verdict
  seen = status (search m δ (tree o [] γ)) , snd (Landed.ask-tried-after k m o [] γ δ p) , snd (ask-tried k m o [] γ δ p)

prices : Decisions → Route → Nat
prices δ (hints-for _ P) = price (support P) δ
prices δ plain           = 0

at-route : Route → (Nat → Point → Set) → Set
at-route (hints-for t P) F = F t P
at-route plain           F = ⊤

shown : {P : Set} → Decided P → Bool
shown (inl _) = true
shown (inr _) = false

-- Is the path a witness while the decisions are not yet taken?
accepted : Decisions → Assignment → Route → Bool
accepted δ e (hints-for _ P) = shown (witness? e δ P)
accepted δ e plain           = true

-- A witness would have made the search pay the price.
unpaid : (r : Route) (m : Nat) (δ : Decisions) (e : Assignment) → Agrees δ e
       → at-route r λ t P → Exhausted (status (search m δ (guard-at t P))) → (price (support P) δ ≤ m → ⊥) → Witness δ e P → ⊥
unpaid (hints-for t P) m δ e a x n w = n (witness-paid t P m δ e a w x)
unpaid plain           m δ e a       = tt

------------------------------------------------------------------------
-- 1. `weighed` with `x` up to 2: two keys, each of them three times in `y` and once in `x`.

x₀ : ID
x₀ = false ∷ false ∷ []

repeated : (seen 9 1 [] weighed-offer (weighed-args 2 99) all-on ≡ (cut , unknown too-little-fuel , it-is cut))
         × (seen 9 2 [] weighed-offer (weighed-args 2 99) all-on ≡ (exhausted , it-is exhausted , it-is exhausted))
repeated = refl , refl

-- `y + x` is 11 for the second value of `x`, 2, and 7 for 1.
its-outcome : (ask-weighed [] 2 11 9 1 ≡ outcome ((2 , 9) ∷ []) cut) × (ask-weighed [] 2 7 9 1 ≡ outcome [] cut)
its-outcome = refl , refl

-- CA27B has no path for it: at the first key of `y` both sides have the keys of `x`.
none-before : (e : Assignment) → at-route (route weighed-offer [] (weighed-args 1 9)) λ _ P → Through [] e P → ⊥
none-before e (h , _) = by (e x₀) h
  where
  by : (b : Bool) → AlongC b [] e _ _ → ⊥
  by false (_ , s) = s x₀ (inl tt , refl) refl
  by true  (_ , s) = s x₀ (inl tt , refl) refl

------------------------------------------------------------------------
-- 2. Conflicting choices. `y` draws if `x` is zero and `z` if it isn't, so the key of `x`
-- would have to be both. Three keys, no path has more than two, and "cut" would be wrong.

conflict : (seen 9 2 [] crossed-offer (tt , numᴸ 9) all-on ≡ (exhausted , unknown too-little-fuel , unknown too-little-fuel))
         × (prices [] (route crossed-offer [] (tt , numᴸ 9)) ≡ 3)
         × (told (snd (one-search 9 2 (route crossed-offer [] (tt , numᴸ 9)) (tree crossed-offer [] (tt , numᴸ 9)))) ≡ cut)
conflict = refl , refl , refl

-- No path is a witness.
no-way : (e : Assignment) → at-route (route crossed-offer [] (tt , numᴸ 9)) λ _ P → Witness [] e P → ⊥
no-way e = unpaid (route crossed-offer [] (tt , numᴸ 9)) 2 [] e (λ _ _ ()) tt λ ()

-- With `x` decided one of the draws is gone.
decided-first : (seen 9 0 ((x₀ , false) ∷ []) crossed-offer (tt , numᴸ 9) all-on ≡ (cut , it-is cut , it-is cut))
              × (seen 9 1 ((x₀ , false) ∷ []) crossed-offer (tt , numᴸ 9) all-on ≡ (exhausted , it-is exhausted , it-is exhausted))
decided-first = refl , refl

-- CA28O's dependent draw has no witness either.
still-no-way : (e : Assignment) → at-route (route bundle-offer [] (three 2 0 0)) λ _ P → Witness [] e P → ⊥
still-no-way e = unpaid (route bundle-offer [] (three 2 0 0)) 3 [] e (λ _ _ ()) tt λ ()

------------------------------------------------------------------------
-- 3. A hidden key. `x` is `w` or nothing, and `c₀` was decided for nothing. So `x` hides the
-- key of `w`, which is open and in the evidence. If the sum reads `w` as well, the path meets
-- it there, and the witness needs no change of the query. If not, no path meets it: the
-- search ends with no fuel, and the price is one.

c₀ : ID
c₀ = false ∷ false ∷ true ∷ []

nothing-kept : Decisions
nothing-kept = (c₀ , false) ∷ []

both-args : Nat → Nat → Envᴸ (∅ ▸ nat ▸ nat)
both-args b t = (tt , numᴸ b) , numᴸ t

met-elsewhere : (accepted nothing-kept (go-on nothing-kept) (route kept-and-read-offer [] (both-args 1 9)) ≡ true)
              × (prices nothing-kept (route kept-and-read-offer [] (both-args 1 9)) ≡ 1)
met-elsewhere = refl , refl

hidden : (status (search 0 nothing-kept (tree kept-only-offer [] (both-args 1 9))) ≡ exhausted)
       × (prices nothing-kept (route kept-only-offer [] (both-args 1 9)) ≡ 1)
hidden = refl , refl

no-way-before : (e : Assignment) → Agrees nothing-kept e → at-route (route kept-only-offer [] (both-args 1 9)) λ _ P → Witness nothing-kept e P → ⊥
no-way-before e a = unpaid (route kept-only-offer [] (both-args 1 9)) 0 nothing-kept e a tt λ ()

-- With the decision taken first the key is no longer in the evidence.
taken-first : (prices [] (route-after nothing-kept (route kept-only-offer [] (both-args 1 9))) ≡ 0)
            × (seen 9 0 nothing-kept kept-only-offer (both-args 1 9) all-on ≡ (exhausted , it-is exhausted , it-is exhausted))
            × (seen 9 0 nothing-kept kept-and-read-offer (both-args 1 9) all-on ≡ (cut , it-is cut , it-is cut))
taken-first = refl , refl , refl

-- The path has to agree with the decisions. The one that always goes on meets the key, but
-- the search doesn't take it.
must-agree : (accepted nothing-kept all-on (route kept-only-offer [] (both-args 1 9)) ≡ true)
           × (accepted nothing-kept (go-on nothing-kept) (route kept-only-offer [] (both-args 1 9)) ≡ false)
must-agree = refl , refl

------------------------------------------------------------------------
-- 4. The converse at work: `weighed` is cut with fuel for one of two keys, and the proof of
-- that gives a path.

-- The bit of the path for the first key, if there is a path
first-bit : (r : Route) (m : Nat) → at-route r (λ t P → status (search m [] (guard-at t P)) ≡ cut → price (support P) [] ≤ suc m → Maybe Bool)
first-bit (hints-for t P) m x h = by (all-listed (support P) (guard-at t P))
  where
  by : Maybe _ → Maybe Bool
  by nothing  = nothing
  by (just k) = let e , _ = guard-path t P m [] k h x in just (e x₀)
first-bit plain           m = tt

found-path : first-bit (route weighed-offer [] (weighed-args 2 99)) 1 refl tt ≡ just true
found-path = refl
