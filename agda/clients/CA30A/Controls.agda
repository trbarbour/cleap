{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA30A, closed cases, each computed by Agda with results written by hand. The parcel
-- of `Caller` has one key for each stamp that may be taken, asked in the order x, y, z.
module CA30A.Controls where

open import Kics.Base
open import Kics.Runtime using (ID; Decisions; Outcome; outcome; exhausted; cut; status; search)
open import Kics.Examples using (upToᴸ)
open import Link.Read using (Envᴸ)
open import Meaning.Demand using (Ctx; ∅; _▸_; nat)
open import Search.Programs using (numᴸ)
open import CA15E.Prune using (Told; it-is; not-known)
import CA19F.Client as Client
import CA19F.Improved as Improved
open import CA19F.Certified
open import CA19F.Queries using (area-offer; bundle-offer)
open import CA30A.Caller

ordinary : (m : Nat) → Decisions → (t a b c : Nat) → Outcome (Nat × Nat)
ordinary m δ t a b c = search m δ (tree stamps-offer [] (arguments t a b c))

-- Certified, installed, improved, ordinary
all-four : (k m t a b c : Nat) → Outcome (Nat × Nat) × Outcome (Nat × Nat) × Outcome (Nat × Nat) × Outcome (Nat × Nat)
all-four k m t a b c = ask-stamps [] k m t a b c , Client.ask k m stamps-offer [] (arguments t a b c) , Improved.ask k m stamps-offer [] (arguments t a b c) , ordinary m [] t a b c

each : {A : Set} → A → A × A × A × A
each r = r , r , r , r

-- The certified call and the ordinary search, after decisions
after : (k m : Nat) → Decisions → (t a b c : Nat) → Outcome (Nat × Nat) × Outcome (Nat × Nat)
after k m δ t a b c = ask-stamps-after [] k m t a b c δ , ordinary m δ t a b c

both : {A : Set} → A → A × A
both r = r , r

------------------------------------------------------------------------
-- 1. Fresh calls. One stamp of each kind, so three keys.

-- Three units: one of the unit stamps and the double one. Two ways, and the reply is the same.
twice-the-same : all-four 9 3 3 1 1 1 ≡ each (outcome ((1 , 1) ∷ (1 , 1) ∷ []) exhausted)
twice-the-same = refl

-- With fuel for two keys no way comes to its end.
one-too-few : all-four 9 2 3 1 1 1 ≡ each (outcome [] cut)
one-too-few = refl

-- With two red stamps `x = 2` needs one key and `x = 1` two. Fuel for three finds one way.
some-and-cut : all-four 9 3 4 2 1 1 ≡ each (outcome ((2 , 1) ∷ []) cut)
some-and-cut = refl

-- Nothing pays seven. The solver refutes all at once, and it is still "cut" with too little
-- fuel, because the ordinary search asks for every draw before it looks at the price.
unpayable : (all-four 9 3 7 1 1 1 ≡ each (outcome [] exhausted)) × (all-four 9 2 7 1 1 1 ≡ each (outcome [] cut))
unpayable = refl , refl

-- Zero fuel is enough if there is nothing to choose.
zero-fuel : (all-four 9 0 3 1 1 1 ≡ each (outcome [] cut)) × (all-four 9 0 0 0 0 0 ≡ each (outcome ((0 , 0) ∷ []) exhausted)) × (all-four 9 0 1 0 0 0 ≡ each (outcome [] exhausted))
zero-fuel = refl , refl , refl

-- A budget of zero saves nothing and changes nothing.
zero-budget : (all-four 0 3 3 1 1 1 ≡ each (outcome ((1 , 1) ∷ (1 , 1) ∷ []) exhausted)) × (all-four 0 2 7 1 1 1 ≡ each (outcome [] cut))
zero-budget = refl , refl

-- What the certificate adds: without it both installed clients leave this status open, and
-- their `ask` searches again.
not-told : (snd (Client.ask-quick 9 2 stamps-offer [] (arguments 7 1 1 1)) ≡ not-known) × (snd (Improved.ask-quick 9 2 stamps-offer [] (arguments 7 1 1 1)) ≡ not-known)
not-told = refl , refl

------------------------------------------------------------------------
-- 2. After decisions. `first` is the key of `x` : `false` takes the red stamp.

first unasked : ID
first   = false ∷ false ∷ []
unasked = true ∷ []

preset : (after 9 2 ((first , false) ∷ []) 3 1 1 1 ≡ both (outcome ((1 , 1) ∷ []) exhausted)) × (after 9 2 ((first , true) ∷ []) 2 1 1 1 ≡ both (outcome ((0 , 1) ∷ []) exhausted))
preset = refl , refl

preset-cut : after 9 1 ((first , false) ∷ []) 3 1 1 1 ≡ both (outcome [] cut)
preset-cut = refl

-- With two red stamps the decision for `x = 2` leaves its second key open. No path asks for
-- it, and fuel for the other two is enough. This is why the decisions go into the numbers.
passed-over : after 9 2 ((first , false) ∷ []) 4 2 1 1 ≡ both (outcome ((2 , 1) ∷ []) exhausted)
passed-over = refl

-- The first entry of a key counts, and a key of no draw changes nothing.
entries : (after 9 2 ((first , false) ∷ (first , true) ∷ []) 3 1 1 1 ≡ both (outcome ((1 , 1) ∷ []) exhausted)) × (after 9 3 ((unasked , true) ∷ []) 3 1 1 1 ≡ both (outcome ((1 , 1) ∷ (1 , 1) ∷ []) exhausted))
entries = refl , refl

------------------------------------------------------------------------
-- 3. Offers without a package, and a target that is drawn, have evidence too. They get the
-- ordinary search.

no-package : ask-chain area-offer [] (((tt , numᴸ 4) , numᴸ 2) , numᴸ 3) (((tt , a-numeral 4 refl) , a-numeral 2 refl) , a-numeral 3 refl) tt 9 5 ≡ outcome ((2 , 2) ∷ []) exhausted
no-package = refl

-- The parcel costs 1 or 0, by a key of its own, and there is one red stamp. A draw up to 0
-- is the numeral 0. (With `an-upTo _ 0 refl` Agda can't find the supply.)
some-cost : Envᴸ Four
some-cost = (((tt , upToᴸ (true ∷ true ∷ true ∷ []) (numᴸ 1)) , numᴸ 1) , numᴸ 0) , numᴸ 0

drawn-cost : ask-chain stamps-offer [] some-cost (((((tt , an-upTo _ 1 refl) , a-numeral 1 refl) , a-numeral 0 refl) , a-numeral 0 refl)) (an-upTo _ 1 refl , a-numeral 0 refl , a-numeral 0 refl , tt) 9 2
           ≡ outcome ((1 , 0) ∷ (0 , 0) ∷ []) exhausted
drawn-cost = refl

------------------------------------------------------------------------
-- 4. No chain. In `bundle` the second draw goes up to the first, so nobody can write its
-- evidence (refused `CA30A.Dependent`). This is its ordinary answer. The search ends, the
-- quick clients can't tell, and "cut" would be wrong.

dependent : Envᴸ (∅ ▸ nat ▸ nat ▸ nat)
dependent = ((tt , numᴸ 2) , numᴸ 0) , numᴸ 0

ordinary-answer : (search 3 [] (tree bundle-offer [] dependent) ≡ outcome [] exhausted) × (Client.ask 9 3 bundle-offer [] dependent ≡ outcome [] exhausted)
                × (snd (Client.ask-quick 9 3 bundle-offer [] dependent) ≡ not-known)
ordinary-answer = refl , refl , refl
