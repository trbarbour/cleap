{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA30C, closed cases, each computed by Agda: a path that misses the last key, two draws
-- that need opposite bits of one key, a failure on the way, and decisions that come twice.
module CA30C.Controls where

open import Kics.Base
open import Kics.Bag using (trans)
open import Kics.Runtime hiding (run; Verdict)
open import Kics.Types
open import Link.Read using (Envᴸ; valueᴸ)
open import Meaning.Demand using (Ctx; ∅; _▸_; nat; here; there)
open import Search.Programs using (numᴸ)
open import CA15E.Assignments using (Assignment)
open import CA18B.Hints using (Item; unit; at; items)
open import CA19F.Package using (Route; hints-for; plain; route)
open import CA19F.Program using (Point)
open import CA19F.Queries using (weighed-offer)
open import CA19G.Index using (Index; none)
open import CA20F.Judge using (it-is; unknown; too-little-fuel)
open import CA20F.Support using (read)
open import CA28O.Way using (all-on)
open import CA29S.Controls using (no-way)
open import CA29S.Meet using (Witness-route; witness-route?)
open import CA29S.Queries using (crossed-offer)
open import CA29S.Weighed using (weighed-args)
open import CA30C.Once
open import CA30C.Path
open import CA30C.Use

-- What CA29S says of a path, and what one walk says
asked : Assignment → Route → Bool × Bool
asked e r = shown (witness-route? e r) , shown (once-route? e r)

------------------------------------------------------------------------
-- 1. `weighed` with `x` up to 2: two keys, each of them many times. A path that says no at
-- the last key has met it, and one that says no before it hasn't.

two : Route
two = route weighed-offer [] (weighed-args 2 99)

x₀ x₁ : ID
x₀ = false ∷ false ∷ []
x₁ = false ∷ true ∷ false ∷ false ∷ []

goes-on : asked all-on two ≡ (true , true)
goes-on = refl

stops-last : shown (path-route? ((x₁ , false) ∷ []) two) ≡ true
stops-last = refl

misses-last : shown (path-route? ((x₀ , false) ∷ []) two) ≡ false
misses-last = refl

-- The client tells the same.
told-of : (snd (ask-path 9 1 weighed-offer [] (weighed-args 2 99) [] ((x₁ , false) ∷ [])) ≡ it-is cut)
        × (snd (ask-path 9 1 weighed-offer [] (weighed-args 2 99) [] ((x₀ , false) ∷ [])) ≡ unknown too-little-fuel)
told-of = refl , refl

------------------------------------------------------------------------
-- 2. `crossed`: one draw comes if `x` is zero, the other one if it isn't. No path is a
-- witness, so no path is accepted.

opposite : Route
opposite = route crossed-offer [] (tt , numᴸ 9)

never : (e : Assignment) → shown (once-route? e opposite) ≡ false
never e = by (once-route? e opposite)
  where
  by : (d : _) → shown {P = Witness-route e opposite} d ≡ false
  by (inl w) = ⊥-elim (no-way e w)
  by (inr _) = refl

-- A walk that takes both sides of a choice marks all keys. It would accept every sum, and
-- this one wrongly.
module _ {Γ : Ctx} (γ : Envᴸ Γ) where

  both-sides : Natᴸ → Index ⊤ → Index ⊤
  both-sides zeroᴸ           t = t
  both-sides (sucᴸ a)        t = both-sides a t
  both-sides (choiceᴺ j l r) t = both-sides r (both-sides l (mark j t))
  both-sides failᴺ           t = t

  loose : List (Item Γ) → Index ⊤ → Index ⊤
  loose []          t = t
  loose (unit ∷ us) t = loose us t
  loose (at x ∷ us) t = loose us (both-sides (valueᴸ x γ) t)

all-in : List ID → Index ⊤ → Bool
all-in []       t = true
all-in (i ∷ is) t = by (has i t)
  where
  by : Bool → Bool
  by true  = all-in is t
  by false = false

-- Are all keys in what is marked with both sides, and in what one walk marks?
in-loose in-walk : Route → Bool
in-loose (hints-for t P) = all-in (read (Point.numbers P) (items (Point.sum P))) (loose (Point.numbers P) (items (Point.sum P)) none)
in-loose plain           = true
in-walk (hints-for t P) = all-in (read (Point.numbers P) (items (Point.sum P))) (walk all-on (Point.numbers P) (items (Point.sum P)) none)
in-walk plain           = true

why-one-path : (in-loose opposite ≡ true) × (in-walk opposite ≡ false) × (in-loose two ≡ true) × (in-walk two ≡ true)
why-one-path = refl , refl , refl , refl

------------------------------------------------------------------------
-- 3. Behind a failure nothing is met, but what was met before it stays.

module _ where

  private
    two-numbers : Natᴸ → Natᴸ → Envᴸ (∅ ▸ nat ▸ nat)
    two-numbers a b = (tt , a) , b
    in-turn : List (Item (∅ ▸ nat ▸ nat))
    in-turn = at (there here) ∷ unit ∷ at here ∷ []
    first second : Natᴸ
    first  = choiceᴺ x₀ zeroᴸ failᴺ
    second = choiceᴺ x₁ zeroᴸ zeroᴸ

  marks : Assignment → Bool × Bool
  marks e = let t = walk e (two-numbers first second) in-turn none in has x₀ t , has x₁ t

  at-failure : (marks all-on ≡ (true , false)) × (marks (λ _ → false) ≡ (true , true))
  at-failure = refl , refl

------------------------------------------------------------------------
-- 4. The first decision about a key counts, as in a list of decisions.

first-counts : (follow (bits ((x₀ , false) ∷ (x₀ , true) ∷ [])) x₀ ≡ false) × (follow (bits []) x₀ ≡ true)
first-counts = refl , refl
