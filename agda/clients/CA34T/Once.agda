{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA34T, the part that runs: CA33T's rows by number in one text, where a place that is needed again isn't written again.
-- The text has CA33I's header, the different places, and then for each number that was asked for a reference to its
-- place, or a miss. A reference to no place is refused with the whole text. So whoever has the
-- result has for each number a miss or what is at its place, and what is done with a place is done once for all
-- that refer to it. The fuel is compared as in CA34N. Of the proofs, only that
-- a text is read back is here.
module CA34T.Once where

open import Agda.Builtin.Nat using (_==_)
open import Kics.Base
open import Kics.Runtime using (Decisions ; sameID)
open import CA14C.Program using (Keys ; map)
open import CA22B.Text using (Symbol ; write)
open import CA29G.Route using (solved)
open import CA19B.Plan using (Plan ; Route)
open import CA31I.Place using (Place ; place ; same-given)
open import CA31T.Index using (Index ; made)
open import CA32H.Levels using (root)
open import CA32H.Pages using (All-blocks)
open import CA32I.Codec using (Codec ; put ; through ; number ; listed ; _and_)
open import CA32I.Saved using (Code ; meaning ; same-plan ; Here)
import CA33I.Together as Several
open Several using (Bundle ; bundle ; header ; Spot ; Unfit ; present ; untyped ; stands)
open import CA33I.Whole
open import CA33T.Many using (Rule ; selected ; placed-at)
open import CA34N.Restore using (same-run)

------------------------------------------------------------------------
-- 1. What is stored: the places, and for each position a number of a place, or a miss

Reference : Set
Reference = Maybe Nat

-- A pair as it is: with a record of its own here, Agda can't check in 5 GB that its text is read back.
Shared : Set
Shared = Bundle × List Reference

-- CA32I's texts begin with 1, and CA33I's and CA33T's with 2.
this-version : Nat
this-version = 3

-- 0 is a miss, and 1 + i is place i.
reference : Codec Reference
reference = through to (λ n → just (from n)) (λ { nothing → refl ; (just _) → refl }) number
  where
  to : Reference → Nat
  to nothing  = 0
  to (just i) = suc i
  from : Nat → Reference
  from zero    = nothing
  from (suc i) = just i

format : Codec Shared
format = Several.format and listed reference

-- Opaque, since a proof that meets them would write and read texts with variables in them, and run out of memory.
private
  module Text = Whole format

opaque
  encode : Shared → List Symbol
  encode = Text.encode

  decode : List Symbol → Maybe Shared
  decode = Text.decode

  decoded : (s : Shared) → decode (encode s) ≡ just s
  decoded = Text.decoded

  only-its-text : (s : Shared) (text : List Symbol) → decode text ≡ just s → text ≡ encode s
  only-its-text = Text.only-its-text

  spelled : (s : Shared) → encode s ≡ write (put format s [])
  spelled s = refl

------------------------------------------------------------------------
-- 2. Writing

-- Two numbers can have one place: a row is chosen by the keys of the client, and its block may not ask for all of them.
-- So places are compared, and not numbers. The bits come first, since two places of one plan differ there already.
signs : Route → List Bool
signs []            = []
signs ((_ , b) ∷ π) = b ∷ signs π

same-place : {A : Set} {f : Nat} {δ : Decisions} {p : Plan A} → Place f δ p → Place f δ p → Bool
same-place (place π bs) (place ρ cs) = sameID bs cs && (sameID (signs π) (signs ρ) && same-given π ρ)

module _ {P : Set} (same : P → P → Bool) where

  -- Each once, in the order of their first times
  without : P → List P → List P
  without x []       = []
  without x (d ∷ ds) = unless (same x d)
    where
    unless : Bool → List P
    unless true  = without x ds
    unless false = d ∷ without x ds

  distinct : List P → List P
  distinct []       = []
  distinct (x ∷ xs) = x ∷ without x (distinct xs)

  -- The number of the first that is the same, with `n` for the first of all
  position : Nat → List P → P → Reference
  position n []       x = nothing
  position n (d ∷ ds) x = if-that (same x d)
    where
    if-that : Bool → Reference
    if-that true  = just n
    if-that false = position (suc n) ds x

  references-of : List P → List (Maybe P) → List Reference
  references-of ds []             = []
  references-of ds (nothing ∷ xs) = nothing ∷ references-of ds xs
  references-of ds (just x ∷ xs)  = position 0 ds x ∷ references-of ds xs

module _ (c : Code) (f : Nat) (δ : Decisions) where

  private
    p = meaning c

  with-places : List (Place f δ p) → List (Maybe (Place f δ p)) → Shared
  with-places ds xs = bundle (header this-version c f δ) (map (untyped c f δ) ds) , references-of same-place ds xs

  as-shared : List (Maybe (Place f δ p)) → Shared
  as-shared xs = with-places (distinct same-place (present xs)) xs

  -- Rows are selected as in CA33T, and a number that is asked for again is selected again.
  write-once : (m : Nat) (ws : Keys m) → Rule → List Nat → List Symbol
  write-once m ws r ks = from (made m ws δ p) (root m zero (solved m ws δ f p))
    where
    from : Index m ws δ p → All-blocks m ws δ f p → List Symbol
    from I R = encode (as-shared (map (placed-at c f δ m ws I) (selected c f δ m ws I R r ks)))

------------------------------------------------------------------------
-- 3. Reading

at : {A : Set} → List A → Nat → Maybe A
at []       _       = nothing
at (x ∷ xs) zero    = just x
at (x ∷ xs) (suc i) = at xs i

data Refusal : Set where
  unfit    : Unfit → Refusal             -- of the text or its header, as in CA33I
  dangling : Nat → Refusal               -- a reference to this place, and the text has no such place

module _ {A : Set} where

  joined : Maybe A → Refusal ⊎ List (Maybe A) → Refusal ⊎ List (Maybe A)
  joined x (inl r)  = inl r
  joined x (inr ys) = inr (x ∷ ys)

  -- The first wrong reference is named.
  followed : Nat → Maybe A → Refusal ⊎ List (Maybe A) → Refusal ⊎ List (Maybe A)
  followed i nothing  _  = inl (dangling i)
  followed i (just x) ys = joined (just x) ys

  resolved : List A → List Reference → Refusal ⊎ List (Maybe A)
  resolved xs []             = inr []
  resolved xs (nothing ∷ is) = joined nothing (resolved xs is)
  resolved xs (just i ∷ is)  = followed i (at xs i) (resolved xs is)

module _ (c : Code) (f : Nat) (δ : Decisions) where

  -- For each number a miss, or what `g` makes of the state at its place. As in CA33I, `nothing` stands for a place that
  -- the request doesn't have.
  module _ {B : Set} (g : Maybe (Here c f δ) → B) where

    behind : Unfit ⊎ List (Maybe (Here c f δ)) → List Reference → Refusal ⊎ List (Maybe B)
    behind (inl r)  is = inl (unfit r)
    behind (inr hs) is = resolved (map g hs) is

    known : Maybe Shared → Refusal ⊎ List (Maybe B)
    known nothing                                                 = inl (unfit Several.malformed)
    known (just (bundle (header v d h ε) zs , is))          =
      behind (Several.compared c f δ (v == this-version) (same-plan c d) (same-run f δ h ε) zs) is

    seen : List Symbol → Refusal ⊎ List (Maybe B)
    seen text = known (decode text)

  opened : List Symbol → Refusal ⊎ List (Maybe (Maybe (Here c f δ)))
  opened = seen (λ h → h)
