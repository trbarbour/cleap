{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA18A, small sessions whose occurrences are written by hand, and what the older
-- observations can't see: a certificate with two equal answers exchanged satisfies all of
-- CA10A's interface, and only the place of an answer refutes it.
module CA18A.Controls where

open import Kics.Base
open import Kics.Bag
open import Kics.Runtime
open import Meaning.Demand using (Ty; Exp; ∅; Val; _yields_)
open import CA10A.Answers
open import CA10J.Linked
open import CA11E.Controls using (a; b)
open import CA11J.Controls using (draws)
open import CA11J.Rounds
open import CA11J.RoundsCertified
open import CA12A.Controls using (deep)
open import CA17A.Controls using (split; pairs)
open import CA17A.Sorting using (map)
open import CA17A.Words using (Word; word)
open import CA18A.Occurrences

plenty : Nat
plenty = 100

-- The words that the certificate reads for one page, and for the page after it.
words : Nat → Tree Nat → List Request → List Word
words first t rs = map (word [] t) (page first t rs)

next-words : Nat → Tree Nat → (rs rs′ : List Request) → List Word
next-words first t rs rs′ = map (word [] t) (next-page first t rs rs′)

-- Two trees with the same key once and twice on the way to their only answer.
short long : Tree Nat
short = choice a fail (ret 7)
long  = choice a fail (choice a fail (ret 7))

opaque
  unfolding more-is

  ----------------------------------------------------------------------
  -- Nothing is asked for, and nothing is named. What follows goes on from the beginning.

  zero-demand : (words 1 split (0 answers-within plenty ∷ []) ≡ [])
    × (next-words 1 split (0 answers-within plenty ∷ []) (1 answers-within plenty ∷ []) ≡ (true ∷ []) ∷ [])
  zero-demand = refl , refl

  -- Prices 2, 2 and 1 from left to right, all within the first limit 2: the order of the tree.
  -- With the first limit 1 the cheap one comes first.
  tied : (words 2 split (3 answers-within plenty ∷ []) ≡ (false ∷ false ∷ []) ∷ (false ∷ true ∷ []) ∷ (true ∷ []) ∷ [])
    × (words 1 split (3 answers-within plenty ∷ []) ≡ (true ∷ []) ∷ (false ∷ false ∷ []) ∷ (false ∷ true ∷ []) ∷ [])
  tied = refl , refl

  -- Two equal answers of one round, one on each page. The certificate knows which is which.
  one-each : (fst (serve (1 answers-within plenty ∷ []) (by-rounds 1 pairs)) ≡ 7 ∷ []) × (words 1 pairs (1 answers-within plenty ∷ []) ≡ (false ∷ false ∷ []) ∷ [])
    × (next-words 1 pairs (1 answers-within plenty ∷ []) (1 answers-within plenty ∷ []) ≡ (true ∷ false ∷ []) ∷ [])
  one-each = refl , (refl , refl)

  -- Prices 3 and 1. The round with limit 2 gives nothing, and the second page crosses it.
  empty-round : (words 1 deep (1 answers-within plenty ∷ []) ≡ (true ∷ []) ∷ []) × (next-words 1 deep (1 answers-within plenty ∷ []) (1 answers-within plenty ∷ []) ≡ (false ∷ false ∷ false ∷ []) ∷ [])
  empty-round = refl , refl

  -- A quota that ends within a round: the page is a beginning, the state says `cut`, and the next page has the rest.
  stopped : (words 1 split (3 answers-within 5 ∷ []) ≡ (true ∷ []) ∷ (false ∷ false ∷ []) ∷ []) × (state-of (snd (serve (3 answers-within 5 ∷ []) (by-rounds 1 split))) ≡ cut)
    × (next-words 1 split (3 answers-within 5 ∷ []) (3 answers-within plenty ∷ []) ≡ (false ∷ true ∷ []) ∷ [])
  stopped = refl , (refl , refl)

  ----------------------------------------------------------------------
  -- A session doesn't say where it came from. After 2 and 3 transitions `short`
  -- and `long` leave the same one. The answer that is still in it is one branch deeper in
  -- `long`. So the second page can't be read from the session alone.

  one-session : snd (serve (1 answers-within 2 ∷ []) (by-rounds 1 short)) ≡ snd (serve (1 answers-within 3 ∷ []) (by-rounds 1 long))
  one-session = refl
  two-readings : (next-words 1 short (1 answers-within 2 ∷ []) (1 answers-within plenty ∷ []) ≡ (true ∷ []) ∷ [])
    × (next-words 1 long (1 answers-within 3 ∷ []) (1 answers-within plenty ∷ []) ≡ (true ∷ true ∷ []) ∷ [])
  two-readings = refl , refl

------------------------------------------------------------------------
-- Two equal answers exchanged in a certificate. All of CA10A's interface holds of it.

module _ {τ : Ty} {e : Exp ∅ τ} {r : Outcome (Val τ)} (c : Answers {τ} e r) (f : {v : Val τ} → v ∈ answers r ≅ v ∈ answers r) where

  exchanged : Answers {τ} e r
  exchanged = record
    { founded = λ m → founded c (to f m)
    ; once    = λ m n p → trans (sym (from-to f m)) (trans (cong (from f) (once c (to f m) (to f n) p)) (from-to f n))
    ; all     = λ x → f ∘≅ all c x
    ; agrees  = λ x m → agrees c x (to f m)
    }

-- Of the five answers the second and the fourth are (2 , 0), at prices 3 and 4.
asked-for : List Request
asked-for = 5 answers-within plenty ∷ []

second-and-fourth : {A : Set} {x y z u v : A} → v ∈ (x ∷ y ∷ z ∷ y ∷ u ∷ []) ≅ v ∈ (x ∷ y ∷ z ∷ y ∷ u ∷ [])
second-and-fourth = iso go go back back
  where
  go : _ → _
  go (inr (inl p))             = inr (inr (inr (inl p)))
  go (inr (inr (inr (inl p)))) = inr (inl p)
  go m                         = m
  back : (m : _) → go (go m) ≡ m
  back (inl p)                       = refl
  back (inr (inl p))                 = refl
  back (inr (inr (inl p)))           = refl
  back (inr (inr (inr (inl p))))     = refl
  back (inr (inr (inr (inr (inl p))))) = refl

-- What the reader of a certificate has to satisfy here: at each place, the derivation of the source that stands there.
Names : Answers {ty draws} (source draws) (by-rounds-given draws 0 asked-for) → Set
Names c = {v : Val (ty draws)} (m : v ∈ answers (by-rounds-given draws 0 asked-for))
        → map (in-source draws 0 asked-for) (in-order 0 (shape draws)) ‼ place (answers (by-rounds-given draws 0 asked-for)) m ≡ just (v , founded c m)

honest : Names (answers-by-rounds draws 0 asked-for)
honest = certified-source draws 0 asked-for

opaque
  unfolding more-is

  five : answers (by-rounds-given draws 0 asked-for) ≡ (2 , 2) ∷ (2 , 0) ∷ (2 , 1) ∷ (2 , 0) ∷ (2 , 1) ∷ []
  five = refl

  swapped : Answers {ty draws} (source draws) (by-rounds-given draws 0 asked-for)
  swapped = exchanged (answers-by-rounds draws 0 asked-for) second-and-fourth

  -- The branches of a derivation of the source.
  branches : Maybe (Σ (Val (ty draws)) (_yields_ {ty draws} (source draws))) → Word
  branches nothing        = []
  branches (just (v , y)) = word [] (shape draws) (v , to (link draws v) y)

  second : (2 , 0) ∈ answers (by-rounds-given draws 0 asked-for)
  second = inr (inl refl)

  its-branches : (branches (just (_ , founded (answers-by-rounds draws 0 asked-for) second)) ≡ false ∷ true ∷ true ∷ [])
    × (branches (just (_ , founded swapped second)) ≡ false ∷ false ∷ true ∷ true ∷ [])
  its-branches = refl , refl

-- So the interface accepts the exchange, and the place refutes it.
refuted : Names swapped → ⊥
refuted h = apart (trans (sym (fst its-branches)) (trans (sym (cong branches (honest second))) (trans (cong branches (h second)) (snd its-branches))))
  where
  apart : _≡_ {A = Word} (false ∷ true ∷ true ∷ []) (false ∷ false ∷ true ∷ true ∷ []) → ⊥
  apart e = subst (λ { (_ ∷ true ∷ _) → ⊤ ; _ → ⊥ }) e tt
