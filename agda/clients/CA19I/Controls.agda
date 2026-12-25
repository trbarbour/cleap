{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA19I, small sessions with the compressed store on CA11J's program `draws`, which
-- finds (2 , 0) at price 3 once and at price 4 twice. The words of the origins are written
-- by hand here, and a certificate with two equal answers exchanged is refuted by them.
module CA19I.Controls where

open import Kics.Base
open import Kics.Bag using (_≅_; to; sym; trans; cong; subst)
open import Kics.Runtime
open import Meaning.Demand using (Val; _yields_)
open import CA10A.Answers using (Answers; founded)
open import CA10J.Linked
open import CA11F.Machine using (length)
open import CA11J.Controls using (draws)
open import CA11J.Rounds using (Request; _answers-within_)
open import CA11J.RoundsStores
open import CA11J.RoundsStoresCertified
open import CA17A.Words using (Word; word)
open import CA18A.Controls using (exchanged; second-and-fourth; plenty)
open import CA18A.Occurrences using (_‼_; place)
open import CA19I.Stores

-- The branches of an origin, on the tree.
branches : Origin draws → Word
branches (v , y) = word [] (shape draws) (v , to (link draws v) y)

words-of : Maybe (Origin draws) → Maybe Word
words-of nothing  = nothing
words-of (just o) = just (branches o)

at-place : Nat → Nat → Maybe Word
at-place first n = words-of (origins draws first ‼ n)

-- The order alone, without a session. With first limit 0 the places 1, 3 and 5 have the
-- value (2 , 0), the first of them at price 3. With first limit 4 place 5 has it too, but
-- that is the derivation of price 3, since all of them are within the limit.
from-0 : (at-place 0 1 ≡ just (false ∷ true ∷ true ∷ [])) × (at-place 0 3 ≡ just (false ∷ false ∷ true ∷ true ∷ []))
  × (at-place 0 5 ≡ just (false ∷ true ∷ false ∷ true ∷ []))
from-0 = refl , (refl , refl)
from-4 : at-place 4 5 ≡ just (false ∷ true ∷ true ∷ [])
from-4 = refl

private
  just-once : {A : Set} {a b : A} → just a ≡ just b → a ≡ b
  just-once {a = a} e = cong (λ { (just x) → x ; nothing → a }) e

-- The certificate reads at a position the word that the order has at its place.
read-word : (s : Keeping) (first : Nat) (rs : List Request) {v : Val (ty draws)} (m : v ∈ answers (by-rounds-given-in s draws first rs)) {w : Word}
          → at-place first (place (answers (by-rounds-given-in s draws first rs)) m) ≡ just w → branches (origin s draws first rs m) ≡ w
read-word s first rs m e = just-once (trans (sym (cong words-of (certified-in s draws first rs m))) e)

------------------------------------------------------------------------
-- Sessions with the compressed store

of : Nat → List Request
of k = k answers-within plenty ∷ []

given-by : Nat → List Request → Outcome (Nat × Nat)
given-by first rs = by-rounds-given-in compressed draws first rs

opaque
  unfolding more-alike

  five : given-by 0 (of 5) ≡ outcome ((2 , 2) ∷ (2 , 0) ∷ (2 , 1) ∷ (2 , 0) ∷ (2 , 1) ∷ []) cut
  five = refl

  second fourth : (2 , 0) ∈ answers (given-by 0 (of 5))
  second = inr (inl refl)
  fourth = inr (inr (inr (inl refl)))

  their-places : (place (answers (given-by 0 (of 5))) second ≡ 1) × (place (answers (given-by 0 (of 5))) fourth ≡ 3)
  their-places = refl , refl

-- Equal values, different branches.
apart : (branches (origin compressed draws 0 (of 5) second) ≡ false ∷ true ∷ true ∷ [])
  × (branches (origin compressed draws 0 (of 5) fourth) ≡ false ∷ false ∷ true ∷ true ∷ [])
apart = read-word compressed 0 (of 5) second (trans (cong (at-place 0) (fst their-places)) (fst from-0)) ,
        read-word compressed 0 (of 5) fourth (trans (cong (at-place 0) (snd their-places)) (fst (snd from-0)))

------------------------------------------------------------------------
-- Empty replies, and a cut

-- Nothing is asked for, then the quota is 0, and then the quota ends after two of five answers.
halting : List Request
halting = 0 answers-within plenty ∷ 1 answers-within 0 ∷ 5 answers-within 16 ∷ []

opaque
  unfolding more-alike second

  empty-replies : given-by 0 (0 answers-within plenty ∷ 1 answers-within 0 ∷ []) ≡ outcome [] cut
  empty-replies = refl
  stopped : given-by 0 halting ≡ outcome ((2 , 2) ∷ (2 , 0) ∷ []) cut
  stopped = refl

  last-one : (2 , 0) ∈ answers (given-by 0 halting)
  last-one = inr (inl refl)
  its-place : place (answers (given-by 0 halting)) last-one ≡ place (answers (given-by 0 (of 5))) second
  its-place = refl

-- It is the one that the undisturbed session has at that place.
undisturbed : origin compressed draws 0 halting last-one ≡ origin compressed draws 0 (of 5) second
undisturbed = same-origin draws 0 compressed compressed halting (of 5) last-one second its-place

------------------------------------------------------------------------
-- Two splits: two answers and then three with the compressed store, one and then four with the list

opaque
  unfolding more-alike

  later-page : page₂ compressed draws 0 (of 2) (of 3) ≡ (2 , 1) ∷ (2 , 0) ∷ (2 , 1) ∷ []
  later-page = refl
  longer-page : page₂ list draws 0 (of 1) (of 4) ≡ (2 , 0) ∷ (2 , 1) ∷ (2 , 0) ∷ (2 , 1) ∷ []
  longer-page = refl

  in-later : (2 , 0) ∈ page₂ compressed draws 0 (of 2) (of 3)
  in-later = inr (inl refl)
  in-longer : (2 , 0) ∈ page₂ list draws 0 (of 1) (of 4)
  in-longer = inr (inr (inl refl))

  same-count : length (page₁ compressed draws 0 (of 2) (of 3)) + place (page₂ compressed draws 0 (of 2) (of 3)) in-later
             ≡ length (page₁ list draws 0 (of 1) (of 4)) + place (page₂ list draws 0 (of 1) (of 4)) in-longer
  same-count = refl

two-splits : origin₂ compressed draws 0 (of 2) (of 3) in-later ≡ origin₂ list draws 0 (of 1) (of 4) in-longer
two-splits = same-origin-on-pages draws 0 compressed list (of 2) (of 3) (of 1) (of 4) in-later in-longer same-count

-- At place 1 of its page it is at place 3 of the order. Place 1 of the order has the value (2 , 0) too.
opaque
  unfolding in-later

  later-place : length (page₁ compressed draws 0 (of 2) (of 3)) + place (page₂ compressed draws 0 (of 2) (of 3)) in-later ≡ 3
  later-place = refl

later-word : branches (origin₂ compressed draws 0 (of 2) (of 3) in-later) ≡ false ∷ false ∷ true ∷ true ∷ []
later-word = just-once (trans (sym (cong words-of (certified₂ compressed draws 0 (of 2) (of 3) in-later))) (trans (cong (at-place 0) later-place) (fst (snd from-0))))

------------------------------------------------------------------------
-- Another first limit: the same place and the same value, and another origin

opaque
  unfolding more-alike

  sixth : (2 , 0) ∈ answers (given-by 0 (of 6))
  sixth = inr (inr (inr (inr (inr (inl refl)))))
  sixth′ : (2 , 0) ∈ answers (given-by 4 (of 6))
  sixth′ = inr (inr (inr (inr (inr (inl refl)))))
  both-at-5 : (place (answers (given-by 0 (of 6))) sixth ≡ 5) × (place (answers (given-by 4 (of 6))) sixth′ ≡ 5)
  both-at-5 = refl , refl

other-limit : (branches (origin compressed draws 0 (of 6) sixth) ≡ false ∷ true ∷ false ∷ true ∷ [])
  × (branches (origin compressed draws 4 (of 6) sixth′) ≡ false ∷ true ∷ true ∷ [])
other-limit = read-word compressed 0 (of 6) sixth (trans (cong (at-place 0) (fst both-at-5)) (snd (snd from-0))) ,
              read-word compressed 4 (of 6) sixth′ (trans (cong (at-place 4) (snd both-at-5)) from-4)

------------------------------------------------------------------------
-- Two equal answers exchanged. The outcome is the same, and CA10A's whole interface holds.

-- What `certified-in` says, of any certificate for this outcome.
Names : Answers {ty draws} (source draws) (given-by 0 (of 5)) → Set
Names c = {v : Val (ty draws)} (m : v ∈ answers (given-by 0 (of 5))) → origins draws 0 ‼ place (answers (given-by 0 (of 5))) m ≡ just (v , founded c m)

honest : Names (answers-by-rounds-in compressed draws 0 (of 5))
honest = certified-in compressed draws 0 (of 5)

-- Only the positions are unfolded, never a certificate.
opaque
  unfolding five second fourth

  swap : {v : Val (ty draws)} → v ∈ answers (given-by 0 (of 5)) ≅ v ∈ answers (given-by 0 (of 5))
  swap = second-and-fourth

  swap-second : to swap second ≡ fourth
  swap-second = refl

swapped : Answers {ty draws} (source draws) (given-by 0 (of 5))
swapped = exchanged (answers-by-rounds-in compressed draws 0 (of 5)) swap

-- What the exchanged certificate reads at a position.
misread : {v : Val (ty draws)} → v ∈ answers (given-by 0 (of 5)) → Origin draws
misread {v} m = v , founded swapped m

reads-the-other : misread second ≡ origin compressed draws 0 (of 5) fourth
reads-the-other = cong (origin compressed draws 0 (of 5)) swap-second

refuted : Names swapped → ⊥
refuted h = differ (trans (sym (fst apart)) (trans (cong branches same) (snd apart)))
  where
  same : origin compressed draws 0 (of 5) second ≡ origin compressed draws 0 (of 5) fourth
  same = trans (just-once (trans (sym (honest second)) (h second))) reads-the-other
  differ : _≡_ {A = Word} (false ∷ true ∷ true ∷ []) (false ∷ false ∷ true ∷ true ∷ []) → ⊥
  differ e = subst (λ { (_ ∷ true ∷ _) → ⊤ ; _ → ⊥ }) e tt
