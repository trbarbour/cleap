{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA20K, small checkpoints that change the store, and two readers for which that
-- fails. One gives the same answers in the same order, but counts its transitions in
-- another way. The other gives the same replies, and exchanges the origins of two equal answers.
module CA20K.Controls where

open import Kics.Base
open import Kics.Bag using (_≅_; to; sym; trans; cong; subst)
open import Kics.Runtime
open import Meaning.Demand using (Val)
open import CA10J.Linked
open import CA11F.Machine using (length)
open import CA11J.Controls using (draws)
open import CA11J.Rounds
open import CA11J.RoundsStores hiding (serve-on)
open import CA11J.RoundsStoresCertified
open import CA12A.Controls using (deep)
open import CA17A.Controls using (split; pairs)
open import CA17A.Words using (Word)
import CA17B.Machine as P
open import CA18A.Controls using (second-and-fourth)
open import CA18A.Occurrences using (_‼_; place)
open import CA19I.Controls using (branches; words-of; at-place; from-0)
open import CA19I.Stores
open import CA19J.Controls using (hasty; patient)
open import CA19J.Marks
open import CA20K.Readers
open import CA20K.Stores

of : Nat → List Request
of k = k answers-within 100 ∷ []

-- What the compressed store gives for the first request after the replay of a checkpoint.
next : (first : Nat) (t : Tree Nat) → List Request → Request → List Nat
next first t rs r = fst (more-in compressed r (replayed (stored compressed first t) first t rs))

opaque
  unfolding more-alike

  -- A page of equal values. The first 7 is delivered, and the second comes next, once.
  equal-values : (checkpoint 1 pairs (of 1) ≡ from-limit 1 after 1 having-spent 5) × ((next 1 pairs (of 1) (1 answers-within 100) ≡ 7 ∷ []) × (next 1 pairs (of 2) (1 answers-within 100) ≡ []))
  equal-values = refl , (refl , refl)

  -- Failures only between two histories. The compressed store keeps what they cost.
  gap-of-failures : (checkpoint-in compressed 1 deep patient ≡ from-limit 1 after 1 having-spent 6)
    × ((next 1 deep hasty (1 answers-within 2) ≡ []) × (next 1 deep patient (1 answers-within 2) ≡ 1 ∷ []))
  gap-of-failures = refl , (refl , refl)

  -- Two first limits, the same two numbers beside them, and other answers.
  first-limits : ((checkpoint 1 split (of 1) ≡ from-limit 1 after 1 having-spent 3) × (next 1 split (of 1) (2 answers-within 100) ≡ 1 ∷ 2 ∷ []))
    × ((checkpoint 2 split (of 1) ≡ from-limit 2 after 1 having-spent 3) × (next 2 split (of 1) (2 answers-within 100) ≡ 2 ∷ 3 ∷ []))
  first-limits = (refl , refl) , (refl , refl)

------------------------------------------------------------------------
-- Another cost of a transition. CA17B's search opens one waiting choice in a transition,
-- and the reference opens all of them in one. Its answers and their order are the same.

private
  handed : {A : Set} → P.Search A → List A × P.Search A
  handed (P.search′ g σ) = fst (P.collect σ) , P.search′ g (snd (P.collect σ))

  status-by : P.Phase → Status
  status-by (P.over s) = s
  status-by _          = cut

paced : {A : Set} → Nat → Tree A → Reader A
paced {A} first t = record { Held = P.Search A ; begin = P.search′ zero (P.start first [] t) ; reply = go ; state-at = λ s → status-by (P.phase (P.now′ s)) }
  where
  go : Request → P.Search A → List A × P.Search A
  go (k answers-within q) s = handed (P.ask by-one k q s)

-- What it gives for one request from the beginning, and after the replay of a history.
paced-first paced-next : List Request → Request → List Nat
paced-first _ r = fst (reply (paced 1 pairs) r (begin (paced 1 pairs)))
paced-next rs r = fst (reply (paced 1 pairs) r (replayed (paced 1 pairs) 1 pairs rs))

opaque
  unfolding more-alike

  -- With room enough, no difference shows.
  same-order : paced-first [] (3 answers-within 100) ≡ fst (more (3 answers-within 100) (by-rounds 1 pairs))
  same-order = refl

  -- Two choices wait, so the first 7 comes two transitions later: one more to open the
  -- second, and one to begin the round. The checkpoint 1, 1, 5 stops
  -- before it, and the next page then begins with an answer that was already delivered.
  two-later : (fst (more (1 answers-within 5) (by-rounds 1 pairs)) ≡ 7 ∷ []) × ((paced-first [] (1 answers-within 5) ≡ []) × (paced-first [] (1 answers-within 7) ≡ 7 ∷ []))
  two-later = refl , (refl , refl)
  given-twice : (fst (more (2 answers-within 100) (snd (serve (of 1) (by-rounds 1 pairs)))) ≡ 7 ∷ []) × (paced-next (of 1) (2 answers-within 100) ≡ 7 ∷ 7 ∷ [])
  given-twice = refl , refl

  first-reply : (replies-of (paced 1 pairs) (1 answers-within 5 ∷ []) (begin (paced 1 pairs)) ≡ outcome [] cut ∷ [])
    × (replies-of (reference 1 pairs) (1 answers-within 5 ∷ []) (by-rounds 1 pairs) ≡ outcome (7 ∷ []) cut ∷ [])
  first-reply = refl , refl

-- So the hypothesis fails, and it is the hypothesis that is needed.
unfaithful : Faithful (paced 1 pairs) 1 pairs → ⊥
unfaithful h = differ (trans (sym (fst first-reply)) (trans (h (1 answers-within 5 ∷ [])) (snd first-reply)))
  where
  differ : outcome [] cut ∷ [] ≡ outcome (7 ∷ []) cut ∷ [] → ⊥
  differ e = subst (λ { (outcome [] _ ∷ _) → ⊤ ; _ → ⊥ }) e tt

------------------------------------------------------------------------
-- A reader of origins that exchanges two branch labels. The page after a replay on the
-- compressed store has five answers, and the second and the fourth are (2 , 0).

private
  replay₂ : List Request
  replay₂ = replay draws 0 (of 2)

page : List (Nat × Nat)
page = page₂ compressed draws 0 replay₂ (of 5)

opaque
  unfolding more-alike

  its-values : Σ (Nat × Nat) λ u → page ≡ (2 , 1) ∷ (2 , 0) ∷ (2 , 1) ∷ (2 , 0) ∷ u ∷ []
  its-values = _ , refl

  second fourth : (2 , 0) ∈ page
  second = inr (inl refl)
  fourth = inr (inr (inr (inl refl)))

  swap : {v : Nat × Nat} → v ∈ page ≅ v ∈ page
  swap = second-and-fourth
  swap-second : to swap second ≡ fourth
  swap-second = refl

  at-3 : length (page₁ compressed draws 0 replay₂ (of 5)) + place page second ≡ 3
  at-3 = refl
  at-5 : length (page₁ compressed draws 0 replay₂ (of 5)) + place page fourth ≡ 5
  at-5 = refl

  -- The same answer when the list goes on from its own history.
  second-of-list : (2 , 0) ∈ page₂ list draws 0 (of 2) (of 2)
  second-of-list = inr (inl refl)
  same-place : place page second ≡ place (page₂ list draws 0 (of 2) (of 2)) second-of-list
  same-place = refl

honest exchanged-labels : {v : Nat × Nat} → v ∈ page → Origin draws
honest m           = origin₂ compressed draws 0 replay₂ (of 5) m
exchanged-labels m = honest (to swap m)

-- Every value is right in both.
same-values : {v : Nat × Nat} (m : v ∈ page) → (fst (honest m) ≡ v) × (fst (exchanged-labels m) ≡ v)
same-values m = refl , refl

-- What a reader of origins has to satisfy: at its place in the order, each answer's own.
Right : ({v : Nat × Nat} → v ∈ page → Origin draws) → Set
Right read = {v : Nat × Nat} (m : v ∈ page) → origins draws 0 ‼ (length (page₁ compressed draws 0 replay₂ (of 5)) + place page m) ≡ just (read m)

honest-right : Right honest
honest-right = certified₂ compressed draws 0 replay₂ (of 5)

exchanged-wrong : Right exchanged-labels → ⊥
exchanged-wrong h = differ (trans (sym (word second at-3 (fst (snd from-0)) (h second))) (trans (cong (λ m → just (branches (honest m))) swap-second) (word fourth at-5 (snd (snd from-0)) (honest-right fourth))))
  where
  word : {v : Nat × Nat} (m : v ∈ page) {n : Nat} {w : Word} {o : Origin draws} → length (page₁ compressed draws 0 replay₂ (of 5)) + place page m ≡ n → at-place 0 n ≡ just w
       → origins draws 0 ‼ (length (page₁ compressed draws 0 replay₂ (of 5)) + place page m) ≡ just o → just (branches o) ≡ just w
  word m e f g = trans (sym (cong words-of g)) (trans (cong (at-place 0) e) f)
  differ : _≡_ {A = Maybe Word} (just (false ∷ false ∷ true ∷ true ∷ [])) (just (false ∷ true ∷ false ∷ true ∷ [])) → ⊥
  differ e = subst (λ { (just (_ ∷ true ∷ _)) → ⊥ ; _ → ⊤ }) e tt

-- And across the stores the origin stays.
one-origin-here : honest second ≡ origin₂ list draws 0 (of 2) (of 2) second-of-list
one-origin-here = origins-kept draws 0 (of 2) compressed list (of 5) (of 2) second second-of-list same-place
