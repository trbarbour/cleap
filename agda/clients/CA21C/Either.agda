{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA21C, one number between the two stores of CA11J. The store that serves the
-- history counts it by its own steps (CA20K's `spent-in`), and either store replays it. The
-- replay hands over what was delivered (`same-page`, `replay-reply`). All later replies are
-- those of the history (`either-way`), and each answer has the same certified origin at
-- the same place from the beginning, on the replay page and after it (`origins-replayed`,
-- `origins-after`). The central theorem was tried by the planning round (CA21C-probe).
module CA21C.Either where

open import Kics.Base
open import Kics.Bag using (sym; trans; cong)
open import Kics.Runtime
open import Kics.Outcome using (answers)
open import Meaning.Demand using (Val)
open import CA10J.Linked
open import CA11F.Machine using (length)
open import CA11F.Meaning using (++-[])
open import CA11J.Rounds
open import CA11J.RoundsStores hiding (serve-on)
open import CA11J.RoundsStoresCertified
open import CA18A.Occurrences using (place)
open import CA19I.Stores
open import CA19J.Runs using (spent)
open import CA20J.Checkpoint using (Checkpoint; having-spent; checkpoint; restored)
open import CA20K.Readers
open import CA20K.Stores using (stored; faithful; spent-in; same-count)
open import CA21C.Compatible

private variable
  A : Set

-- The number that a store's own history gives. The tree and the first limit are in its type.
counted-in : (s : Keeping) (first : Nat) (t : Tree A) → List Request → Checkpoint first t
counted-in s first t rs = having-spent (spent-in s rs (by-rounds-in s first t))

-- Its replay, which either store can serve.
replay-of : {first : Nat} {t : Tree A} → Checkpoint first t → List Request
replay-of (having-spent T) = page T

one-number : (s : Keeping) (first : Nat) (t : Tree A) (rs : List Request) → counted-in s first t rs ≡ checkpoint first t rs
one-number s first t rs = cong having-spent (same-count s first t rs)

-- Both stores do nothing with quota 0, as `alike` and `counted` assume of the target.
opaque
  unfolding more-alike

  idle : (s : Keeping) (first : Nat) (t : Tree A) → Idle (stored s first t)
  idle list       first t zero    x = refl
  idle list       first t (suc k) x = refl
  idle compressed first t zero    x = refl
  idle compressed first t (suc k) x = refl

module _ (s s′ : Keeping) (first : Nat) (t : Tree A) where

  private
    T : Rule
    T rs = spent-in s rs (by-rounds-in s first t)

  -- What is still to come, by answers and status.
  either-way : (rs qs : List Request) → goes-on-from (stored s′ first t) (replay-of (counted-in s first t rs)) qs ≡ goes-on-from (stored s first t) rs qs
  either-way = right-ports (stored s first t) (stored s′ first t) first t (faithful s first t) (faithful s′ first t) T λ rs → inl (same-count s first t rs)

  -- And for any other rule: it can be used just if it is right.
  just-these : (c : Rule) → Portable (stored s first t) (stored s′ first t) c → Right first t c
  just-these = ports-right (stored s first t) (stored s′ first t) first t (faithful s first t) (faithful s′ first t)

  -- What was delivered.
  same-page : (rs : List Request) → fst (serve-in s′ (replay-of (counted-in s first t rs)) (by-rounds-in s′ first t)) ≡ fst (serve-in s rs (by-rounds-in s first t))
  same-page rs = trans (cong (λ c → fst (serve-in s′ (replay-of c) (by-rounds-in s′ first t))) (one-number s first t rs))
    (trans (fst (serve-alike s′ (page (spent rs (by-rounds first t))) _ _ (opened-alike-in s′ first t)))
      (trans (++-[] (fst (more (spent rs (by-rounds first t) answers-within spent rs (by-rounds first t)) (by-rounds first t))))
        (trans (cong fst (restored first t rs)) (sym (fst (serve-alike s rs _ _ (opened-alike-in s first t)))))))

  -- The replay as the client sees it: one reply, with everything delivered and the status.
  replay-reply : (rs : List Request) → replies-of (stored s′ first t) (replay-of (counted-in s first t rs)) (by-rounds-in s′ first t)
               ≡ outcome (fst (serve-in s rs (by-rounds-in s first t))) (state-in s (snd (serve-in s rs (by-rounds-in s first t)))) ∷ []
  replay-reply rs = trans (cong (λ c → replies-of (stored s′ first t) (replay-of c) (by-rounds-in s′ first t)) (one-number s first t rs))
    (trans (faithful s′ first t (page (spent rs (by-rounds first t))))
      (trans (cong (λ r → outcome (fst r) (state-of (snd r)) ∷ []) (restored first t rs)) (cong (_∷ []) (sym (same-given s first t rs)))))

------------------------------------------------------------------------
-- Certified origins

module _ (p : Linked) (first : Nat) (s s′ : Keeping) (rs : List Request) where

  private
    replay = replay-of (counted-in s first (shape p) rs)

  -- On the replay page itself.
  origins-replayed : {v w : Val (ty p)} (m : v ∈ answers (by-rounds-given-in s′ p first replay)) (n : w ∈ answers (by-rounds-given-in s p first rs))
                   → place (answers (by-rounds-given-in s′ p first replay)) m ≡ place (answers (by-rounds-given-in s p first rs)) n
                   → origin s′ p first replay m ≡ origin s p first rs n
  origins-replayed = same-origin p first s′ s replay rs

  -- On a later page: the replay's store asks qs and the history's store qs′. The places are
  -- counted from the beginning of the search.
  Absolute : (qs qs′ : List Request) {v w : Val (ty p)} → v ∈ page₂ s′ p first replay qs → w ∈ page₂ s p first rs qs′ → Set
  Absolute qs qs′ m n = length (page₁ s′ p first replay qs) + place (page₂ s′ p first replay qs) m ≡ length (page₁ s p first rs qs′) + place (page₂ s p first rs qs′) n

  origins-after : (qs qs′ : List Request) {v w : Val (ty p)} (m : v ∈ page₂ s′ p first replay qs) (n : w ∈ page₂ s p first rs qs′)
                → Absolute qs qs′ m n → origin₂ s′ p first replay qs m ≡ origin₂ s p first rs qs′ n
  origins-after qs qs′ = same-origin-on-pages p first s′ s replay qs rs qs′

  -- Both later pages begin at the same place, so equal places on them are enough.
  from-page : (qs qs′ : List Request) {v w : Val (ty p)} (m : v ∈ page₂ s′ p first replay qs) (n : w ∈ page₂ s p first rs qs′)
            → place (page₂ s′ p first replay qs) m ≡ place (page₂ s p first rs qs′) n → Absolute qs qs′ m n
  from-page qs qs′ m n e = sums (cong length (same-page s s′ first (shape p) rs)) e
    where
    sums : {a b c d : Nat} → a ≡ b → c ≡ d → a + c ≡ b + d
    sums refl refl = refl
