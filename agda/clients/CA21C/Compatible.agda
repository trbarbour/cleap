{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA21C, when one number of one reader can be replayed on another. A reader counts
-- with a rule of its own, and the target replays the number T by one request, for T answers
-- within T transitions (`page`). The question is when every later reply is what the source
-- would have given (`Portable`).
--
-- For any two readers that comes to two conditions, and to no less (`portable`, `alike`,
-- `counted`). They give the same replies from the beginning, and the number brings the
-- source itself back. For readers with the replies of CA11J.Rounds the second condition
-- can be computed (`Right`): the number is the transitions spent, or both are at least the
-- whole search. States of two readers are never compared.
module CA21C.Compatible where

open import Kics.Base
open import Kics.Bag using (sym; trans; cong)
open import Kics.Runtime
open import CA11F.Machine using (length)
open import CA11J.Rounds
open import CA14G.Demand using (ticks)
open import CA19J.Runs
open import CA20J.Checkpoint using (to-the-last; all-of-it; same-spent; real; probe)
open import CA20J.Remaining using (status-of; over-by; ends; serve-ends; Ends-once)
open import CA20K.Readers

private variable
  A : Set

-- A rule for counting: the number that a client stores after these requests.
Rule : Set
Rule = List Request → Nat

-- The replay of a number (CA20J asks the same).
page : Nat → List Request
page = probe

------------------------------------------------------------------------
-- Any two readers

-- What a client sees when it goes on after these requests.
goes-on-from : (R : Reader A) → List Request → List Request → List (Outcome A)
goes-on-from R rs qs = replies-of R qs (held-after R rs (begin R))

module _ (R R′ : Reader A) where

  Alike : Set
  Alike = (rs : List Request) → replies-of R rs (begin R) ≡ replies-of R′ rs (begin R′)

  -- R served the history and counted, and R′ replays the number.
  Portable : Rule → Set
  Portable c = (rs qs : List Request) → goes-on-from R′ (page (c rs)) qs ≡ goes-on-from R rs qs

-- The number brings the reader itself back to where later replies are the same.
Counts : Reader A → Rule → Set
Counts R = Portable R R

-- Quota 0 changes nothing in it.
Idle : Reader A → Set
Idle R = (k : Nat) (x : Held R) → snd (reply R (k answers-within 0) x) ≡ x

private
  same-rest : {B : Set} (as cs : List B) {bs ds : List B} → length as ≡ length cs → as ++ bs ≡ cs ++ ds → bs ≡ ds
  same-rest []       []       l e = e
  same-rest []       (_ ∷ _)  () e
  same-rest (_ ∷ _)  []       () e
  same-rest (a ∷ as) (c ∷ cs) l e = same-rest as cs (cong less l) (cong rest e)
    where
    less : Nat → Nat
    less zero    = zero
    less (suc n) = n
    rest : List _ → List _
    rest []       = []
    rest (_ ∷ xs) = xs

module _ (R R′ : Reader A) where

  -- Assumed from the beginning, it follows after any history.
  alike-later : Alike R R′ → (rs qs : List Request) → goes-on-from R rs qs ≡ goes-on-from R′ rs qs
  alike-later h rs qs =
    let as , a , n = drop-first R rs qs (begin R)
        cs , c , m = drop-first R′ rs qs (begin R′)
    in same-rest as cs (trans n (sym m)) (trans (sym a) (trans (h (rs ++ qs)) c))

  module _ (c : Rule) where

    portable : Alike R R′ → Counts R c → Portable R R′ c
    portable h k rs qs = trans (sym (alike-later h (page (c rs)) qs)) (k rs qs)

    -- Neither condition can be dropped, if the empty history is counted as 0.
    alike : c [] ≡ 0 → Idle R′ → Portable R R′ c → Alike R R′
    alike z i p qs = trans (sym (p [] qs)) (cong (replies-of R′ qs) (trans (cong (λ T → held-after R′ (page T) (begin R′)) z) (i 0 (begin R′))))

    counted : c [] ≡ 0 → Idle R′ → Portable R R′ c → Counts R c
    counted z i p rs qs = trans (alike-later (alike z i p) (page (c rs)) qs) (p rs qs)

------------------------------------------------------------------------
-- The rules that count right for CA11J.Rounds

private
  either : (a b : Nat) → (a ≤ b) ⊎ (suc b ≤ a)
  either zero    b       = inl tt
  either (suc a) zero    = inr tt
  either (suc a) (suc b) = either a b

  -- When a session is over, more transitions change nothing.
  over-is : (d : Nat) (y : Session A) → state-of y ≡ exhausted → snd (stepped d y) ≡ y
  over-is d (session [] [])      e = cong (λ s → snd (paused s)) (stays d)
    where
    stays : (d : Nat) → ticks by-one d (resumed (session [] [])) ≡ resumed (session [] [])
    stays zero    = refl
    stays (suc d) = stays d
  over-is d (session [] (_ ∷ _)) ()
  over-is d (session (_ ∷ _) _)  ()

  status-in : List (Outcome A) → Status
  status-in []                = cut
  status-in (outcome _ s ∷ _) = s

module _ (first : Nat) (t : Tree A) where

  private
    L  = reference first t
    x₀ = by-rounds first t
    over = snd (ends (resumed x₀))

    after-page : (T : Nat) → held-after L (page T) (begin L) ≡ snd (stepped T x₀)
    after-page T = cong snd (to-the-last T T x₀ (≤-refl T))

    after-history : (rs : List Request) → held-after L rs (begin L) ≡ snd (stepped (spent rs x₀) x₀)
    after-history rs = trans (after-serve first t rs x₀) (cong snd (serve-is rs x₀))

    ended : (T : Nat) → all-of-it first t ≤ T → state-of (snd (stepped T x₀)) ≡ exhausted
    ended T p = over-by (all-of-it first t) T (resumed x₀) over p

    beyond : (T : Nat) → all-of-it first t ≤ T → snd (stepped T x₀) ≡ snd (stepped (all-of-it first t) x₀)
    beyond T p = let d , e = remaining (all-of-it first t) T p in
      trans (cong (λ T → snd (stepped T x₀)) e) (trans (cong snd (stepped-+ (all-of-it first t) d x₀))
        (over-is d (snd (stepped (all-of-it first t) x₀)) (ended (all-of-it first t) (≤-refl (all-of-it first t)))))

  -- The transitions spent. After the end of the search a larger number does no harm.
  Right : Rule → Set
  Right c = (rs : List Request) → (c rs ≡ spent rs x₀) ⊎ ((spent rs x₀ ≡ all-of-it first t) × (all-of-it first t ≤ c rs))

  right-counts : (c : Rule) → Right c → Counts L c
  right-counts c h rs qs = cong (replies-of L qs) (trans (after-page (c rs)) (trans (by (h rs)) (sym (after-history rs))))
    where
    by : (c rs ≡ spent rs x₀) ⊎ ((spent rs x₀ ≡ all-of-it first t) × (all-of-it first t ≤ c rs)) → snd (stepped (c rs) x₀) ≡ snd (stepped (spent rs x₀) x₀)
    by (inl e)       = cong (λ T → snd (stepped T x₀)) e
    by (inr (e , p)) = trans (beyond (c rs) p) (cong (λ T → snd (stepped T x₀)) (sym e))

  -- No other rule does.
  counts-right : (c : Rule) → Counts L c → Right c
  counts-right c h rs = by (either (c rs) (all-of-it first t))
    where
    as-serve : (rs : List Request) (q : Nat) → status-in (goes-on-from L rs (probe q)) ≡ state-of (snd (serve (probe q) (snd (serve rs x₀))))
    as-serve rs q = cong (λ x → state-of (snd (more (q answers-within q) x))) (after-serve first t rs x₀)
    as-much : spent (page (c rs)) x₀ ≡ spent rs x₀
    as-much = same-spent first t (page (c rs)) rs λ q → trans (sym (as-serve (page (c rs)) q)) (trans (cong status-in (h rs (probe q))) (as-serve rs q))
    whole : all-of-it first t ≤ c rs → spent (page (c rs)) x₀ ≡ all-of-it first t
    whole p = trans (sym (+-zero _)) (Ends-once _ _ (resumed x₀)
      (serve-ends (page (c rs)) 0 x₀ (trans (cong (λ r → status-of (resumed (snd r))) (to-the-last (c rs) (c rs) x₀ (≤-refl (c rs)))) (ended (c rs) p))) over)
    by : (c rs ≤ all-of-it first t) ⊎ (suc (all-of-it first t) ≤ c rs) → (c rs ≡ spent rs x₀) ⊎ ((spent rs x₀ ≡ all-of-it first t) × (all-of-it first t ≤ c rs))
    by (inl p) = inl (trans (sym (real first t (c rs) p)) as-much)
    by (inr p) = let q = ≤-trans (all-of-it first t) (suc (all-of-it first t)) (c rs) (≤-suc (all-of-it first t) (all-of-it first t) (≤-refl (all-of-it first t))) p in inr (trans (sym as-much) (whole q) , q)

------------------------------------------------------------------------
-- Two readers with those replies: the exact condition

module _ (R R′ : Reader A) (first : Nat) (t : Tree A) (h : Faithful R first t) (h′ : Faithful R′ first t) (c : Rule) where

  private
    L = reference first t

  right-ports : Right first t c → Portable R R′ c
  right-ports k rs qs = trans (alike-later R′ L h′ (page (c rs)) qs) (trans (right-counts first t c k rs qs) (sym (alike-later R L h rs qs)))

  ports-right : Portable R R′ c → Right first t c
  ports-right p = counts-right first t c λ rs qs → trans (sym (alike-later R′ L h′ (page (c rs)) qs)) (trans (p rs qs) (alike-later R L h rs qs))
