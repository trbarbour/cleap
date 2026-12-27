{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA25K, how many probes are needed. The searches here have one answer again and again.
--
--   `pages-needed`    replies without a count: for each q there is a snapshot that has q
--                     variants, each with other notes for q transitions, and a caller with
--                     fewer than q probes of each side takes some variant for the snapshot;
--   `answers-needed`  replies with a count: the same for a snapshot with n answers within
--                     n + n transitions, and fewer than n probes of each side.
--
-- A caller may choose each request by all replies so far, and any two stores.
module CA25K.Needed where

open import Kics.Base
open import Kics.Bag using (sym; trans; cong; subst)
open import Kics.Runtime
open import CA11C.Compressed using (leaf)
open import CA11F.Machine using (Item; item)
open import CA11J.Rounds using (Session; session; Request; _answers-within_; more)
open import CA11J.RoundsStores using (Keeping; list; compressed; SessionIn; sessionᶜ)
open import CA11J.RoundsStoresCertified using (Alike)
open import CA23C.Trace hiding (told)
open import CA24C.Observed using (notes)
open import CA24C.Exact using (notes-alike)
open import CA25K.Probing
open import CA25K.Reading
open import CA25K.Blind
open import CA11C.Agreement using () renaming (start to nothing-decided)
open import CA13B.Simulation using (_∼_)
import CA17D.Machine as C

module _ {A : Set} (v : A) where

  ----------------------------------------------------------------------
  -- Snapshots with given transitions: true is an answer, and false is none

  tree-for : Bool → Tree A
  tree-for true  = ret v
  tree-for false = fail

  itemsˡ : List Bool → List (Item A)
  itemsˡ []      = []
  itemsˡ (b ∷ l) = item 0 [] (tree-for b) ∷ itemsˡ l
  itemsᶜ : List Bool → List (C.Item A)
  itemsᶜ []      = []
  itemsᶜ (b ∷ l) = C.item 0 leaf (tree-for b) ∷ itemsᶜ l

  snapshot : (h : Keeping) → List Bool → SessionIn h A
  snapshot list       l = session (itemsˡ l) []
  snapshot compressed l = sessionᶜ (itemsᶜ l) []

  noting : Nat → List Bool → Trace A
  noting q       []          = ended
  noting zero    (_ ∷ _)     = going
  noting (suc q) (true ∷ l)  = yields v (noting q l)
  noting (suc q) (false ∷ l) = silent (noting q l)

  private
    beside : (h : Keeping) (l : List Bool) → Alike h (snapshot h l) (snapshot list l)
    beside list       l = refl
    beside compressed l = go l , tt
      where
      go : (l : List Bool) → itemsᶜ l ∼ itemsˡ l
      go []      = tt
      go (b ∷ l) = refl , nothing-decided , refl , go l

  opaque
    unfolding more

    trace-is : (q : Nat) (l : List Bool) → trace q (snapshot list l) ≡ noting q l
    trace-is q       []          = refl
    trace-is zero    (_ ∷ _)     = refl
    trace-is (suc q) (true ∷ l)  = cong (yields v) (trace-is q l)
    trace-is (suc q) (false ∷ l) = cong silent (trace-is q l)

  notes-are : (h : Keeping) (q : Nat) (l : List Bool) → notes h q (snapshot h l) ≡ noting q l
  notes-are h q l = trans (notes-alike h q _ _ (beside h l)) (trace-is q l)

  private
    silent≢yields : {t u : Trace A} → silent t ≡ yields v u → ⊥
    silent≢yields ()

    behind : Trace A → Trace A
    behind (silent t)   = t
    behind (yields _ t) = t
    behind t            = t

  ----------------------------------------------------------------------
  -- Replies without a count

  -- Two neighbours exchanged, if something comes after them.
  exchanged : Nat → List Bool → List Bool
  exchanged zero    (a ∷ b ∷ c ∷ l) = b ∷ a ∷ c ∷ l
  exchanged (suc i) (a ∷ l)         = a ∷ exchanged i l
  exchanged _       l               = l

  -- Only a request that stops between the two sees it.
  between : Request → Maybe Nat
  between (k answers-within zero)  = nothing
  between (k answers-within suc w) = just w

  private
    between-at : Nat → Maybe Nat
    between-at zero    = nothing
    between-at (suc w) = just w

    same-between : (k w : Nat) → between (k answers-within w) ≡ between-at w
    same-between k zero    = refl
    same-between k (suc w) = refl

    page-alike : (i k w : Nat) (l : List Bool) → (w ≡ suc i → ⊥) → shown-of (read k w (noting w (exchanged i l))) ≡ shown-of (read k w (noting w l))
    page-alike zero    k             w             []                       n = refl
    page-alike zero    k             w             (a ∷ [])                 n = refl
    page-alike zero    k             w             (a ∷ b ∷ [])             n = refl
    page-alike zero    zero          zero          (a ∷ b ∷ c ∷ l)          n = refl
    page-alike zero    (suc k)       zero          (a ∷ b ∷ c ∷ l)          n = refl
    page-alike zero    k             (suc zero)    (a ∷ b ∷ c ∷ l)          n = ⊥-elim (n refl)
    page-alike zero    k             (suc (suc w)) (true ∷ true ∷ c ∷ l)    n = refl
    page-alike zero    k             (suc (suc w)) (false ∷ false ∷ c ∷ l)  n = refl
    page-alike zero    zero          (suc (suc w)) (true ∷ false ∷ c ∷ l)   n = refl
    page-alike zero    zero          (suc (suc w)) (false ∷ true ∷ c ∷ l)   n = refl
    page-alike zero    (suc zero)    (suc (suc w)) (true ∷ false ∷ c ∷ l)   n = cong (λ s → (v ∷ []) , s) (still w c l)
      where
      still : (w : Nat) (c : Bool) (l : List Bool) → shows (noting w (c ∷ l)) ≡ cut
      still zero    c     l = refl
      still (suc w) true  l = refl
      still (suc w) false l = refl
    page-alike zero    (suc zero)    (suc (suc w)) (false ∷ true ∷ c ∷ l)   n = cong (λ s → (v ∷ []) , s) (sym (still w c l))
      where
      still : (w : Nat) (c : Bool) (l : List Bool) → shows (noting w (c ∷ l)) ≡ cut
      still zero    c     l = refl
      still (suc w) true  l = refl
      still (suc w) false l = refl
    page-alike zero    (suc (suc k)) (suc (suc w)) (true ∷ false ∷ c ∷ l)   n = refl
    page-alike zero    (suc (suc k)) (suc (suc w)) (false ∷ true ∷ c ∷ l)   n = refl
    page-alike (suc i) k             w             []                       n = refl
    page-alike (suc i) zero          zero          (a ∷ l)                  n = refl
    page-alike (suc i) (suc k)       zero          (a ∷ l)                  n = refl
    page-alike (suc i) zero          (suc w)       (true ∷ l)               n = refl
    page-alike (suc i) zero          (suc w)       (false ∷ l)              n = refl
    page-alike (suc i) (suc k)       (suc w)       (true ∷ l)               n = cong (λ s → (v ∷ fst s) , snd s) (page-alike i k w l λ e → n (cong suc e))
    page-alike (suc i) (suc k)       (suc w)       (false ∷ l)              n = page-alike i (suc k) w l λ e → n (cong suc e)

  -- No answer, one, none, one, ...
  turns : Bool → Nat → List Bool
  turns b     zero    = []
  turns true  (suc n) = true ∷ turns false n
  turns false (suc n) = false ∷ turns true n

  private
    exchange-shows : (b : Bool) (i q : Nat) → suc i ≤ q → noting q (exchanged i (turns b (suc (suc q)))) ≡ noting q (turns b (suc (suc q))) → ⊥
    exchange-shows true  zero    (suc q) l e = silent≢yields e
    exchange-shows false zero    (suc q) l e = silent≢yields (sym e)
    exchange-shows true  (suc i) (suc q) l e = exchange-shows false i q l (cong behind e)
    exchange-shows false (suc i) (suc q) l e = exchange-shows true i q l (cong behind e)

  module _ (h h′ : Keeping) (q : Nat) where

    private
      steady = turns false (suc (suc q))

      seen : Views (Shown A)
      seen = views h h′ (snapshot h steady) (snapshot h′ steady)

    -- One of the two sides has its i-th and next transition exchanged.
    exchanged-views : Side → Nat → Views (Shown A)
    exchanged-views one   i = views h h′ (snapshot h (exchanged i steady)) (snapshot h′ steady)
    exchanged-views other i = views h h′ (snapshot h steady) (snapshot h′ (exchanged i steady))

    private
      variant : Side → Nat → Request → Shown A
      variant one   i r = look h r (snapshot h (exchanged i steady))
      variant other i r = look h′ r (snapshot h′ (exchanged i steady))

      alike-on : (h : Keeping) (i : Nat) (r : Request) → (between r ≡ just i → ⊥) → look h r (snapshot h (exchanged i steady)) ≡ look h r (snapshot h steady)
      alike-on h i r@(k answers-within w) n = trans (look-is h w k w _ (≤-refl w)) (trans (cong (λ t → shown-of (read k w t)) (notes-are h w _))
        (trans (page-alike i k w steady λ e → n (trans (same-between k w) (cong between-at e))) (sym (trans (look-is h w k w _ (≤-refl w)) (cong (λ t → shown-of (read k w t)) (notes-are h w _))))))

      alike : (s : Side) (i : Nat) → suc i ≤ q → (r : Request) → (between r ≡ just i → ⊥) → variant s i r ≡ seen s r
      alike one   i l r n = alike-on h i r n
      alike other i l r n = alike-on h′ i r n

      as-views : {R : Set} (s : Side) (i : Nat) (P : Caller (Shown A) R) → result (instead between s (variant s i) seen) P ≡ result (exchanged-views s i) P
      as-views s     i (done r)             = refl
      as-views one   i (probe one r next)   = as-views one i (next _)
      as-views one   i (probe other r next) = as-views one i (next _)
      as-views other i (probe one r next)   = as-views other i (next _)
      as-views other i (probe other r next) = as-views other i (next _)

    -- The notes for q transitions of the variant differ from those of the snapshot.
    exchange-differs : (h : Keeping) (i : Nat) → suc i ≤ q → notes h q (snapshot h (exchanged i steady)) ≡ notes h q (snapshot h steady) → ⊥
    exchange-differs h i l e = exchange-shows false i q l (trans (sym (notes-are h q _)) (trans e (notes-are h q _)))

    pages-needed : {R : Set} (P : Caller (Shown A) R) → suc (length (asked seen P)) ≤ q + q
                 → Σ Side λ s → Σ Nat λ i → (suc i ≤ q) × (result (exchanged-views s i) P ≡ result (views h h′ (snapshot h steady) (snapshot h′ steady)) P)
    pages-needed P l with misses-one between q seen variant alike P l
    ... | s , (i , (l′ , e)) = s , (i , (l′ , trans (sym (as-views s i P)) e))

  ----------------------------------------------------------------------
  -- Replies with a count

  -- n times no answer and one, and then none.
  paced : Nat → List Bool
  paced zero    = false ∷ []
  paced (suc n) = false ∷ true ∷ paced n

  -- The same with the i-th answer one transition earlier.
  early : Nat → Nat → List Bool
  early i       zero    = paced zero
  early zero    (suc n) = true ∷ false ∷ paced n
  early (suc i) (suc n) = false ∷ true ∷ early i n

  -- Only a request that stops at that answer, or just before it, sees it.
  stops-at : Request → Maybe Nat
  later-hit : Maybe Nat → Maybe Nat
  stops-at (zero answers-within w)                      = nothing
  stops-at (suc k answers-within zero)                  = nothing
  stops-at (suc k answers-within suc zero)              = just 0
  stops-at (suc zero answers-within suc (suc w))        = just 0
  stops-at (suc (suc k) answers-within suc (suc w))     = later-hit (stops-at (suc k answers-within w))
  later-hit nothing  = nothing
  later-hit (just i) = just (suc i)

  private
    two-more : Reply A → Reply A
    two-more (reply vs s m) = reply (v ∷ vs) s (suc (suc m))

    count-alike : (n i k w : Nat) → suc i ≤ n → (stops-at (k answers-within w) ≡ just i → ⊥) → reply-of (read k w (noting w (early i n))) ≡ reply-of (read k w (noting w (paced n)))
    count-alike (suc n) zero    zero          zero          l h = refl
    count-alike (suc n) zero    zero          (suc zero)    l h = refl
    count-alike (suc n) zero    zero          (suc (suc w)) l h = refl
    count-alike (suc n) zero    (suc k)       zero          l h = refl
    count-alike (suc n) zero    (suc k)       (suc zero)    l h = ⊥-elim (h refl)
    count-alike (suc n) zero    (suc zero)    (suc (suc w)) l h = ⊥-elim (h refl)
    count-alike (suc n) zero    (suc (suc k)) (suc (suc w)) l h = refl
    count-alike (suc n) (suc i) zero          zero          l h = refl
    count-alike (suc n) (suc i) zero          (suc zero)    l h = refl
    count-alike (suc n) (suc i) zero          (suc (suc w)) l h = refl
    count-alike (suc n) (suc i) (suc k)       zero          l h = refl
    count-alike (suc n) (suc i) (suc k)       (suc zero)    l h = refl
    count-alike (suc n) (suc i) (suc zero)    (suc (suc w)) l h = cong (λ s → reply (v ∷ []) s 2) (same-status n i w)
      where
      same-status : (n i w : Nat) → shows (noting w (early i n)) ≡ shows (noting w (paced n))
      same-status zero    i       w       = refl
      same-status (suc n) zero    zero    = refl
      same-status (suc n) (suc i) zero    = refl
      same-status (suc n) zero    (suc w) = refl
      same-status (suc n) (suc i) (suc w) = refl
    count-alike (suc n) (suc i) (suc (suc k)) (suc (suc w)) l h = cong two-more (count-alike n i (suc k) w l λ e → h (cong later-hit e))

    early-shows : (i n q : Nat) → suc i ≤ n → n + n ≤ q → noting q (early i n) ≡ noting q (paced n) → ⊥
    early-shows zero    (suc n) (suc q)       l m e = silent≢yields (sym e)
    early-shows (suc i) (suc n) (suc zero)    l m e = impossible n (subst (_≤ 0) (+-suc n n) m)
      where
      +-suc : (m n : Nat) → m + suc n ≡ suc (m + n)
      +-suc zero    n = refl
      +-suc (suc m) n = cong suc (+-suc m n)
      impossible : (n : Nat) → suc (n + n) ≤ 0 → ⊥
      impossible n ()
    early-shows (suc i) (suc n) (suc (suc q)) l m e = early-shows i n q l (subst (_≤ suc q) (+-suc n n) m) (cong behind (cong behind e))
      where
      +-suc : (m n : Nat) → m + suc n ≡ suc (m + n)
      +-suc zero    n = refl
      +-suc (suc m) n = cong suc (+-suc m n)

  module _ (h h′ : Keeping) (n : Nat) where

    private
      seen : Views (Reply A)
      seen = views-counted h h′ (snapshot h (paced n)) (snapshot h′ (paced n))

    -- One of the two sides has its i-th answer earlier.
    early-views : Side → Nat → Views (Reply A)
    early-views one   i = views-counted h h′ (snapshot h (early i n)) (snapshot h′ (paced n))
    early-views other i = views-counted h h′ (snapshot h (paced n)) (snapshot h′ (early i n))

    private
      variant : Side → Nat → Request → Reply A
      variant one   i r = look-counted h r (snapshot h (early i n))
      variant other i r = look-counted h′ r (snapshot h′ (early i n))

      alike-on : (h : Keeping) (i : Nat) → suc i ≤ n → (r : Request) → (stops-at r ≡ just i → ⊥) → look-counted h r (snapshot h (early i n)) ≡ look-counted h r (snapshot h (paced n))
      alike-on h i l r@(k answers-within w) o = trans (look-counted-is h w k w _ (≤-refl w)) (trans (cong (λ t → reply-of (read k w t)) (notes-are h w _))
        (trans (count-alike n i k w l o) (sym (trans (look-counted-is h w k w _ (≤-refl w)) (cong (λ t → reply-of (read k w t)) (notes-are h w _))))))

      alike : (s : Side) (i : Nat) → suc i ≤ n → (r : Request) → (stops-at r ≡ just i → ⊥) → variant s i r ≡ seen s r
      alike one   i l r o = alike-on h i l r o
      alike other i l r o = alike-on h′ i l r o

      as-views : {R : Set} (s : Side) (i : Nat) (P : Caller (Reply A) R) → result (instead stops-at s (variant s i) seen) P ≡ result (early-views s i) P
      as-views s     i (done r)             = refl
      as-views one   i (probe one r next)   = as-views one i (next _)
      as-views one   i (probe other r next) = as-views one i (next _)
      as-views other i (probe one r next)   = as-views other i (next _)
      as-views other i (probe other r next) = as-views other i (next _)

    early-differs : (h : Keeping) (i : Nat) → suc i ≤ n → notes h (n + n) (snapshot h (early i n)) ≡ notes h (n + n) (snapshot h (paced n)) → ⊥
    early-differs h i l e = early-shows i n (n + n) l (≤-refl (n + n)) (trans (sym (notes-are h (n + n) _)) (trans e (notes-are h (n + n) _)))

    answers-needed : {R : Set} (P : Caller (Reply A) R) → suc (length (asked seen P)) ≤ n + n
                   → Σ Side λ s → Σ Nat λ i → (suc i ≤ n) × (result (early-views s i) P ≡ result (views-counted h h′ (snapshot h (paced n)) (snapshot h′ (paced n))) P)
    answers-needed P l with misses-one stops-at n seen variant alike P l
    ... | s , (i , (l′ , e)) = s , (i , (l′ , trans (sym (as-views s i P)) e))
