{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA27J, how many probes two searches need from their beginning, with q counted from
-- there. After its first transition the hard search here shows what the hard snapshot of
-- CA25K shows. So a caller of the search is a caller of the snapshot that asks for one
-- transition less each time (`shifted`), and CA25K's bounds hold with one transition more:
--
--   `pages-needed-fresh`    without a cost: q variants for 1 + q transitions;
--   `answers-needed-fresh`  with one: n variants for n answers in 1 + (n + n) transitions.
--
-- Each snapshot, and each of its variants, does come after the first transition of a search,
-- since two subtrees allow its word.
module CA27J.Needed where

open import Kics.Base
open import Kics.Bag using (sym; trans; cong; subst)
open import Kics.Runtime
open import CA11J.Rounds using (Request; _answers-within_)
open import CA11J.RoundsStores using (Keeping; SessionIn)
open import CA23C.Trace hiding (told)
open import CA24C.Observed using (notes)
open import CA25K.Probing
open import CA25K.Reading
open import CA25K.Needed
open import CA27J.Fresh
open import CA27J.Words hiding (sooner; later)

private variable
  A O R : Set

------------------------------------------------------------------------
-- A caller one transition later

module Later (none : O) (one-later : O → O) where

  shifted : Caller O R → Caller O R
  shifted (done r)                                   = done r
  shifted (probe s (zero answers-within w) next)     = shifted (next none)
  shifted (probe s (suc k answers-within zero) next) = shifted (next none)
  shifted (probe s (suc k answers-within suc w) next) = probe s (suc k answers-within w) λ o → shifted (next (one-later o))

  -- The first views reply as the second do one transition later.
  record Ahead (see after : Views O) : Set where
    constructor ahead
    field
      no-answer : (s : Side) (w : Nat) → see s (0 answers-within w) ≡ none
      no-quota  : (s : Side) (k : Nat) → see s (suc k answers-within 0) ≡ none
      then      : (s : Side) (k w : Nat) → see s (suc k answers-within suc w) ≡ one-later (after s (suc k answers-within w))

  module _ {see after : Views O} (a : Ahead see after) where

    open Ahead a

    same-result : (P : Caller O R) → result see P ≡ result after (shifted P)
    same-result (done r)                                     = refl
    same-result (probe s (zero answers-within w) next)       = trans (cong (λ o → result see (next o)) (no-answer s w)) (same-result (next none))
    same-result (probe s (suc k answers-within zero) next)   = trans (cong (λ o → result see (next o)) (no-quota s k)) (same-result (next none))
    same-result (probe s (suc k answers-within suc w) next)  = trans (cong (λ o → result see (next o)) (then s k w)) (same-result (next (one-later (after s (suc k answers-within w)))))

    no-more-probes : (P : Caller O R) → length (asked after (shifted P)) ≤ length (asked see P)
    no-more-probes (done r) = tt
    no-more-probes (probe s (zero answers-within w) next) =
      ≤-suc (length (asked after (shifted (next none)))) _ (subst (λ o → length (asked after (shifted (next none))) ≤ length (asked see (next o))) (sym (no-answer s w)) (no-more-probes (next none)))
    no-more-probes (probe s (suc k answers-within zero) next) =
      ≤-suc (length (asked after (shifted (next none)))) _ (subst (λ o → length (asked after (shifted (next none))) ≤ length (asked see (next o))) (sym (no-quota s k)) (no-more-probes (next none)))
    no-more-probes (probe s (suc k answers-within suc w) next) =
      subst (λ o → length (asked after (shifted (next z))) ≤ length (asked see (next o))) (sym (then s k w)) (no-more-probes (next z))
      where z = one-later (after s (suc k answers-within w))

private
  ≤-trans′ : (a b c : Nat) → a ≤ b → b ≤ c → a ≤ c
  ≤-trans′ zero    b       c       p q = tt
  ≤-trans′ (suc a) (suc b) (suc c) p q = ≤-trans′ a b c p q

  add-cost : Reply A → Reply A
  add-cost (reply vs s m) = reply vs s (suc m)

module _ {A : Set} (v : A) where

  letters : List Bool → Word A
  letters []          = []
  letters (true ∷ l)  = just v ∷ letters l
  letters (false ∷ l) = nothing ∷ letters l

  private
    as-noted : (q : Nat) (l : List Bool) → noting v q l ≡ up-to q (as-notes (letters l))
    as-noted q       []          = refl
    as-noted zero    (true ∷ l)  = refl
    as-noted zero    (false ∷ l) = refl
    as-noted (suc q) (true ∷ l)  = cong (yields v) (as-noted q l)
    as-noted (suc q) (false ∷ l) = cong silent (as-noted q l)

  -- The search from its beginning whose notes after one transition are those of this snapshot.
  record Search-for (l : List Bool) : Set where
    constructor from-word
    field
      long : 2 ≤ length (letters l)
      fine : Fine 2 (letters l)
  open Search-for

  start : (h : Keeping) {l : List Bool} → Search-for l → SessionIn h A
  start h {l} s = fresh h (letters l) (long s) (fine s)

  -- One transition later.
  start-is : (h : Keeping) {l : List Bool} (s : Search-for l) (q : Nat) → notes h (suc q) (start h s) ≡ silent (notes h q (snapshot v h l))
  start-is h {l} s q = trans (fresh-shows h (letters l) (long s) (fine s) (suc q)) (cong silent (sym (trans (notes-are v h q l) (as-noted q l))))

  start-0 : (h : Keeping) {l : List Bool} (s : Search-for l) → notes h 0 (start h s) ≡ going
  start-0 h {l} s = fresh-shows h (letters l) (long s) (fine s) 0

  private
    module Counted = Later (reply [] cut 0) (add-cost {A})
    module Plain   = Later {O = Shown A} ([] , cut) (λ s → s)

    side-counted : (h : Keeping) {l : List Bool} (s : Search-for l)
                 → ((w : Nat) → look-counted h (0 answers-within w) (start h s) ≡ reply [] cut 0)
                 × (((k : Nat) → look-counted h (suc k answers-within 0) (start h s) ≡ reply [] cut 0)
                 × ((k w : Nat) → look-counted h (suc k answers-within suc w) (start h s) ≡ add-cost (look-counted h (suc k answers-within w) (snapshot v h l))))
    side-counted h {l} s = nothing-wanted ,
      ((λ k → trans (look-counted-is h 0 (suc k) 0 (start h s) tt) (cong (λ t → reply-of (read (suc k) 0 t)) (start-0 h s))) ,
       λ k w → trans (look-counted-is h (suc w) (suc k) (suc w) (start h s) (≤-refl w)) (trans (cong (λ t → reply-of (read (suc k) (suc w) t)) (start-is h s w)) (cong add-cost (sym (look-counted-is h w (suc k) w (snapshot v h l) (≤-refl w))))))
      where
      nothing-wanted : (w : Nat) → look-counted h (0 answers-within w) (start h s) ≡ reply [] cut 0
      nothing-wanted zero    = trans (look-counted-is h 0 0 0 (start h s) tt) (cong (λ t → reply-of (read 0 0 t)) (start-0 h s))
      nothing-wanted (suc w) = trans (look-counted-is h (suc w) 0 (suc w) (start h s) (≤-refl w)) (cong (λ t → reply-of (read 0 (suc w) t)) (start-is h s w))

    plain-is : (h : Keeping) (k w : Nat) (x : SessionIn h A) → look h (k answers-within w) x ≡ (Reply.answers (look-counted h (k answers-within w) x) , Reply.status (look-counted h (k answers-within w) x))
    plain-is h k w x = trans (look-is h w k w x (≤-refl w)) (cong (λ r → Reply.answers r , Reply.status r) (sym (look-counted-is h w k w x (≤-refl w))))

    side-plain : (h : Keeping) {l : List Bool} (s : Search-for l)
               → ((w : Nat) → look h (0 answers-within w) (start h s) ≡ ([] , cut))
               × (((k : Nat) → look h (suc k answers-within 0) (start h s) ≡ ([] , cut))
               × ((k w : Nat) → look h (suc k answers-within suc w) (start h s) ≡ look h (suc k answers-within w) (snapshot v h l)))
    side-plain h s = (λ w → trans (plain-is h 0 w _) (cong drop (fst (side-counted h s) w))) ,
      ((λ k → trans (plain-is h (suc k) 0 _) (cong drop (fst (snd (side-counted h s)) k))) ,
       λ k w → trans (plain-is h (suc k) (suc w) _) (trans (cong drop (snd (snd (side-counted h s)) k w)) (sym (plain-is h (suc k) w _))))
      where
      drop : Reply A → Shown A
      drop r = Reply.answers r , Reply.status r

  -- What two searches show, and what the two snapshots do.
  module _ (h h′ : Keeping) {l l′ : List Bool} (s : Search-for l) (s′ : Search-for l′) where

    private
      ahead-plain : Plain.Ahead (views h h′ (start h s) (start h′ s′)) (views h h′ (snapshot v h l) (snapshot v h′ l′))
      ahead-plain = Plain.ahead (λ { one → fst (side-plain h s) ; other → fst (side-plain h′ s′) })
        (λ { one → fst (snd (side-plain h s)) ; other → fst (snd (side-plain h′ s′)) }) (λ { one → snd (snd (side-plain h s)) ; other → snd (snd (side-plain h′ s′)) })

      ahead-counted : Counted.Ahead (views-counted h h′ (start h s) (start h′ s′)) (views-counted h h′ (snapshot v h l) (snapshot v h′ l′))
      ahead-counted = Counted.ahead (λ { one → fst (side-counted h s) ; other → fst (side-counted h′ s′) })
        (λ { one → fst (snd (side-counted h s)) ; other → fst (snd (side-counted h′ s′)) }) (λ { one → snd (snd (side-counted h s)) ; other → snd (snd (side-counted h′ s′)) })

    by-snapshots : (P : Caller (Shown A) R) → result (views h h′ (start h s) (start h′ s′)) P ≡ result (views h h′ (snapshot v h l) (snapshot v h′ l′)) (Plain.shifted P)
    by-snapshots = Plain.same-result ahead-plain
    snapshots-few : (P : Caller (Shown A) R) → length (asked (views h h′ (snapshot v h l) (snapshot v h′ l′)) (Plain.shifted P)) ≤ length (asked (views h h′ (start h s) (start h′ s′)) P)
    snapshots-few = Plain.no-more-probes ahead-plain

    by-snapshots-counted : (P : Caller (Reply A) R) → result (views-counted h h′ (start h s) (start h′ s′)) P ≡ result (views-counted h h′ (snapshot v h l) (snapshot v h′ l′)) (Counted.shifted P)
    by-snapshots-counted = Counted.same-result ahead-counted
    snapshots-few-counted : (P : Caller (Reply A) R) → length (asked (views-counted h h′ (snapshot v h l) (snapshot v h′ l′)) (Counted.shifted P)) ≤ length (asked (views-counted h h′ (start h s) (start h′ s′)) P)
    snapshots-few-counted = Counted.no-more-probes ahead-counted

  differ-later : (h : Keeping) {l l′ : List Bool} (s : Search-for l) (s′ : Search-for l′) (q : Nat)
               → (notes h q (snapshot v h l) ≡ notes h q (snapshot v h l′) → ⊥) → notes h (suc q) (start h s) ≡ notes h (suc q) (start h s′) → ⊥
  differ-later h s s′ q n e = n (cong behind (trans (sym (start-is h s q)) (trans e (start-is h s′ q))))
    where
    behind : Trace A → Trace A
    behind (silent t) = t
    behind t          = t

  ----------------------------------------------------------------------
  -- Two subtrees allow the hard words

  private
    -- Before an answer there are three at least, and before another transition two.
    turns-false : (c n : Nat) → Fine (suc (suc c)) (letters (turns v false n))
    turns-true  : (c n : Nat) → Fine (suc (suc (suc c))) (letters (turns v true n))
    turns-false c zero    = tt
    turns-false c (suc n) = turns-true c n
    turns-true  c zero    = tt
    turns-true  c (suc n) = turns-false c n

    exchanged-false : (c i n : Nat) → Fine (suc (suc c)) (letters (exchanged v i (turns v false n)))
    exchanged-true  : (c i n : Nat) → Fine (suc (suc (suc c))) (letters (exchanged v i (turns v true n)))
    exchanged-false c zero    zero                = tt
    exchanged-false c zero    (suc zero)          = tt
    exchanged-false c zero    (suc (suc zero))    = tt
    exchanged-false c zero    (suc (suc (suc n))) = turns-false c (suc n)
    exchanged-false c (suc i) zero                = tt
    exchanged-false c (suc i) (suc n)             = exchanged-true c i n
    exchanged-true  c zero    zero                = tt
    exchanged-true  c zero    (suc zero)          = tt
    exchanged-true  c zero    (suc (suc zero))    = tt
    exchanged-true  c zero    (suc (suc (suc n))) = turns-true c (suc n)
    exchanged-true  c (suc i) zero                = tt
    exchanged-true  c (suc i) (suc n)             = exchanged-false c i n

    exchanged-long : (i n : Nat) → 2 ≤ length (letters (exchanged v i (turns v false (suc (suc (suc n))))))
    exchanged-long zero          n = tt
    exchanged-long (suc zero)    zero    = tt
    exchanged-long (suc zero)    (suc n) = tt
    exchanged-long (suc (suc i)) n = tt

    paced-fine : (c n : Nat) → Fine (suc (suc c)) (letters (paced v n))
    paced-fine c zero    = tt
    paced-fine c (suc n) = paced-fine c n

    early-fine : (c i n : Nat) → Fine (suc (suc c)) (letters (early v i n))
    early-fine c i       zero    = tt
    early-fine c zero    (suc n) = paced-fine c n
    early-fine c (suc i) (suc n) = early-fine c i n

    early-long : (i n : Nat) → 2 ≤ length (letters (early v i (suc n)))
    early-long zero    n = tt
    early-long (suc i) n = tt

  steady : (q : Nat) → Search-for (turns v false (suc (suc (suc q))))
  steady q = from-word tt (turns-false 0 (suc (suc (suc q))))
  with-exchange : (i q : Nat) → Search-for (exchanged v i (turns v false (suc (suc (suc q)))))
  with-exchange i q = from-word (exchanged-long i q) (exchanged-false 0 i (suc (suc (suc q))))

  pacing : (n : Nat) → Search-for (paced v (suc n))
  pacing n = from-word tt (paced-fine 0 (suc n))
  with-early : (i n : Nat) → Search-for (early v i (suc n))
  with-early i n = from-word (early-long i n) (early-fine 0 i (suc n))

  ----------------------------------------------------------------------
  -- The bounds

  module _ (h h′ : Keeping) (q : Nat) where

    private
      m = suc q
      x = start h (steady q)
      y = start h′ (steady q)

    -- One of the two searches has two neighbouring transitions exchanged.
    exchange-views : Side → Nat → Views (Shown A)
    exchange-views one   i = views h h′ (start h (with-exchange i q)) y
    exchange-views other i = views h h′ x (start h′ (with-exchange i q))

    -- It differs within 1 + m transitions, counted from the beginning.
    exchange-differs-fresh : (h : Keeping) (i : Nat) → suc i ≤ m → notes h (suc m) (start h (with-exchange i q)) ≡ notes h (suc m) (start h (steady q)) → ⊥
    exchange-differs-fresh h i l = differ-later h (with-exchange i q) (steady q) m (exchange-differs v h h′ m h i l)

    -- With fewer than m probes of each search a caller misses a difference.
    pages-needed-fresh : (P : Caller (Shown A) R) → suc (length (asked (views h h′ x y) P)) ≤ m + m
                       → Σ Side λ s → Σ Nat λ i → (suc i ≤ m) × (result (exchange-views s i) P ≡ result (views h h′ x y) P)
    pages-needed-fresh P l = by (pages-needed v h h′ m (Plain.shifted P)
        (≤-trans′ (suc (length (asked (views h h′ (snapshot v h _) (snapshot v h′ _)) (Plain.shifted P)))) (suc (length (asked (views h h′ x y) P))) (m + m) (snapshots-few h h′ (steady q) (steady q) P) l))
      where
      by : (Σ Side λ s → Σ Nat λ i → (suc i ≤ m) × (result (exchanged-views v h h′ m s i) (Plain.shifted P) ≡ result (views h h′ (snapshot v h _) (snapshot v h′ _)) (Plain.shifted P)))
         → Σ Side λ s → Σ Nat λ i → (suc i ≤ m) × (result (exchange-views s i) P ≡ result (views h h′ x y) P)
      by (one , (i , (b , e)))   = one , (i , (b , trans (by-snapshots h h′ (with-exchange i q) (steady q) P) (trans e (sym (by-snapshots h h′ (steady q) (steady q) P)))))
      by (other , (i , (b , e))) = other , (i , (b , trans (by-snapshots h h′ (steady q) (with-exchange i q) P) (trans e (sym (by-snapshots h h′ (steady q) (steady q) P)))))

  module _ (h h′ : Keeping) (k : Nat) where

    private
      n = suc k
      x = start h (pacing k)
      y = start h′ (pacing k)

    -- One of the two has its i-th answer a transition earlier.
    early-views-fresh : Side → Nat → Views (Reply A)
    early-views-fresh one   i = views-counted h h′ (start h (with-early i k)) y
    early-views-fresh other i = views-counted h h′ x (start h′ (with-early i k))

    early-differs-fresh : (h : Keeping) (i : Nat) → suc i ≤ n → notes h (suc (n + n)) (start h (with-early i k)) ≡ notes h (suc (n + n)) (start h (pacing k)) → ⊥
    early-differs-fresh h i l = differ-later h (with-early i k) (pacing k) (n + n) (early-differs v h h′ n h i l)

    answers-needed-fresh : (P : Caller (Reply A) R) → suc (length (asked (views-counted h h′ x y) P)) ≤ n + n
                         → Σ Side λ s → Σ Nat λ i → (suc i ≤ n) × (result (early-views-fresh s i) P ≡ result (views-counted h h′ x y) P)
    answers-needed-fresh P l = by (answers-needed v h h′ n (Counted.shifted P)
        (≤-trans′ (suc (length (asked (views-counted h h′ (snapshot v h _) (snapshot v h′ _)) (Counted.shifted P)))) (suc (length (asked (views-counted h h′ x y) P))) (n + n) (snapshots-few-counted h h′ (pacing k) (pacing k) P) l))
      where
      by : (Σ Side λ s → Σ Nat λ i → (suc i ≤ n) × (result (early-views v h h′ n s i) (Counted.shifted P) ≡ result (views-counted h h′ (snapshot v h _) (snapshot v h′ _)) (Counted.shifted P)))
         → Σ Side λ s → Σ Nat λ i → (suc i ≤ n) × (result (early-views-fresh s i) P ≡ result (views-counted h h′ x y) P)
      by (one , (i , (b , e)))   = one , (i , (b , trans (by-snapshots-counted h h′ (with-early i k) (pacing k) P) (trans e (sym (by-snapshots-counted h h′ (pacing k) (pacing k) P)))))
      by (other , (i , (b , e))) = other , (i , (b , trans (by-snapshots-counted h h′ (pacing k) (with-early i k) P) (trans e (sym (by-snapshots-counted h h′ (pacing k) (pacing k) P)))))
