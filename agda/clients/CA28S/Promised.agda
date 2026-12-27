{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA28S, what a promise saves. If a caller knows beforehand that both searches have
-- just n answers within q transitions, and that neither is over after them, then the first n
-- probes of CA25K's `by-answers` are enough on each side (`promised-find`, `promised-few`).
-- The probe that is left out would ask for one more answer, and its reply is known.
--
-- And n are needed: CA27J's pairs that need n probes keep this promise (`hard-promised`).
--
-- The number of answers alone isn't enough for that: CA28S.Needed with `goes-on`.
module CA28S.Promised where

open import Kics.Base
open import Kics.Bag using (sym; trans; cong; subst; Discrete; Dec; yes; no)
open import Kics.Runtime
open import CA11J.Rounds using (Request; _answers-within_)
open import CA11J.RoundsStores using (Keeping; SessionIn)
open import CA19J.Runs using (remaining; +-suc; +-zero)
open import CA23C.Trace hiding (told)
open import CA24C.Observed using (notes)
open import CA25K.Probing
open import CA25K.Reading
open import CA25K.Costs using (number-on)
open import CA25K.Right using (answers-find; how-many)
open import CA25K.Needed using (paced; early; noting; notes-are)
open import CA27J.Needed using (Search-for; start; start-is; pacing; with-early)

private variable
  A : Set

-- The notes don't say that the search is over.
Going-on : Trace A → Set
Going-on ended        = ⊥
Going-on going        = ⊤
Going-on (silent t)   = Going-on t
Going-on (yields _ t) = Going-on t

module _ (d : Discrete A) where

  -- What the caller is promised of a search: n answers in its notes, and that it goes on.
  record Kept (n : Nat) (t : Trace A) : Set where
    constructor kept
    field
      answers : how-many d t ≡ n
      goes-on : Going-on t

  private
    number : Trace A → Nat
    number = how-many d

    counted : (k q : Nat) → Trace A → Reply A
    counted k q t = reply-of (read k q t)

    within-q : (q : Nat) (t : Trace A) → Fits q t → number t ≤ q
    within-q q       ended        f = tt
    within-q zero    going        f = tt
    within-q (suc q) (silent t)   f = ≤-suc (number t) q (within-q q t f)
    within-q (suc q) (yields _ t) f = within-q q t f

    -- The reply to one answer more than there are: all of them, the whole quota, and not over.
    all-read : (q : Nat) (t : Trace A) → Fits q t → Going-on t → counted (suc (number t)) q t ≡ reply (found (read (number t) q t)) cut q
    all-read zero    going        f g = refl
    all-read (suc q) (silent t)   f g = trans (cong later (all-read q t f g)) (cong (λ vs → reply vs cut (suc q)) (more-silent (number t)))
      where
      later : Reply A → Reply A
      later (reply vs s c) = reply vs s (suc c)
      more-silent : (k : Nat) → found (read k q t) ≡ found (read k (suc q) (silent t))
      more-silent zero    = refl
      more-silent (suc k) = refl
    all-read (suc q) (yields v t) f g = cong (λ { (reply vs s c) → reply (v ∷ vs) s (suc c) }) (all-read q t f g)

    fewer-found : (q : Nat) (t : Trace A) → Fits q t → fewer d (suc (number t)) (found (read (number t) q t)) ≡ true
    fewer-found q t f = by (number t) q t
      where
      by : (k q : Nat) (t : Trace A) → fewer d (suc k) (found (read k q t)) ≡ true
      by zero    q       t            = refl
      by (suc k) zero    t            = refl
      by (suc k) (suc q) ended        = refl
      by (suc k) (suc q) going        = refl
      by (suc k) (suc q) (silent t)   = by (suc k) q t
      by (suc k) (suc q) (yields _ t) = by k q t

  module _ (q n : Nat) (t u : Trace A) (f : Fits q t) (f′ : Fits q u) (g : Going-on t) (g′ : Going-on u) (e : number t ≡ n) (e′ : number u ≡ n)
           (see : Views (Reply A)) (left : (k : Nat) → see one (k answers-within q) ≡ counted k q t) (right : (k : Nat) → see other (k answers-within q) ≡ counted k q u) where

    private
      last-left : see one (suc n answers-within q) ≡ reply (found (read n q t)) cut q
      last-left = trans (left (suc n)) (subst (λ k → counted (suc k) q t ≡ reply (found (read k q t)) cut q) e (all-read q t f g))
      last-right : see other (suc n answers-within q) ≡ reply (found (read n q u)) cut q
      last-right = trans (right (suc n)) (subst (λ k → counted (suc k) q u ≡ reply (found (read k q u)) cut q) e′ (all-read q u f′ g′))

      -- The probe after n equal ones, and all later ones, find nothing.
      nothing-more : (r : Nat) → found (read n q t) ≡ found (read n q u) → result see (firsts d r (suc n) q) ≡ nothing
      nothing-more zero    s = refl
      nothing-more (suc r) s with reply-same d (see one (suc n answers-within q)) (see other (suc n answers-within q))
      ... | no ne = ⊥-elim (ne (trans last-left (trans (cong (λ vs → reply vs cut q) s) (sym last-right))))
      ... | yes _ = cong (λ b → result see (firsts-on d r (suc n) q b))
                         (trans (cong (λ a → fewer d (suc n) (Reply.answers a)) last-left) (subst (λ k → fewer d (suc k) (found (read k q t)) ≡ true) e (fewer-found q t f)))

      -- So they can be left out.
      leave-out : (a k r : Nat) → k + a ≡ n → found (read k q t) ≡ found (read k q u) → result see (firsts d a (suc k) q) ≡ result see (firsts d (a + r) (suc k) q)
      leave-out zero    k r l s = sym (subst (λ j → found (read j q t) ≡ found (read j q u) → result see (firsts d r (suc j) q) ≡ nothing) (sym (trans (sym (+-zero k)) l)) (nothing-more r) s)
      leave-out (suc a) k r l s with reply-same d (see one (suc k answers-within q)) (see other (suc k answers-within q))
      ... | no _  = refl
      ... | yes p with fewer d (suc k) (Reply.answers (see one (suc k answers-within q)))
      ...   | true  = refl
      ...   | false = leave-out a (suc k) r (trans (sym (+-suc k a)) l) (trans (cong Reply.answers (sym (left (suc k)))) (trans (cong Reply.answers p) (cong Reply.answers (right (suc k)))))

    first-n : result see (firsts d n 1 q) ≡ result see (by-answers d q)
    first-n = by (remaining n (suc q) (≤-suc n q (subst (_≤ q) e (within-q q t f))))
      where
      by : (Σ Nat λ r → suc q ≡ n + r) → result see (firsts d n 1 q) ≡ result see (by-answers d q)
      by (r , l) = trans (leave-out n 0 r refl refl) (cong (λ m → result see (firsts d m 1 q)) (sym l))

  -- On each side at most n probes, whatever is seen.
  promised-few : (see : Views (Reply A)) (s : Side) (n k q : Nat) → number-on s (asked see (firsts d n k q)) ≤ n
  promised-few see s     zero    k q = tt
  promised-few see one   (suc n) k q = by (reply-same d (see one (k answers-within q)) (see other (k answers-within q)))
    where
    on : (b : Bool) → number-on one (asked see (firsts-on d n k q b)) ≤ n
    on true  = tt
    on false = promised-few see one n (suc k) q
    by : {P : Set} (D : Dec P) → number-on one (asked see (firsts-if d n k q (see one (k answers-within q)) (see other (k answers-within q)) D)) ≤ n
    by (yes _) = on (fewer d k (Reply.answers (see one (k answers-within q))))
    by (no _)  = tt
  promised-few see other (suc n) k q = by (reply-same d (see one (k answers-within q)) (see other (k answers-within q)))
    where
    on : (b : Bool) → number-on other (asked see (firsts-on d n k q b)) ≤ n
    on true  = tt
    on false = promised-few see other n (suc k) q
    by : {P : Set} (D : Dec P) → number-on other (asked see (firsts-if d n k q (see one (k answers-within q)) (see other (k answers-within q)) D)) ≤ n
    by (yes _) = on (fewer d k (Reply.answers (see one (k answers-within q))))
    by (no _)  = tt

  module _ (h h′ : Keeping) (x : SessionIn h A) (y : SessionIn h′ A) (q n : Nat) where

    promised-find : Kept n (notes h q x) → Kept n (notes h′ q y) → result (views-counted h h′ x y) (firsts d n 1 q) ≡ apart d (notes h q x) (notes h′ q y)
    promised-find (kept e g) (kept e′ g′) = trans
      (first-n q n (notes h q x) (notes h′ q y) (notes-fit h q x) (notes-fit h′ q y) g g′ e e′ (views-counted h h′ x y)
        (λ k → look-counted-is h q k q x (≤-refl q)) (λ k → look-counted-is h′ q k q y (≤-refl q)))
      (answers-find d h h′ x y q)

  ----------------------------------------------------------------------
  -- The searches that CA27J.Needed's `answers-needed-fresh` is about

  module _ (v : A) where

    private
      one-further : {n : Nat} {t : Trace A} → Kept n t → Kept (suc n) (silent (yields v t))
      one-further (kept e g) = kept (cong suc e) g

      down : {a b : Nat} → suc a ≡ suc b → a ≡ b
      down e = cong (λ { zero → zero ; (suc n) → n }) e

      paced-good : (n q : Nat) → n + n ≡ q → Kept n (noting v q (paced v n))
      paced-good zero    zero          e = kept refl tt
      paced-good (suc n) (suc zero)    e with trans (sym (+-suc n n)) (down e)
      ... | ()
      paced-good (suc n) (suc (suc q)) e = one-further (paced-good n q (down (trans (sym (+-suc n n)) (down e))))

      early-good : (i n q : Nat) → suc i ≤ n → n + n ≡ q → Kept n (noting v q (early v i n))
      early-good i       (suc n) (suc zero)    l e with trans (sym (+-suc n n)) (down e)
      ... | ()
      early-good zero    (suc n) (suc (suc q)) l e = by (paced-good n q (down (trans (sym (+-suc n n)) (down e))))
        where
        by : {n : Nat} {t : Trace A} → Kept n t → Kept (suc n) (yields v (silent t))
        by (kept e g) = kept (cong suc e) g
      early-good (suc i) (suc n) (suc (suc q)) l e = one-further (early-good i n q l (down (trans (sym (+-suc n n)) (down e))))

    hard-promised : (h : Keeping) (k : Nat) → Kept (suc k) (notes h (suc (suc k + suc k)) (start v h (pacing v k)))
                  × ((i : Nat) → suc i ≤ suc k → Kept (suc k) (notes h (suc (suc k + suc k)) (start v h (with-early v i k))))
    hard-promised h k = from (pacing v k) (paced-good (suc k) _ refl) , λ i l → from (with-early v i k) (early-good i (suc k) _ l refl)
      where
      from : {l : List Bool} (s : Search-for v l) → Kept (suc k) (noting v (suc k + suc k) l) → Kept (suc k) (notes h (suc (suc k + suc k)) (start v h s))
      from {l} s g = subst (Kept (suc k)) (sym (trans (start-is v h s (suc k + suc k)) (cong silent (notes-are v h (suc k + suc k) l)))) (kept (Kept.answers g) (Kept.goes-on g))
