{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA25K, both callers find the first difference, for any two sessions of either store.
--
--   `no-place-same`, `first-place`   what `apart` reads from the notes: no difference, or
--                      CA24C's least budget that shows one;
--   `pages-find`, `answers-find`  each caller finds just that;
--   `pages-few`        `by-pages` makes at most 1 + q probes of each snapshot;
--   `answers-few`      `by-answers` makes at most one more than there are answers within q;
--   `each-within`      no probe of either has a quota above q.
module CA25K.Right where

open import Kics.Base
open import Kics.Bag using (sym; trans; cong; subst; Dec; yes; no; Discrete)
open import Kics.Runtime
open import CA11J.Rounds using (Request; _answers-within_)
open import CA11J.RoundsStores using (Keeping; SessionIn)
open import CA23C.Trace hiding (told)
open import CA19J.Runs using (≤-trans)
open import CA24C.Observed
open import CA24C.Exact using (First-difference; no-difference)
open import CA25K.Probing
open import CA25K.Reading

private variable
  A : Set

private
  ∸1 : Nat → Nat
  ∸1 zero    = zero
  ∸1 (suc n) = n

  ≤-antisym : (a b : Nat) → a ≤ b → b ≤ a → a ≡ b
  ≤-antisym zero    zero    p q = refl
  ≤-antisym (suc a) (suc b) p q = cong suc (≤-antisym a b p q)

  not-less : (a : Nat) → suc a ≤ a → ⊥
  not-less (suc a) p = not-less a p

  one-is : {A : Set} {v w : A} {vs ws : List A} → v ∷ vs ≡ w ∷ ws → v ≡ w
  one-is {v = v} e = cong (λ { [] → v ; (x ∷ _) → x }) e

  is-just : {A : Set} {v w : A} → just v ≡ just w → v ≡ w
  is-just {v = v} e = cong (λ { nothing → v ; (just x) → x }) e

  just≢nothing : {A : Set} {v : A} → just v ≡ nothing → ⊥
  just≢nothing ()

  exhausted≢cut : exhausted ≡ cut → ⊥
  exhausted≢cut ()

  []≢∷ : {A : Set} {v : A} {vs : List A} → [] ≡ v ∷ vs → ⊥
  []≢∷ ()

-- The page for i transitions, read from notes. Asking for more answers shows nothing more.
page-in : (k i : Nat) → Trace A → Shown A
page-in k i t = shown-of (read k i t)

module _ (d : Discrete A) where

  ----------------------------------------------------------------------
  -- What `apart` says about two notes

  -- The place, taken apart: 0, 1 or one later than in the rest.
  data Place (A′ : Set) : Trace A → Trace A → Nat → Set where
    status-now  : {t u : Trace A} → (shows t ≡ shows u → ⊥) → Place A′ t u 0
    values      : {v w : A} {t u : Trace A} → (v ≡ w → ⊥) → Place A′ (yields v t) (yields w u) 1
    only-one    : {w : A} {t u : Trace A} → Place A′ (silent t) (yields w u) 1
    only-other  : {v : A} {t u : Trace A} → Place A′ (yields v t) (silent u) 1
    both-silent : {t u : Trace A} {j : Nat} → Place A′ t u j → Place A′ (silent t) (silent u) (suc j)
    both-yield  : {v : A} {t u : Trace A} {j : Nat} → Place A′ t u j → Place A′ (yields v t) (yields v u) (suc j)

  -- What a caller should find, and why.
  data Truth (t u : Trace A) : Maybe Nat → Set where
    same-notes : t ≡ u → Truth t u nothing
    place-at   : (j : Nat) → Place A t u j → Truth t u (just j)

  private
    after-silent : {t u : Trace A} {m : Maybe Nat} → Truth t u m → Truth (silent t) (silent u) (one-later d m)
    after-silent (same-notes e) = same-notes (cong silent e)
    after-silent (place-at j p) = place-at (suc j) (both-silent p)
    after-yield : (v : A) {t u : Trace A} {m : Maybe Nat} → Truth t u m → Truth (yields v t) (yields v u) (one-later d m)
    after-yield v (same-notes e) = same-notes (cong (yields v) e)
    after-yield v (place-at j p) = place-at (suc j) (both-yield p)

  truth : (q : Nat) (t u : Trace A) → Fits q t → Fits q u → Truth t u (apart d t u)
  truth q       ended        ended        f g = same-notes refl
  truth q       going        going        f g = same-notes refl
  truth (suc q) (silent t)   (silent u)   f g = after-silent (truth q t u f g)
  truth (suc q) (yields v t) (yields w u) f g with d v w
  ... | yes refl = after-yield v (truth q t u f g)
  ... | no n     = place-at 1 (values n)
  truth q       (silent t)   (yields w u) f g = place-at 1 only-one
  truth q       (yields v t) (silent u)   f g = place-at 1 only-other
  truth q       ended        going        f g = place-at 0 (status-now λ ())
  truth q       ended        (silent _)   f g = place-at 0 (status-now λ ())
  truth q       ended        (yields _ _) f g = place-at 0 (status-now λ ())
  truth q       going        ended        f g = place-at 0 (status-now λ ())
  truth zero    going        (silent _)   f ()
  truth (suc q) going        (silent _)   () g
  truth zero    going        (yields _ _) f ()
  truth (suc q) going        (yields _ _) () g
  truth q       (silent _)   ended        f g = place-at 0 (status-now λ ())
  truth zero    (silent _)   going        () g
  truth (suc q) (silent _)   going        f ()
  truth q       (yields _ _) ended        f g = place-at 0 (status-now λ ())
  truth zero    (yields _ _) going        () g
  truth (suc q) (yields _ _) going        f ()

  is-place : {t u : Trace A} {m : Maybe Nat} {j : Nat} → Truth t u m → m ≡ just j → Place A t u j
  is-place (place-at i p) e = subst (Place A _ _) (is-just e) p
  is-place (same-notes r) e = ⊥-elim (just≢nothing (sym e))

  is-same : {t u : Trace A} {m : Maybe Nat} → Truth t u m → m ≡ nothing → t ≡ u
  is-same (same-notes r) e = r
  is-same (place-at i p) e = ⊥-elim (just≢nothing e)

  place-within : {t u : Trace A} {j : Nat} (q : Nat) → Fits q t → Fits q u → Place A t u j → j ≤ q
  place-within q       f g (status-now _)  = tt
  place-within (suc q) f g (values _)      = tt
  place-within (suc q) f g only-one        = tt
  place-within (suc q) f g only-other      = tt
  place-within (suc q) f g (both-silent p) = place-within q f g p
  place-within (suc q) f g (both-yield p)  = place-within q f g p

  ----------------------------------------------------------------------
  -- Pages

  -- Before the place the pages are the same, and at it they differ.
  before : {t u : Trace A} {j : Nat} → Place A t u j → (k i : Nat) → suc i ≤ j → page-in k i t ≡ page-in k i u
  before (values _)      zero    zero    l = refl
  before (values _)      (suc k) zero    l = refl
  before only-one        zero    zero    l = refl
  before only-one        (suc k) zero    l = refl
  before only-other      zero    zero    l = refl
  before only-other      (suc k) zero    l = refl
  before (both-silent p) zero    i       l = refl
  before (both-silent p) (suc k) zero    l = refl
  before (both-silent p) (suc k) (suc i) l = before p (suc k) i l
  before (both-yield p)  zero    i       l = refl
  before (both-yield p)  (suc k) zero    l = refl
  before (both-yield {v = v} p) (suc k) (suc i) l = cong (λ s → (v ∷ fst s) , snd s) (before p k i l)

  at-it : {t u : Trace A} {j : Nat} → Place A t u j → (k : Nat) → j ≤ k → page-in k j t ≡ page-in k j u → ⊥
  at-it (status-now n)  zero    l e = n (cong snd e)
  at-it (status-now n)  (suc k) l e = n (cong snd e)
  at-it (values n)      zero    () e
  at-it (values n)      (suc k) l e = n (one-is (cong fst e))
  at-it only-one        zero    () e
  at-it only-one        (suc k) l e = []≢∷ (cong fst e)
  at-it only-other      zero    () e
  at-it only-other      (suc k) l e = []≢∷ (sym (cong fst e))
  at-it (both-silent p) zero    () e
  at-it (both-silent {j = j} p) (suc k) l e = at-it p (suc k) (≤-suc j k l) e
  at-it (both-yield p)  zero    () e
  at-it (both-yield p)  (suc k) l e = at-it p k l (cong (λ s → tail (fst s) , snd s) e)
    where
    tail : List A → List A
    tail []       = []
    tail (_ ∷ vs) = vs

  ----------------------------------------------------------------------
  -- Counted replies: the first k answers within q

  -- How many answers the notes have.
  how-many : Trace A → Nat
  how-many ended        = 0
  how-many going        = 0
  how-many (silent t)   = how-many t
  how-many (yields _ t) = suc (how-many t)

  counted-in : (k q : Nat) → Trace A → Reply A
  counted-in k q t = reply-of (read k q t)

  private
    step-silent : (r : Reply A) → Reply A
    step-silent (reply vs s m) = reply vs s (suc m)
    step-yield : A → Reply A → Reply A
    step-yield v (reply vs s m) = reply (v ∷ vs) s (suc m)
    back-silent back-yield : Reply A → Reply A
    back-silent (reply vs s m)       = reply vs s (∸1 m)
    back-yield  (reply [] s m)       = reply [] s (∸1 m)
    back-yield  (reply (_ ∷ vs) s m) = reply vs s (∸1 m)

    -- One answer after a silent transition is found by the second at the earliest.
    not-first : (q : Nat) (t : Trace A) {w : A} {ws : List A} {s : Status} → counted-in 1 (suc q) (silent t) ≡ reply (w ∷ ws) s 1 → ⊥
    not-first zero    t            ()
    not-first (suc q) ended        ()
    not-first (suc q) going        ()
    not-first (suc q) (silent t)   ()
    not-first (suc q) (yields v t) ()

    first-of : (w : Nat) (v : A) (t : Trace A) → counted-in 1 (suc w) (yields v t) ≡ reply (v ∷ []) (shows t) 1
    first-of w v t = refl

    least-1 : (n : Nat) → least 1 (suc n) ≡ 1
    least-1 n = refl
    least-1′ : (n : Nat) → least (suc n) 1 ≡ 1
    least-1′ zero    = refl
    least-1′ (suc n) = refl

    cost-0 : (m : Nat) → least m zero ≡ zero
    cost-0 zero    = refl
    cost-0 (suc m) = refl

  -- All replies up to the k-th are the same, and the k-th found fewer than k: no difference.
  no-place : {t u : Trace A} {j : Nat} (q k : Nat) → Fits q t → Fits q u → Place A t u j
           → ((i : Nat) → suc i ≤ suc k → counted-in (suc i) q t ≡ counted-in (suc i) q u) → fewer d (suc k) (found (read (suc k) q t)) ≡ true → ⊥
  no-place {t = ended}      {u = ended}      q k f g (status-now n) same less = n refl
  no-place {t = going}      {u = going}      q k f g (status-now n) same less = n refl
  no-place {t = ended}      {u = going}      zero    k f g (status-now n) same less = n (cong Reply.status (same 0 tt))
  no-place {t = going}      {u = ended}      zero    k f g (status-now n) same less = n (cong Reply.status (same 0 tt))
  no-place {t = ended}      {u = silent u}   (suc q) k f g (status-now n) same less = zero≢suc (cong Reply.cost (same 0 tt))
    where
    zero≢suc : {n : Nat} → zero ≡ suc n → ⊥
    zero≢suc ()
  no-place {t = ended}      {u = yields w u} (suc q) k f g (status-now n) same less = []≢∷ (cong Reply.answers (same 0 tt))
  no-place {t = silent t}   {u = ended}      (suc q) k f g (status-now n) same less = suc≢zero (cong Reply.cost (same 0 tt))
    where
    suc≢zero : {n : Nat} → suc n ≡ zero → ⊥
    suc≢zero ()
  no-place {t = yields v t} {u = ended}      (suc q) k f g (status-now n) same less = []≢∷ (sym (cong Reply.answers (same 0 tt)))
  no-place {t = silent t}   {u = silent u}   q k f g (status-now n) same less = n refl
  no-place {t = silent t}   {u = yields w u} q k f g (status-now n) same less = n refl
  no-place {t = yields v t} {u = silent u}   q k f g (status-now n) same less = n refl
  no-place {t = yields v t} {u = yields w u} q k f g (status-now n) same less = n refl
  no-place {t = going}      {u = silent u}   zero    k f () (status-now n) same less
  no-place {t = going}      {u = silent u}   (suc q) k () g (status-now n) same less
  no-place {t = going}      {u = yields w u} zero    k f () (status-now n) same less
  no-place {t = going}      {u = yields w u} (suc q) k () g (status-now n) same less
  no-place {t = silent t}   {u = going}      zero    k () g (status-now n) same less
  no-place {t = silent t}   {u = going}      (suc q) k f () (status-now n) same less
  no-place {t = yields v t} {u = going}      zero    k () g (status-now n) same less
  no-place {t = yields v t} {u = going}      (suc q) k f () (status-now n) same less
  no-place zero    k () g (values n) same less
  no-place zero    k () g only-one same less
  no-place zero    k () g only-other same less
  no-place zero    k () g (both-silent p) same less
  no-place zero    k () g (both-yield p) same less
  no-place (suc q) k f g (values n)      same less = n (one-is (cong Reply.answers (same 0 tt)))
  no-place (suc q) k f g only-one        same less = not-first q _ (same 0 tt)
  no-place (suc q) k f g only-other      same less = not-first q _ (sym (same 0 tt))
  no-place (suc q) k f g (both-silent p) same less = no-place q k f g p (λ i l → cong back-silent (same i l)) less
  no-place (suc q) zero    f g (both-yield p) same ()
  no-place (suc q) (suc k) f g (both-yield p) same less = no-place q k f g p (λ i l → cong back-yield (same (suc i) l)) less

  -- All replies before the k-th are the same, and the k-th differs: the smaller of the two
  -- costs is the place.
  private
    place-0 : {t u : Trace A} {j : Nat} → Place A t u j → (shows t ≡ shows u → ⊥) → 0 ≡ j
    place-0 (status-now _)  n = refl
    place-0 (values _)      n = ⊥-elim (n refl)
    place-0 only-one        n = ⊥-elim (n refl)
    place-0 only-other      n = ⊥-elim (n refl)
    place-0 (both-silent _) n = ⊥-elim (n refl)
    place-0 (both-yield _)  n = ⊥-elim (n refl)

  cost-in : (k q : Nat) → Trace A → Nat
  cost-in k q t = made (read k q t)

  at-cost : {t u : Trace A} {j : Nat} (q k : Nat) → Fits q t → Fits q u → Place A t u j
          → ((i : Nat) → suc i ≤ k → counted-in (suc i) q t ≡ counted-in (suc i) q u) → (counted-in (suc k) q t ≡ counted-in (suc k) q u → ⊥)
          → least (cost-in (suc k) q t) (cost-in (suc k) q u) ≡ j
  at-cost {t = ended}      {u = u}          zero    k f g (status-now n) same differs = refl
  at-cost {t = ended}      {u = u}          (suc q) k f g (status-now n) same differs = refl
  at-cost {t = going}      {u = u}          zero    k f g (status-now n) same differs = refl
  at-cost {t = silent t}   {u = ended}      (suc q) k f g (status-now n) same differs = refl
  at-cost {t = yields v t} {u = ended}      (suc q) k f g (status-now n) same differs = refl
  at-cost {t = silent t}   {u = silent u}   q k f g (status-now n) same differs = ⊥-elim (n refl)
  at-cost {t = silent t}   {u = yields w u} q k f g (status-now n) same differs = ⊥-elim (n refl)
  at-cost {t = yields v t} {u = silent u}   q k f g (status-now n) same differs = ⊥-elim (n refl)
  at-cost {t = yields v t} {u = yields w u} q k f g (status-now n) same differs = ⊥-elim (n refl)
  at-cost {t = going}      {u = u}          (suc q) k () g (status-now n) same differs
  at-cost {t = silent t}   {u = u}          zero    k () g (status-now n) same differs
  at-cost {t = yields v t} {u = u}          zero    k () g (status-now n) same differs
  at-cost {t = silent t}   {u = going}      (suc q) k f () (status-now n) same differs
  at-cost {t = yields v t} {u = going}      (suc q) k f () (status-now n) same differs
  at-cost zero    k () g (values n) same differs
  at-cost zero    k () g only-one same differs
  at-cost zero    k () g only-other same differs
  at-cost zero    k () g (both-silent p) same differs
  at-cost zero    k () g (both-yield p) same differs
  at-cost (suc q) zero    f g (values n)      same differs = refl
  at-cost (suc q) (suc k) f g (values n)      same differs = ⊥-elim (n (one-is (cong Reply.answers (same 0 tt))))
  at-cost (suc q) zero    f g only-one        same differs = least-1′ _
  at-cost (suc q) (suc k) f g only-one        same differs = ⊥-elim (not-first q _ (same 0 tt))
  at-cost (suc q) zero    f g only-other      same differs = refl
  at-cost (suc q) (suc k) f g only-other      same differs = ⊥-elim (not-first q _ (sym (same 0 tt)))
  at-cost (suc q) k f g (both-silent p) same differs = cong suc (at-cost q k f g p (λ i l → cong back-silent (same i l)) (λ e → differs (cong step-silent e)))
  at-cost (suc q) zero    f g (both-yield {v = v} p) same differs = cong suc (place-0 p λ e → differs (cong (λ s → reply (v ∷ []) s 1) e))
  at-cost (suc q) (suc k) f g (both-yield {v = v} p) same differs = cong suc (at-cost q k f g p (λ i l → cong back-yield (same (suc i) l)) (λ e → differs (cong (step-yield v) e)))

  private
    -- Within q there are at most q answers.
    few-within : (k q : Nat) (t : Trace A) → fewer d (suc q) (found (read k q t)) ≡ true
    few-within zero    q       t            = refl
    few-within (suc k) zero    t            = refl
    few-within (suc k) (suc q) ended        = refl
    few-within (suc k) (suc q) going        = refl
    few-within (suc k) (suc q) (silent t)   = more-room (suc q) (found (read (suc k) q t)) (few-within (suc k) q t)
      where
      more-room : (n : Nat) (vs : List A) → fewer d n vs ≡ true → fewer d (suc n) vs ≡ true
      more-room (suc n) []       e = refl
      more-room (suc n) (v ∷ vs) e = more-room n vs e
    few-within (suc k) (suc q) (yields v t) = few-within k q t

    enough : (n k q : Nat) (t : Trace A) → fewer d n (found (read k q t)) ≡ false → n ≤ how-many t
    enough zero    k       q       t            e = tt
    enough (suc n) zero    q       t            ()
    enough (suc n) (suc k) zero    t            ()
    enough (suc n) (suc k) (suc q) ended        ()
    enough (suc n) (suc k) (suc q) going        ()
    enough (suc n) (suc k) (suc q) (silent t)   e = enough (suc n) (suc k) q t e
    enough (suc n) (suc k) (suc q) (yields v t) e = enough n k q t e

    true≢false : true ≡ false → ⊥
    true≢false ()

    +-suc : (m n : Nat) → m + suc n ≡ suc (m + n)
    +-suc zero    n = refl
    +-suc (suc m) n = cong suc (+-suc m n)

    right-≤ : (n b : Nat) → b ≤ n + b
    right-≤ zero    b = ≤-refl b
    right-≤ (suc n) b = ≤-suc b (n + b) (right-≤ n b)

    split-last : (i b : Nat) → suc i ≤ suc b → (suc i ≤ b) ⊎ (i ≡ b)
    split-last zero    zero    l = inr refl
    split-last zero    (suc b) l = inl tt
    split-last (suc i) (suc b) l with split-last i b l
    ... | inl p = inl p
    ... | inr e = inr (cong suc e)

  ----------------------------------------------------------------------
  -- The callers, on any two views that reply from notes

  module _ (q : Nat) (t u : Trace A) (f : Fits q t) (g : Fits q u) where

    module _ (see : Views (Shown A)) (left : (b : Nat) → b ≤ q → see one (b answers-within b) ≡ page-in b b t)
             (right : (b : Nat) → b ≤ q → see other (b answers-within b) ≡ page-in b b u) where

      pages-go : (n b : Nat) → n + b ≡ suc q → {m : Maybe Nat} → Truth t u m → ((j : Nat) → m ≡ just j → b ≤ j) → result see (pages d n b) ≡ m
      pages-go zero    b l (same-notes _) z = refl
      pages-go zero    b l (place-at j p) z = ⊥-elim (not-less q (subst (_≤ q) l (≤-trans b j q (z j refl) (place-within q f g p))))
      pages-go (suc n) b l {m} T z = by (shown-same d (see one (b answers-within b)) (see other (b answers-within b))) T
        where
        b≤q : b ≤ q
        b≤q = subst (b ≤_) (cong ∸1 l) (right-≤ n b)
        by : Dec (see one (b answers-within b) ≡ see other (b answers-within b)) → Truth t u m → result see (pages-if d n b (shown-same d (see one (b answers-within b)) (see other (b answers-within b)))) ≡ m
        by _ T with shown-same d (see one (b answers-within b)) (see other (b answers-within b))
        by _ (same-notes r) | yes e = pages-go n (suc b) (trans (+-suc n b) l) (same-notes r) λ _ ()
        by _ (same-notes r) | no ne = ⊥-elim (ne (trans (left b b≤q) (trans (cong (page-in b b) r) (sym (right b b≤q)))))
        by _ (place-at j p) | yes e = pages-go n (suc b) (trans (+-suc n b) l) (place-at j p) λ i r → subst (suc b ≤_) (is-just r) later
          where
          later : suc b ≤ j
          later with split-last b j (z j refl)
          ... | inl p′ = p′
          ... | inr r = ⊥-elim (at-it (subst (Place A t u) (sym r) p) b (≤-refl b) (trans (sym (left b b≤q)) (trans e (right b b≤q))))
        by _ (place-at j p) | no ne = cong just (≤-antisym b j (z j refl) (first-one (split b j)))
          where
          split : (b j : Nat) → (suc b ≤ j) ⊎ (j ≤ b)
          split b       zero    = inr tt
          split zero    (suc j) = inl tt
          split (suc b) (suc j) = split b j
          first-one : (suc b ≤ j) ⊎ (j ≤ b) → j ≤ b
          first-one (inl l′) = ⊥-elim (ne (trans (left b b≤q) (trans (before p b b l′) (sym (right b b≤q)))))
          first-one (inr l′) = l′

    module _ (see : Views (Reply A)) (left : (k : Nat) → see one (k answers-within q) ≡ counted-in k q t)
             (right : (k : Nat) → see other (k answers-within q) ≡ counted-in k q u) where

      private
        r₁ r₂ : Nat → Reply A
        r₁ k = see one (suc k answers-within q)
        r₂ k = see other (suc k answers-within q)

      answers-go : (n k : Nat) → n + k ≡ suc q → {m : Maybe Nat} → Truth t u m → ((i : Nat) → suc i ≤ k → counted-in (suc i) q t ≡ counted-in (suc i) q u)
                 → fewer d k (found (read k q t)) ≡ false → result see (firsts d n (suc k) q) ≡ m
      answers-go zero    k refl T same full = ⊥-elim (true≢false (trans (sym (few-within k q t)) full))
      answers-go (suc n) k l {m} T same full with reply-same d (r₁ k) (r₂ k)
      answers-go (suc n) k l (same-notes r) same full | no ne = ⊥-elim (ne (trans (left (suc k)) (trans (cong (counted-in (suc k) q) r) (sym (right (suc k))))))
      answers-go (suc n) k l (place-at j p) same full | no ne =
        cong just (trans (cong₂-least (cong Reply.cost (left (suc k))) (cong Reply.cost (right (suc k)))) (at-cost q k f g p same λ e → ne (trans (left (suc k)) (trans e (sym (right (suc k)))))))
        where
        cong₂-least : {a a′ b b′ : Nat} → a ≡ a′ → b ≡ b′ → least a b ≡ least a′ b′
        cong₂-least refl refl = refl
      answers-go (suc n) k l {m} T same full | yes e = by (fewer d (suc k) (Reply.answers (r₁ k))) refl T
        where
        now : (i : Nat) → suc i ≤ suc k → counted-in (suc i) q t ≡ counted-in (suc i) q u
        now i l′ with split-last i k l′
        ... | inl p    = same i p
        ... | inr refl = trans (sym (left (suc k))) (trans e (right (suc k)))
        here : {b : Bool} → fewer d (suc k) (Reply.answers (r₁ k)) ≡ b → fewer d (suc k) (found (read (suc k) q t)) ≡ b
        here = trans (cong (λ r → fewer d (suc k) (Reply.answers r)) (sym (left (suc k))))
        by : (b : Bool) → fewer d (suc k) (Reply.answers (r₁ k)) ≡ b → Truth t u m → result see (firsts-on d n (suc k) q b) ≡ m
        by true  h (same-notes r) = refl
        by true  h (place-at j p) = ⊥-elim (no-place q k f g p now (here h))
        by false h T              = answers-go n (suc k) (trans (+-suc n k) l) T now (here h)

      -- The number of probes.
      answers-count : (n k : Nat) → fewer d k (found (read k q t)) ≡ false → Σ Nat λ p → (length (asked see (firsts d n (suc k) q)) ≡ p + p) × (k + p ≤ suc (how-many t))
      answers-count zero    k full = 0 , (refl , subst (_≤ suc (how-many t)) (sym (+0 k)) (≤-suc k (how-many t) (enough k k q t full)))
        where
        +0 : (m : Nat) → m + zero ≡ m
        +0 zero    = refl
        +0 (suc m) = cong suc (+0 m)
      answers-count (suc n) k full with reply-same d (r₁ k) (r₂ k)
      ... | no _  = 1 , (refl , subst (_≤ suc (how-many t)) (sym (trans (+-suc k 0) (cong suc (+0 k)))) (enough k k q t full))
        where
        +0 : (m : Nat) → m + zero ≡ m
        +0 zero    = refl
        +0 (suc m) = cong suc (+0 m)
      ... | yes _ = by (fewer d (suc k) (Reply.answers (r₁ k))) refl
        where
        +0 : (m : Nat) → m + zero ≡ m
        +0 zero    = refl
        +0 (suc m) = cong suc (+0 m)
        by : (b : Bool) → fewer d (suc k) (Reply.answers (r₁ k)) ≡ b → Σ Nat λ p → (suc (suc (length (asked see (firsts-on d n (suc k) q b)))) ≡ p + p) × (k + p ≤ suc (how-many t))
        by true  h = 1 , (refl , subst (_≤ suc (how-many t)) (sym (trans (+-suc k 0) (cong suc (+0 k)))) (enough k k q t full))
        by false h with answers-count n (suc k) (trans (cong (λ r → fewer d (suc k) (Reply.answers r)) (sym (left (suc k)))) h)
        ... | p , (c , l) = suc p , (cong suc (trans (cong suc c) (sym (+-suc p p))) , subst (_≤ suc (how-many t)) (sym (+-suc k p)) l)

  -- By pages, whatever is seen.
  pages-count : (see : Views (Shown A)) (n b : Nat) → Σ Nat λ p → (length (asked see (pages d n b)) ≡ p + p) × (p ≤ n)
  pages-count see zero    b = 0 , (refl , tt)
  pages-count see (suc n) b with shown-same d (see one (b answers-within b)) (see other (b answers-within b))
  ... | no _  = 1 , (refl , tt)
  ... | yes _ with pages-count see n (suc b)
  ...   | p , (c , l) = suc p , (cong suc (trans (cong suc c) (sym (+-suc p p))) , l)

  -- No quota is above q.
  Within : Nat → List (Side × Request) → Set
  Within q []                              = ⊤
  Within q ((_ , (k answers-within w)) ∷ rs) = (w ≤ q) × Within q rs

  pages-within : (q : Nat) (see : Views (Shown A)) (n b : Nat) → n + b ≡ suc q → Within q (asked see (pages d n b))
  pages-within q see zero    b l = tt
  pages-within q see (suc n) b l = b≤q , (b≤q , by (shown-same d (see one (b answers-within b)) (see other (b answers-within b))))
    where
    b≤q : b ≤ q
    b≤q = subst (b ≤_) (cong ∸1 l) (right-≤ n b)
    by : {P : Set} (D : Dec P) → Within q (asked see (pages-if d n b D))
    by (yes _) = pages-within q see n (suc b) (trans (+-suc n b) l)
    by (no _)  = tt

  answers-within′ : (q : Nat) (see : Views (Reply A)) (n k : Nat) → Within q (asked see (firsts d n k q))
  answers-within′ q see zero    k = tt
  answers-within′ q see (suc n) k = ≤-refl q , (≤-refl q , by (reply-same d (see one (k answers-within q)) (see other (k answers-within q))))
    where
    on : (b : Bool) → Within q (asked see (firsts-on d n k q b))
    on true  = tt
    on false = answers-within′ q see n (suc k)
    by : {P : Set} (D : Dec P) → Within q (asked see (firsts-if d n k q (see one (k answers-within q)) (see other (k answers-within q)) D))
    by (yes _) = on (fewer d k (Reply.answers (see one (k answers-within q))))
    by (no _)  = tt

------------------------------------------------------------------------
-- Any two sessions, each of a store of its own

module _ (d : Discrete A) (h h′ : Keeping) (x : SessionIn h A) (y : SessionIn h′ A) (q : Nat) where

  private
    t  = notes h q x
    u  = notes h′ q y
    ft = notes-fit h q x
    fu = notes-fit h′ q y

  -- What `apart` says of the notes: the budget of CA24C, or no difference.
  no-place-same : apart d t u ≡ nothing → t ≡ u
  no-place-same = is-same d (truth d q t u ft fu)

  first-place : (j : Nat) → apart d t u ≡ just j → Σ (First-difference h h′ x y q) λ D → First-difference.budget D ≡ j
  first-place j e = record { budget = j ; within = j≤q ; one-page = λ r → at-it d p j (≤-refl j) (trans (sym (look-is h q j j x j≤q)) (trans (one-is r) (look-is h′ q j j y j≤q)))
                           ; none-with-less = λ i l c f P → no-difference h h′ x y i (trans (sym (notes-shorter h i q x (less i l))) (trans (shorter p i l) (notes-shorter h′ i q y (less i l)))) c f P } , refl
    where
    p : Place d A t u j
    p = is-place d (truth d q t u ft fu) e
    j≤q : j ≤ q
    j≤q = place-within d q ft fu p
    less : (i : Nat) → suc i ≤ j → i ≤ q
    less i l = ≤-trans i (suc i) q (≤-suc i i (≤-refl i)) (≤-trans (suc i) j q l j≤q)
    shorter : {t u : Trace A} {j : Nat} → Place d A t u j → (i : Nat) → suc i ≤ j → up-to i t ≡ up-to i u
    shorter (values _)      zero    l = refl
    shorter only-one        zero    l = refl
    shorter only-other      zero    l = refl
    shorter (both-silent p) zero    l = refl
    shorter (both-silent p) (suc i) l = cong silent (shorter p i l)
    shorter (both-yield p)  zero    l = refl
    shorter (both-yield p)  (suc i) l = cong (yields _) (shorter p i l)

  private
    see  = views h h′ x y
    see# = views-counted h h′ x y

  -- Both callers find it.
  pages-find : result see (by-pages d q) ≡ apart d t u
  pages-find = pages-go d q t u ft fu see (λ b l → look-is h q b b x l) (λ b l → look-is h′ q b b y l) (suc q) 0 (+0 (suc q)) (truth d q t u ft fu) (λ _ _ → tt)
    where
    +0 : (m : Nat) → m + zero ≡ m
    +0 zero    = refl
    +0 (suc m) = cong suc (+0 m)

  answers-find : result see# (by-answers d q) ≡ apart d t u
  answers-find = answers-go d q t u ft fu see# (λ k → look-counted-is h q k q x (≤-refl q)) (λ k → look-counted-is h′ q k q y (≤-refl q)) (suc q) 0 (+0 (suc q)) (truth d q t u ft fu) (λ _ ()) refl
    where
    +0 : (m : Nat) → m + zero ≡ m
    +0 zero    = refl
    +0 (suc m) = cong suc (+0 m)

  -- p probes of each snapshot.
  pages-few : Σ Nat λ p → (length (asked see (by-pages d q)) ≡ p + p) × (p ≤ suc q)
  pages-few = pages-count d see (suc q) 0

  answers-few : Σ Nat λ p → (length (asked see# (by-answers d q)) ≡ p + p) × (p ≤ suc (how-many d t))
  answers-few = answers-count d q t u ft fu see# (λ k → look-counted-is h q k q x (≤-refl q)) (λ k → look-counted-is h′ q k q y (≤-refl q)) (suc q) 0 refl

  each-within : Within d q (asked see (by-pages d q)) × Within d q (asked see# (by-answers d q))
  each-within = pages-within d q see (suc q) 0 (+0 (suc q)) , answers-within′ d q see# (suc q) 1
    where
    +0 : (m : Nat) → m + zero ≡ m
    +0 zero    = refl
    +0 (suc m) = cong suc (+0 m)
