{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA26J, a finite search as a word: for each transition the answer that it gives, or
-- none. Here are two words that differ in one exchange, an answer and the silent transition
-- beside it, and which requests tell them apart. There are no sessions here.
module CA26J.Words where

open import Kics.Base
open import Kics.Bag using (sym; trans; cong)
open import Kics.Runtime
open import CA11F.Machine using (length)
open import CA23C.Trace using (Trace; ended; going; silent; yields; Read; found; made; rest; read; one-more; with-answer; shows; Shown; up-to)

private variable
  A : Set

Word : Set → Set
Word A = List (Maybe A)

-- The notes of a search that makes these transitions and is over then.
as-notes : Word A → Trace A
as-notes []             = ended
as-notes (nothing ∷ w)  = silent (as-notes w)
as-notes (just v ∷ w)   = yields v (as-notes w)

number-of-answers : Word A → Nat
number-of-answers []            = 0
number-of-answers (nothing ∷ w) = number-of-answers w
number-of-answers (just _ ∷ w)  = suc (number-of-answers w)

-- What a request shows, answered from notes.
page : (k w : Nat) → Trace A → Shown A
page k w t = found (read k w t) , shows (rest (read k w t))

-- Notes for as many transitions as the quota are enough.
page-up-to : (k w : Nat) (t : Trace A) → page k w (up-to w t) ≡ page k w t
page-up-to zero    zero    ended        = refl
page-up-to zero    zero    going        = refl
page-up-to zero    zero    (silent t)   = refl
page-up-to zero    zero    (yields v t) = refl
page-up-to zero    (suc w) ended        = refl
page-up-to zero    (suc w) going        = refl
page-up-to zero    (suc w) (silent t)   = refl
page-up-to zero    (suc w) (yields v t) = refl
page-up-to (suc k) zero    ended        = refl
page-up-to (suc k) zero    going        = refl
page-up-to (suc k) zero    (silent t)   = refl
page-up-to (suc k) zero    (yields v t) = refl
page-up-to (suc k) (suc w) ended        = refl
page-up-to (suc k) (suc w) going        = refl
page-up-to (suc k) (suc w) (silent t)   = page-up-to (suc k) w t
page-up-to (suc k) (suc w) (yields v t) = cong (λ s → (v ∷ fst s) , snd s) (page-up-to k w t)

made-up-to : (k w : Nat) (t : Trace A) → made (read k w (up-to w t)) ≡ made (read k w t)
made-up-to zero    w       t            = refl
made-up-to (suc k) zero    t            = refl
made-up-to (suc k) (suc w) ended        = refl
made-up-to (suc k) (suc w) going        = refl
made-up-to (suc k) (suc w) (silent t)   = cong suc (made-up-to (suc k) w t)
made-up-to (suc k) (suc w) (yields v t) = cong suc (made-up-to k w t)

------------------------------------------------------------------------
-- The exchange: after p comes the answer v and then a silent transition, or the other way

module Exchange (p : Word A) (v : A) (r : Word A) where

  early late : Word A
  early = p ++ (just v ∷ nothing ∷ r)
  late  = p ++ (nothing ∷ just v ∷ r)

  same-length : length early ≡ length late
  same-length = by p
    where
    by : (p : Word A) → length (p ++ (just v ∷ nothing ∷ r)) ≡ length (p ++ (nothing ∷ just v ∷ r))
    by []      = refl
    by (_ ∷ p) = cong suc (by p)

-- The requests that tell them apart, for k answers within w transitions. The quota ends just
-- between the two and one answer more than p has is wanted. Or exactly that one is wanted,
-- the quota is larger, and nothing follows: then one search is over after it, and the other isn't.
Tells : (p r : Word A) (k w : Nat) → Set
Tells p r k w = ((w ≡ suc (length p)) × (suc (number-of-answers p) ≤ k))
              ⊎ ((suc (suc (length p)) ≤ w) × ((k ≡ suc (number-of-answers p)) × (r ≡ [])))

private
  one-less : Nat → Nat
  one-less zero    = zero
  one-less (suc n) = n

  -- A step of p on both sides.
  after-silent : {p r : Word A} {k w : Nat} → Tells p r (suc k) w → Tells (nothing ∷ p) r (suc k) (suc w)
  after-silent (inl (e , l)) = inl (cong suc e , l)
  after-silent (inr (l , e)) = inr (l , e)

  before-silent : {p r : Word A} {k w : Nat} → Tells (nothing ∷ p) r (suc k) (suc w) → Tells p r (suc k) w
  before-silent (inl (e , l)) = inl (cong one-less e , l)
  before-silent (inr (l , e)) = inr (l , e)

  after-answer : {p r : Word A} {u : A} {k w : Nat} → Tells p r k w → Tells (just u ∷ p) r (suc k) (suc w)
  after-answer (inl (e , l))       = inl (cong suc e , l)
  after-answer (inr (l , (e , f))) = inr (l , (cong suc e , f))

  before-answer : {p r : Word A} {u : A} {k w : Nat} → Tells (just u ∷ p) r (suc k) (suc w) → Tells p r k w
  before-answer (inl (e , l))       = inl (cong one-less e , l)
  before-answer (inr (l , (e , f))) = inr (l , (cong one-less e , f))

  put : A → Shown A → Shown A
  put v s = (v ∷ fst s) , snd s

  take-off : {v : A} {s s′ : Shown A} → put v s ≡ put v s′ → s ≡ s′
  take-off {s = s} e = cong (λ { ([] , st) → [] , st ; (_ ∷ vs , st) → vs , st }) e

  empty? : (r : Word A) → (r ≡ []) ⊎ (shows (as-notes r) ≡ cut)
  empty? []            = inl refl
  empty? (nothing ∷ r) = inr refl
  empty? (just _ ∷ r)  = inr refl

  over-not-cut : {vs ws : List A} → _≡_ {A = Shown A} (vs , cut) (ws , exhausted) → ⊥
  over-not-cut e = by (cong snd e)
    where
    by : cut ≡ exhausted → ⊥
    by ()

  some-not-none : {v : A} {vs : List A} {s s′ : Status} → _≡_ {A = Shown A} ((v ∷ vs) , s) ([] , s′) → ⊥
  some-not-none e = by (cong fst e)
    where
    by : {v : A} {vs : List A} → v ∷ vs ≡ [] → ⊥
    by ()

module _ (v : A) (r : Word A) where

  open Exchange using (early; late)

  -- These requests do tell.
  tells : (p : Word A) (k w : Nat) → Tells p r k w → page k w (as-notes (early p v r)) ≡ page k w (as-notes (late p v r)) → ⊥
  tells []            (suc k)       (suc zero)    (inl _)                 e = some-not-none (trans e (shape k))
    where
    shape : (k : Nat) → page (suc k) 1 (as-notes (nothing ∷ just v ∷ r)) ≡ ([] , cut)
    shape k = refl
  tells []            (suc zero)    (suc (suc w)) (inr (_ , (_ , refl))) e = over-not-cut e
  tells []            (suc (suc k)) (suc (suc w)) (inr (_ , (() , _)))   e
  tells []            (suc k)       zero          (inl (() , _))         e
  tells []            (suc k)       (suc (suc w)) (inl (() , _))         e
  tells []            (suc k)       zero          (inr (() , _))         e
  tells []            (suc k)       (suc zero)    (inr (() , _))         e
  tells []            zero          w             (inl (_ , ()))         e
  tells []            zero          w             (inr (_ , (() , _)))   e
  tells (nothing ∷ p) (suc k)       (suc w)       t                      e = tells p (suc k) w (before-silent {p = p} {r = r} t) e
  tells (nothing ∷ p) (suc k)       zero          (inl (() , _))         e
  tells (nothing ∷ p) (suc k)       zero          (inr (() , _))         e
  tells (nothing ∷ p) zero          w             (inl (_ , ()))         e
  tells (nothing ∷ p) zero          w             (inr (_ , (() , _)))   e
  tells (just u ∷ p)  (suc k)       (suc w)       t                      e = tells p k w (before-answer {p = p} {r = r} {u = u} t) (take-off {v = u} e)
  tells (just u ∷ p)  (suc k)       zero          (inl (() , _))         e
  tells (just u ∷ p)  (suc k)       zero          (inr (() , _))         e
  tells (just u ∷ p)  zero          w             (inl (_ , ()))         e
  tells (just u ∷ p)  zero          w             (inr (_ , (() , _)))   e

  -- No other does.
  no-other : (p : Word A) (k w : Nat) → (Tells p r k w → ⊥) → page k w (as-notes (early p v r)) ≡ page k w (as-notes (late p v r))
  no-other []            zero          w             n = refl
  no-other []            (suc k)       zero          n = refl
  no-other []            (suc k)       (suc zero)    n = ⊥-elim (n (inl (refl , tt)))
  no-other []            (suc zero)    (suc (suc w)) n = by (empty? r)
    where
    by : (r ≡ []) ⊎ (shows (as-notes r) ≡ cut) → page 1 (suc (suc w)) (as-notes (just v ∷ nothing ∷ r)) ≡ page 1 (suc (suc w)) (as-notes (nothing ∷ just v ∷ r))
    by (inl e) = ⊥-elim (n (inr (tt , (refl , e))))
    by (inr c) = trans (left-side w) (cong (λ st → (v ∷ []) , st) (sym c))
      where
      left-side : (w : Nat) → page 1 (suc (suc w)) (as-notes (just v ∷ nothing ∷ r)) ≡ ((v ∷ []) , cut)
      left-side w = refl
  no-other []            (suc (suc k)) (suc (suc w)) n = refl
  no-other (nothing ∷ p) zero          w             n = refl
  no-other (nothing ∷ p) (suc k)       zero          n = refl
  no-other (nothing ∷ p) (suc k)       (suc w)       n = no-other p (suc k) w λ t → n (after-silent {p = p} {r = r} t)
  no-other (just u ∷ p)  zero          w             n = refl
  no-other (just u ∷ p)  (suc k)       zero          n = refl
  no-other (just u ∷ p)  (suc k)       (suc w)       n = cong (put u) (no-other p k w λ t → n (after-answer {p = p} {r = r} {u = u} t))

  -- A reply with its cost: the first answer after p comes one transition later.
  cost-early : (p : Word A) (m : Nat) → made (read (suc (number-of-answers p)) (suc (suc (length p)) + m) (as-notes (early p v r))) ≡ suc (length p)
  cost-early []            m = refl
  cost-early (nothing ∷ p) m = cong suc (cost-early p m)
  cost-early (just _ ∷ p)  m = cong suc (cost-early p m)

  cost-late : (p : Word A) (m : Nat) → made (read (suc (number-of-answers p)) (suc (suc (length p)) + m) (as-notes (late p v r))) ≡ suc (suc (length p))
  cost-late []            m = refl
  cost-late (nothing ∷ p) m = cong suc (cost-late p m)
  cost-late (just _ ∷ p)  m = cong suc (cost-late p m)

  -- The notes are the same up to the exchange, and never again.
  same-before : (p : Word A) (q : Nat) → q ≤ length p → up-to q (as-notes (early p v r)) ≡ up-to q (as-notes (late p v r))
  same-before []            zero    l = refl
  same-before (nothing ∷ p) zero    l = refl
  same-before (just _ ∷ p)  zero    l = refl
  same-before (nothing ∷ p) (suc q) l = cong silent (same-before p q l)
  same-before (just u ∷ p)  (suc q) l = cong (yields u) (same-before p q l)

  other-after : (p : Word A) (q : Nat) → suc (length p) ≤ q → up-to q (as-notes (early p v r)) ≡ up-to q (as-notes (late p v r)) → ⊥
  other-after []            (suc q) l e = by e
    where
    by : {t u : Trace A} → yields v t ≡ silent u → ⊥
    by ()
  other-after (nothing ∷ p) (suc q) l e = other-after p q l (cong (λ { (silent t) → t ; t → t }) e)
  other-after (just u ∷ p)  (suc q) l e = other-after p q l (cong (λ { (yields _ t) → t ; t → t }) e)

-- If something follows, a request tells at most one place of the exchange.
one-place : (p r p′ r′ : Word A) (k w : Nat) → (r ≡ [] → ⊥) → (r′ ≡ [] → ⊥) → Tells p r k w → Tells p′ r′ k w → length p ≡ length p′
one-place p r p′ r′ k w n n′ (inl (e , _))       (inl (e′ , _))       = cong one-less (trans (sym e) e′)
one-place p r p′ r′ k w n n′ (inr (_ , (_ , e))) _                    = ⊥-elim (n e)
one-place p r p′ r′ k w n n′ _                   (inr (_ , (_ , e))) = ⊥-elim (n′ e)
