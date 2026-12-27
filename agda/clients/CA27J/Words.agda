{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA27J, words: for each transition of a search the answer that it gives, or none. A
-- search from its beginning holds one subtree, and that is the only thing that sets it apart
-- from a snapshot: `Fine c` says which words c subtrees allow, and `Whole` which are the
-- whole of a search from its beginning. No session is here.
--
-- The second part is about a pair: an answer, and the same answer one transition later. It
-- says which requests show the difference, with and without the cost in the reply.
module CA27J.Words where

open import Kics.Base
open import Kics.Bag using (sym; trans; cong)
open import Kics.Runtime
open import CA23C.Trace using (Trace; ended; going; silent; yields; read; Shown; Reply; reply; up-to; shows)
open import CA25K.Probing using (length)
open import CA25K.Reading using (shown-of; reply-of)

private variable
  A : Set

Word : Set → Set
Word A = List (Maybe A)

note : Maybe A → Trace A → Trace A
note nothing  t = silent t
note (just v) t = yields v t

as-notes : Word A → Trace A
as-notes []      = ended
as-notes (l ∷ w) = note l (as-notes w)

-- An answer uses up a subtree. A transition without one adds one at the most. Before each
-- letter there is one left.
Fine : Nat → Word A → Set
Fine c       []            = ⊤
Fine zero    (_ ∷ _)       = ⊥
Fine (suc c) (nothing ∷ w) = Fine (suc (suc c)) w
Fine (suc c) (just _ ∷ w)  = Fine c w

-- The whole of a search from its beginning: a single leaf, or a choice and then what two
-- subtrees allow. Two aren't used up by one transition.
Whole : Word A → Set
Whole []            = ⊥
Whole (l ∷ [])      = ⊤
Whole (just _ ∷ _ ∷ _)  = ⊥
Whole (nothing ∷ w@(_ ∷ _)) = (2 ≤ length w) × Fine 2 w

------------------------------------------------------------------------
-- An answer v after p, or one transition later, and then r

sooner later : Word A → A → Word A → Word A
sooner p v r = p ++ (just v ∷ nothing ∷ r)
later  p v r = p ++ (nothing ∷ just v ∷ r)

-- If the first is fine then so is the second.
later-fine : (c : Nat) (p : Word A) (v : A) (r : Word A) → Fine c (sooner p v r) → Fine c (later p v r)
later-fine (suc zero)    []            v r ()
later-fine (suc (suc c)) []            v r f = f
later-fine (suc c)       (nothing ∷ p) v r f = later-fine (suc (suc c)) p v r f
later-fine (suc c)       (just _ ∷ p)  v r f = later-fine c p v r f

answers-in : Word A → Nat
answers-in []            = 0
answers-in (nothing ∷ p) = answers-in p
answers-in (just _ ∷ p)  = suc (answers-in p)

-- Which requests show it, for k answers within w transitions. The quota stops between the
-- two places and the answer is wanted; or it is the last one wanted and the quota is larger,
-- and then E says whether that shows.
Exposes : (E : Set) → Word A → (k w : Nat) → Set
Exposes E p             zero          w             = ⊥
Exposes E p             (suc k)       zero          = ⊥
Exposes E []            (suc k)       (suc zero)    = ⊤
Exposes E []            (suc zero)    (suc (suc w)) = E
Exposes E []            (suc (suc k)) (suc (suc w)) = ⊥
Exposes E (nothing ∷ p) (suc k)       (suc w)       = Exposes E p (suc k) w
Exposes E (just _ ∷ p)  (suc k)       (suc w)       = Exposes E p k w

-- The same with numbers.
Exposes-at : (E : Set) → Word A → (k w : Nat) → Set
Exposes-at E p k w = ((w ≡ suc (length p)) × (suc (answers-in p) ≤ k))
                   ⊎ ((suc (suc (length p)) ≤ w) × ((k ≡ suc (answers-in p)) × E))

private
  pred : Nat → Nat
  pred zero    = zero
  pred (suc n) = n

in-numbers : {E : Set} (p : Word A) (k w : Nat) → Exposes E p k w → Exposes-at E p k w
in-numbers []            (suc k)    (suc zero)    x = inl (refl , tt)
in-numbers []            (suc zero) (suc (suc w)) x = inr (tt , (refl , x))
in-numbers (nothing ∷ p) (suc k)    (suc w)       x with in-numbers p (suc k) w x
... | inl (e , l) = inl (cong suc e , l)
... | inr y       = inr y
in-numbers (just _ ∷ p)  (suc k)    (suc w)       x with in-numbers p k w x
... | inl (e , l)       = inl (cong suc e , l)
... | inr (l , (e , y)) = inr (l , (cong suc e , y))

from-numbers : {E : Set} (p : Word A) (k w : Nat) → Exposes-at E p k w → Exposes E p k w
from-numbers []            zero          w             (inl (_ , ()))
from-numbers []            zero          w             (inr (_ , (() , _)))
from-numbers []            (suc k)       zero          (inl (() , _))
from-numbers []            (suc k)       zero          (inr (() , _))
from-numbers []            (suc k)       (suc zero)    x                   = tt
from-numbers []            (suc zero)    (suc (suc w)) (inl (() , _))
from-numbers []            (suc zero)    (suc (suc w)) (inr (_ , (_ , y))) = y
from-numbers []            (suc (suc k)) (suc (suc w)) (inl (() , _))
from-numbers []            (suc (suc k)) (suc (suc w)) (inr (_ , (() , _)))
from-numbers (nothing ∷ p) zero          w             (inl (_ , ()))
from-numbers (nothing ∷ p) zero          w             (inr (_ , (() , _)))
from-numbers (nothing ∷ p) (suc k)       zero          (inl (() , _))
from-numbers (nothing ∷ p) (suc k)       zero          (inr (() , _))
from-numbers (nothing ∷ p) (suc k)       (suc w)       (inl (e , l))       = from-numbers p (suc k) w (inl (cong pred e , l))
from-numbers (nothing ∷ p) (suc k)       (suc w)       (inr x)             = from-numbers p (suc k) w (inr x)
from-numbers (just _ ∷ p)  zero          w             (inl (_ , ()))
from-numbers (just _ ∷ p)  zero          w             (inr (_ , (() , _)))
from-numbers (just _ ∷ p)  (suc k)       zero          (inl (() , _))
from-numbers (just _ ∷ p)  (suc k)       zero          (inr (() , _))
from-numbers (just _ ∷ p)  (suc k)       (suc w)       (inl (e , l))       = from-numbers p k w (inl (cong pred e , l))
from-numbers (just _ ∷ p)  (suc k)       (suc w)       (inr (l , (e , y))) = from-numbers p k w (inr (l , (cong pred e , y)))

page-of counted-of : (k w : Nat) → Word A → _
page-of    k w u = shown-of (read k w (as-notes u))
counted-of k w u = reply-of (read k w (as-notes u))

private
  onto-page : A → Shown A → Shown A
  onto-page v s = (v ∷ fst s) , snd s
  off-page : Shown A → Shown A
  off-page ([] , s)     = [] , s
  off-page (_ ∷ vs , s) = vs , s

  more-cost less-cost : Reply A → Reply A
  more-cost (reply vs s m) = reply vs s (suc m)
  less-cost (reply vs s m) = reply vs s (pred m)
  onto-reply : A → Reply A → Reply A
  onto-reply v (reply vs s m) = reply (v ∷ vs) s (suc m)
  off-reply : Reply A → Reply A
  off-reply (reply [] s m)       = reply [] s (pred m)
  off-reply (reply (_ ∷ vs) s m) = reply vs s (pred m)

  none-some : {v : A} {vs : List A} → [] ≡ v ∷ vs → ⊥
  none-some ()
  cut-over : cut ≡ exhausted → ⊥
  cut-over ()
  one-two : _≡_ {A = Nat} 1 2 → ⊥
  one-two ()

module _ (v : A) (r : Word A) where

  -- Replies without a cost: only the end of the search can show it later.
  page-shows : (p : Word A) (k w : Nat) → Exposes (r ≡ []) p k w → page-of k w (sooner p v r) ≡ page-of k w (later p v r) → ⊥
  page-shows []            (suc zero)    (suc zero)    x    e = none-some (sym (cong fst e))
  page-shows []            (suc (suc k)) (suc zero)    x    e = none-some (sym (cong fst e))
  page-shows []            (suc zero)    (suc (suc w)) refl e = cut-over (cong snd e)
  page-shows (nothing ∷ p) (suc k)       (suc w)       x    e = page-shows p (suc k) w x e
  page-shows (just u ∷ p)  (suc k)       (suc w)       x    e = page-shows p k w x (cong off-page e)

  page-hides : (p : Word A) (k w : Nat) → (Exposes (r ≡ []) p k w → ⊥) → page-of k w (sooner p v r) ≡ page-of k w (later p v r)
  page-hides []            zero          w             n = refl
  page-hides []            (suc k)       zero          n = refl
  page-hides []            (suc k)       (suc zero)    n = ⊥-elim (n tt)
  page-hides []            (suc zero)    (suc (suc w)) n = by r n
    where
    by : (r : Word A) → (r ≡ [] → ⊥) → page-of 1 (suc (suc w)) (just v ∷ nothing ∷ r) ≡ page-of 1 (suc (suc w)) (nothing ∷ just v ∷ r)
    by []            n = ⊥-elim (n refl)
    by (nothing ∷ r) n = refl
    by (just _ ∷ r)  n = refl
  page-hides []            (suc (suc k)) (suc (suc w)) n = refl
  page-hides (nothing ∷ p) zero          w             n = refl
  page-hides (nothing ∷ p) (suc k)       zero          n = refl
  page-hides (nothing ∷ p) (suc k)       (suc w)       n = page-hides p (suc k) w n
  page-hides (just u ∷ p)  zero          w             n = refl
  page-hides (just u ∷ p)  (suc k)       zero          n = refl
  page-hides (just u ∷ p)  (suc k)       (suc w)       n = cong (onto-page u) (page-hides p k w n)

  -- Replies with the cost: the request for just that answer shows it for any larger quota.
  cost-shows : (p : Word A) (k w : Nat) → Exposes ⊤ p k w → counted-of k w (sooner p v r) ≡ counted-of k w (later p v r) → ⊥
  cost-shows []            (suc zero)    (suc zero)    x e = none-some (sym (cong Reply.answers e))
  cost-shows []            (suc (suc k)) (suc zero)    x e = none-some (sym (cong Reply.answers e))
  cost-shows []            (suc zero)    (suc (suc w)) x e = one-two (cong Reply.cost e)
  cost-shows (nothing ∷ p) (suc k)       (suc w)       x e = cost-shows p (suc k) w x (cong less-cost e)
  cost-shows (just u ∷ p)  (suc k)       (suc w)       x e = cost-shows p k w x (cong off-reply e)

  cost-hides : (p : Word A) (k w : Nat) → (Exposes ⊤ p k w → ⊥) → counted-of k w (sooner p v r) ≡ counted-of k w (later p v r)
  cost-hides []            zero          w             n = refl
  cost-hides []            (suc k)       zero          n = refl
  cost-hides []            (suc k)       (suc zero)    n = ⊥-elim (n tt)
  cost-hides []            (suc zero)    (suc (suc w)) n = ⊥-elim (n tt)
  cost-hides []            (suc (suc k)) (suc (suc w)) n = refl
  cost-hides (nothing ∷ p) zero          w             n = refl
  cost-hides (nothing ∷ p) (suc k)       zero          n = refl
  cost-hides (nothing ∷ p) (suc k)       (suc w)       n = cong more-cost (cost-hides p (suc k) w n)
  cost-hides (just u ∷ p)  zero          w             n = refl
  cost-hides (just u ∷ p)  (suc k)       zero          n = refl
  cost-hides (just u ∷ p)  (suc k)       (suc w)       n = cong (onto-reply u) (cost-hides p k w n)

-- Notes for w transitions are enough for a request with quota w.
read-short : (k w : Nat) (t : Trace A) → reply-of (read k w (up-to w t)) ≡ reply-of (read k w t)
read-short zero    zero    ended        = refl
read-short zero    zero    going        = refl
read-short zero    zero    (silent t)   = refl
read-short zero    zero    (yields v t) = refl
read-short zero    (suc w) ended        = refl
read-short zero    (suc w) going        = refl
read-short zero    (suc w) (silent t)   = refl
read-short zero    (suc w) (yields v t) = refl
read-short (suc k) zero    ended        = refl
read-short (suc k) zero    going        = refl
read-short (suc k) zero    (silent t)   = refl
read-short (suc k) zero    (yields v t) = refl
read-short (suc k) (suc w) ended        = refl
read-short (suc k) (suc w) going        = refl
read-short (suc k) (suc w) (silent t)   = cong more-cost (read-short (suc k) w t)
read-short (suc k) (suc w) (yields v t) = cong (onto-reply v) (read-short k w t)

page-short : (k w : Nat) (t : Trace A) → shown-of (read k w (up-to w t)) ≡ shown-of (read k w t)
page-short k w t = cong (λ r → Reply.answers r , Reply.status r) (read-short k w t)
