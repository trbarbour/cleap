{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA26R, waiting before an inspection that costs something. The successes of a first tree are
-- served the plain way while no answer was seen, for as long as the patience lasts. Only then
-- is there an inspection. It is paid from a purse, and says how the remaining successes are
-- served. A purse goes in and comes out, so that one allowance can go through many calls.
module CA26R.Waits where

open import Kics.Base
open import Kics.Bag using (sym ; trans ; cong ; subst)
open import Kics.Runtime
open import CA13A.Agreement using (encode)
open import CA13A.Stream using (Stream ; yield ; done)
open import CA22J.Flow using (placed)
open import CA23R.Streams
open import CA25N.Purse
open import CA25N.Series using (total ; Within)
open import CA25O.Delay using (Way ; Patience ; always ; only)

private variable
  C X : Set

------------------------------------------------------------------------
-- What a run says, over many calls

data Event (C : Set) : Set where
  answer    : C → Event C
  inspected : Purse → Event C     -- what one inspection used
  over      : Status → Event C    -- one call has ended

Run : Set → Set
Run C = Stream (Event C)

-- What comes after a call gets its status and what is left in the purse.
Then : Set → Set
Then C = Status → Purse → Run C

follow : Stream C → (Status → Run C) → Run C
follow (yield c s) next = yield (answer c) (follow s next)
follow (done q)    next = next q

-- What an inspection gives: a way to serve, what it used, and what is left
record Ready (X C : Set) : Set where
  constructor ready
  field
    way       : Way X C
    paid rest : Purse
open Ready public

module Waiting {X C : Set} (plain : Way X C) (look : Purse → Ready X C) where

  wait  : Patience → Stream X → Status → Purse → Then C → Run C
  until : Patience → Stream X → Stream C → Purse → Then C → Run C
  after : Stream X → Status → Purse → Then C → Run C
  begin : Ready X C → Stream X → Status → Then C → Run C
  wait w              (done s)    p m next = next (both p s) m
  wait always         (yield x s) p m next = until always s (plain x p done) m next
  wait (only zero)    (yield x s) p m next = begin (look m) (yield x s) p next
  wait (only (suc k)) (yield x s) p m next = until (only k) s (plain x p done) m next
  until w s (yield c t) m next = yield (answer c) (follow t λ q → after s q m next)
  until w s (done q)    m next = wait w s q m next
  -- An answer was seen. If no success is left, nothing is inspected any more.
  after (done s)    p m next = next (both p s) m
  after (yield x s) p m next = begin (look m) (yield x s) p next
  begin (ready f b m) s p next = yield (inspected b) (follow (each f s p) λ q → next q m)

------------------------------------------------------------------------
-- 1. What a caller sees: the answers of each call, and its status

Seen : Set → Set
Seen C = List (C ⊎ Status)

shown : Run C → Seen C
shown (yield (answer c) s)    = inl c ∷ shown s
shown (yield (inspected _) s) = shown s
shown (yield (over q) s)      = inr q ∷ shown s
shown (done _)                = []

saw : List C → Seen C → Seen C
saw []       l = l
saw (c ∷ cs) l = inl c ∷ saw cs l

private
  saw-++ : (cs ds : List C) (l : Seen C) → saw (cs ++ ds) l ≡ saw cs (saw ds l)
  saw-++ []       ds l = refl
  saw-++ (c ∷ cs) ds l = cong (inl c ∷_) (saw-++ cs ds l)

  both-assoc : (p q r : Status) → both (both p q) r ≡ both p (both q r)
  both-assoc exhausted q r = refl
  both-assoc cut       q r = refl

  shown-follow : (cs : List C) (p s : Status) (next : Status → Run C) → shown (follow (placed (outcome cs s) p done) next) ≡ saw cs (shown (next (both p s)))
  shown-follow []       p s next = refl
  shown-follow (c ∷ cs) p s next = cong (inl c ∷_) (shown-follow cs p s next)

-- Whatever comes next, the call shows these answers and hands on this status.
Shows : (Then C → Run C) → Status → Outcome C → Set
Shows f p o = Σ Purse λ m → ∀ next → shown (f next) ≡ saw (answers o) (shown (next (both p (status o)) m))

module _ (plain : Way X C) (look : Purse → Ready X C) (R : X → Outcome C) (plain-means : (x : X) → Means (plain x) (R x)) where
  open Waiting plain look

  private
    All-ways : List X → Set
    All-ways xs = (m : Purse) → All (λ x → Means (way (look m) x) (R x)) xs

    fewer : (x : X) (xs : List X) → All-ways (x ∷ xs) → All-ways xs
    fewer x xs a m = snd (a m)

  begin-shows : (b : Ready X C) (xs : List X) (s p : Status) → All (λ x → Means (way b x) (R x)) xs → Shows (begin b (encode xs s) p) p (goes R xs s)
  begin-shows (ready f b m) xs s p a = m , λ next → trans (cong (λ t → shown (follow t λ q → next q m)) (each-means f R xs s a p))
    (shown-follow (answers (goes R xs s)) p (status (goes R xs s)) (λ q → next q m))

  after-shows : (xs : List X) (s p : Status) (m : Purse) → All-ways xs → Shows (after (encode xs s) p m) p (goes R xs s)
  after-shows []       s p m a = m , λ next → refl
  after-shows (x ∷ xs) s p m a = begin-shows (look m) (x ∷ xs) s p (a m)

  wait-shows  : (w : Patience) (xs : List X) (s p : Status) (m : Purse) → All-ways xs → Shows (wait w (encode xs s) p m) p (goes R xs s)
  until-shows : (w : Patience) (xs : List X) (s p : Status) (o : Outcome C) (m : Purse) → All-ways xs → Shows (until w (encode xs s) (placed o p done) m) p (join o (goes R xs s))
  wait-shows w              []       s p m a = m , λ next → refl
  wait-shows always         (x ∷ xs) s p m a = subst (λ t → Shows (until always (encode xs s) t m) p (join (R x) (goes R xs s))) (sym (plain-means x p done)) (until-shows always xs s p (R x) m (fewer x xs a))
  wait-shows (only zero)    (x ∷ xs) s p m a = begin-shows (look m) (x ∷ xs) s p (a m)
  wait-shows (only (suc k)) (x ∷ xs) s p m a = subst (λ t → Shows (until (only k) (encode xs s) t m) p (join (R x) (goes R xs s))) (sym (plain-means x p done)) (until-shows (only k) xs s p (R x) m (fewer x xs a))
  until-shows w xs s p (outcome []       q) m a =
    let m′ , e = wait-shows w xs s (both p q) m a
    in m′ , λ next → trans (e next) (cong (λ r → saw (answers (goes R xs s)) (shown (next r m′))) (both-assoc p q _))
  until-shows w xs s p (outcome (c ∷ cs) q) m a =
    let m′ , e = after-shows xs s (both p q) m a
    in m′ , λ next → cong (inl c ∷_) (trans (shown-follow cs p q _) (trans (cong (saw cs) (trans (e next) (cong (λ r → saw (answers (goes R xs s)) (shown (next r m′))) (both-assoc p q _)))) (sym (saw-++ cs (answers (goes R xs s)) _))))

------------------------------------------------------------------------
-- 2. What the inspections cost. Each one is paid from what was left, and keeps to `Fair`.

Paid : (Fair : Purse → Set) → Purse → Run C → Set
Paid Fair m (yield (answer _) s)    = Paid Fair m s
Paid Fair m (yield (inspected b) s) = Fair b × (Σ Purse λ left → (b ⊕ left ≡ m) × Paid Fair left s)
Paid Fair m (yield (over _) s)      = Paid Fair m s
Paid Fair m (done _)                = ⊤

bills : Run C → List Purse
bills (yield (answer _) s)    = bills s
bills (yield (inspected b) s) = b ∷ bills s
bills (yield (over _) s)      = bills s
bills (done _)                = []

paid-within : (Fair : Purse → Set) (m : Purse) (s : Run C) → Paid Fair m s → Within (total (bills s)) m
paid-within Fair m (yield (answer _) s)    a                = paid-within Fair m s a
paid-within Fair m (yield (inspected b) s) (_ , l , e , a) = let r , e′ = paid-within Fair l s a in r , trans (⊕-assoc b (total (bills s)) r) (trans (cong (b ⊕_) e′) e)
paid-within Fair m (yield (over _) s)      a                = paid-within Fair m s a
paid-within Fair m (done _)                a                = m , refl

module _ (Fair : Purse → Set) (plain : Way X C) (look : Purse → Ready X C) (honest : (m : Purse) → Fair (paid (look m)) × (paid (look m) ⊕ rest (look m) ≡ m)) where
  open Waiting plain look

  private
    paid-follow : (t : Stream C) (m : Purse) (next : Status → Run C) → ((q : Status) → Paid Fair m (next q)) → Paid Fair m (follow t next)
    paid-follow (yield c t) m next e = paid-follow t m next e
    paid-follow (done q)    m next e = e q

  -- Whatever comes next, if it's paid from what it gets
  begin-paid : (s : Stream X) (p : Status) (m : Purse) (next : Then C) → ((q : Status) (m : Purse) → Paid Fair m (next q m)) → Paid Fair m (begin (look m) s p next)
  begin-paid s p m next e = fst (honest m) , rest (look m) , snd (honest m) , paid-follow (each (way (look m)) s p) (rest (look m)) _ (λ q → e q (rest (look m)))

  after-paid : (s : Stream X) (p : Status) (m : Purse) (next : Then C) → ((q : Status) (m : Purse) → Paid Fair m (next q m)) → Paid Fair m (after s p m next)
  after-paid (done s)    p m next e = e _ m
  after-paid (yield x s) p m next e = begin-paid (yield x s) p m next e

  wait-paid  : (w : Patience) (s : Stream X) (p : Status) (m : Purse) (next : Then C) → ((q : Status) (m : Purse) → Paid Fair m (next q m)) → Paid Fair m (wait w s p m next)
  until-paid : (w : Patience) (s : Stream X) (t : Stream C) (m : Purse) (next : Then C) → ((q : Status) (m : Purse) → Paid Fair m (next q m)) → Paid Fair m (until w s t m next)
  wait-paid w              (done s)    p m next e = e _ m
  wait-paid always         (yield x s) p m next e = until-paid always s (plain x p done) m next e
  wait-paid (only zero)    (yield x s) p m next e = begin-paid (yield x s) p m next e
  wait-paid (only (suc k)) (yield x s) p m next e = until-paid (only k) s (plain x p done) m next e
  until-paid w s (yield c t) m next e = paid-follow t m _ (λ q → after-paid s q m next e)
  until-paid w s (done q)    m next e = wait-paid w s q m next e

------------------------------------------------------------------------
-- 3. No inspection before the first answer of its call. `seen` says whether there was one.

Calm : (seen : Bool) → Run C → Set
Calm seen  (yield (answer _) s)    = Calm true s
Calm true  (yield (inspected _) s) = Calm true s
Calm false (yield (inspected _) s) = ⊥
Calm seen  (yield (over _) s)      = Calm false s
Calm seen  (done _)                = ⊤

Has : Outcome C → Set
Has (outcome []      _) = ⊥
Has (outcome (_ ∷ _) _) = ⊤

-- The patience lasts till an answer, or till the end. Without a limit it always does.
Lasts : Patience → (X → Outcome C) → List X → Set
Lasts always         R xs       = ⊤
Lasts (only k)       R []       = ⊤
Lasts (only zero)    R (x ∷ xs) = ⊥
Lasts (only (suc k)) R (x ∷ xs) = Has (R x) ⊎ Lasts (only k) R xs

module _ (plain : Way X C) (look : Purse → Ready X C) (R : X → Outcome C) (plain-means : (x : X) → Means (plain x) (R x)) where
  open Waiting plain look

  private
    calm-follow : (t : Stream C) (next : Status → Run C) → ((q : Status) → Calm true (next q)) → Calm true (follow t next)
    calm-follow (yield c t) next e = calm-follow t next e
    calm-follow (done q)    next e = e q

    calm-after : (s : Stream X) (p : Status) (m : Purse) (next : Then C) → ((q : Status) (m : Purse) → Calm true (next q m)) → Calm true (after s p m next)
    calm-after (done s)    p m next e = e _ m
    calm-after (yield x s) p m next e = calm-follow (each (way (look m)) (yield x s) p) _ (λ q → e q (rest (look m)))

  wait-calm  : (w : Patience) (xs : List X) (s p : Status) (m : Purse) (next : Then C) → Lasts w R xs → ((b : Bool) (q : Status) (m : Purse) → Calm b (next q m)) → Calm false (wait w (encode xs s) p m next)
  until-calm : (w : Patience) (xs : List X) (s p : Status) (o : Outcome C) (m : Purse) (next : Then C) → Has o ⊎ Lasts w R xs → ((b : Bool) (q : Status) (m : Purse) → Calm b (next q m))
             → Calm false (until w (encode xs s) (placed o p done) m next)
  wait-calm w              []       s p m next l e = e false _ m
  wait-calm always         (x ∷ xs) s p m next l e = subst (λ t → Calm false (until always (encode xs s) t m next)) (sym (plain-means x p done)) (until-calm always xs s p (R x) m next (inr tt) e)
  wait-calm (only zero)    (x ∷ xs) s p m next () e
  wait-calm (only (suc k)) (x ∷ xs) s p m next l e = subst (λ t → Calm false (until (only k) (encode xs s) t m next)) (sym (plain-means x p done)) (until-calm (only k) xs s p (R x) m next l e)
  until-calm w xs s p (outcome []       q) m next (inl ()) e
  until-calm w xs s p (outcome []       q) m next (inr l) e = wait-calm w xs s (both p q) m next l e
  until-calm w xs s p (outcome (c ∷ cs) q) m next l       e = calm-follow (placed (outcome cs q) p done) _ (λ q → calm-after (encode xs s) q m next (e true))
