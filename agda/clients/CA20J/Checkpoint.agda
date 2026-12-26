{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA20J, the least that a client must keep to go on exactly, for a fixed tree and
-- first limit. CA19J keeps two numbers: the answers delivered and the transitions spent.
-- The second one is enough (`restored`), since T transitions give at most T answers. A
-- request for T answers within T transitions can't stop before the last of them.
--
-- And it can't be left out (`needed`): whatever a client keeps, if later replies are
-- determined by it, then so is the number of transitions. The statuses of later replies
-- alone show how much is left, and that differs after different numbers.
--
-- The numbers of real histories are those up to `all-of-it`, each with one session
-- (`real`, `at-most-all`). So `resume` can refuse any other number.
module CA20J.Checkpoint where

open import Kics.Base
open import Kics.Bag using (sym; trans; cong; subst)
open import Kics.Runtime
open import CA11F.Machine using (Item; item; length)
open import CA14G.Machine using (Waiting; module Keep)
open import CA14G.Demand using (ticks; ask-is; used; within; after; ending)
open import CA11J.Rounds
open import CA11J.RoundsCertified using (more-is)
open import CA19J.Runs
open import CA20J.Remaining
open Keep using (Search; search′; state; latest; now′; tick; ask; advanceC)

private variable
  A : Set

------------------------------------------------------------------------
-- At most one answer for each transition

private
  found : Search A → Nat
  found s = length (latest (now′ s))

  up : (a : Nat) → a ≤ suc a
  up a = ≤-suc a a (≤-refl a)

  as-many : (d : Maybe Bool) (vs : List A) (ws : List (Waiting A)) (n : Nat) (δ : Decisions) (i : ID) (l r : Tree A) (k : List (Item A))
          → length (latest (advanceC d vs ws n δ i l r k)) ≡ length vs
  as-many (just false) vs ws n       δ i l r k = refl
  as-many (just true)  vs ws n       δ i l r k = refl
  as-many nothing      vs ws zero    δ i l r k = refl
  as-many nothing      vs ws (suc n) δ i l r k = refl

  tick-adds : (s : Search A) → found (tick by-one s) ≤ suc (found s)
  tick-adds (search′ g (state vs [] []))                            = up (length vs)
  tick-adds (search′ g (state vs [] (_ ∷ _)))                       = up (length vs)
  tick-adds (search′ g (state vs (item n δ (ret v) ∷ k) ws))        = ≤-refl (length vs)
  tick-adds (search′ g (state vs (item n δ (choice i l r) ∷ k) ws)) = subst (_≤ suc (length vs)) (sym (as-many (decided i δ) vs ws n δ i l r k)) (up (length vs))
  tick-adds (search′ g (state vs (item n δ fail ∷ k) ws))           = up (length vs)

  ticks-add : (T : Nat) (s : Search A) → found (ticks by-one T s) ≤ T + found s
  ticks-add zero    s = ≤-refl (found s)
  ticks-add (suc T) s = ≤-trans (found (ticks by-one T (tick by-one s))) (T + found (tick by-one s)) (suc (T + found s)) (ticks-add T (tick by-one s))
    (subst (T + found (tick by-one s) ≤_) (+-suc T (found s)) (≤-both T T (found (tick by-one s)) (suc (found s)) (≤-refl T) (tick-adds s)))

-- Whoever asks for at least as many answers as transitions gets exactly these transitions.
to-the-last : (T k : Nat) (x : Session A) → T ≤ k → more (k answers-within T) x ≡ stepped T x
to-the-last T k x p = trans (more-is k T x) (cong paused (by (ending a)))
  where
  a = ask-is by-one k T (resumed x)
  by : (found (ask by-one k T (resumed x)) ≡ k + 0) ⊎ (ask by-one k T (resumed x) ≡ ticks by-one T (resumed x)) → ask by-one k T (resumed x) ≡ ticks by-one T (resumed x)
  by (inr e) = e
  by (inl e) = trans (after a) (cong (λ T → ticks by-one T (resumed x)) (≤-antisym (used a) T (within a) (≤-trans T k (used a) p k-used)))
    where
    k-used : k ≤ used a
    k-used = subst (_≤ used a) (trans (cong found (sym (after a))) (trans e (+-zero k)))
      (subst (found (ticks by-one (used a) (resumed x)) ≤_) (+-zero (used a)) (ticks-add (used a) (resumed x)))

------------------------------------------------------------------------
-- The checkpoint: one number, for a tree and a first limit

-- Both are indices of the type. Neither can be read off from the number.
record Checkpoint {A : Set} (first : Nat) (t : Tree A) : Set where
  constructor having-spent
  field
    transitions : Nat
open Checkpoint public

-- Everything up to the checkpoint, by one public request.
replay-all : {first : Nat} {t : Tree A} → Checkpoint first t → List A × Session A
replay-all {first = first} {t = t} (having-spent T) = more (T answers-within T) (by-rounds first t)

module _ (first : Nat) (t : Tree A) where

  private
    x₀ = by-rounds first t

  checkpoint : List Request → Checkpoint first t
  checkpoint rs = having-spent (spent rs x₀)

  -- It is enough: the answers that were delivered, and the session.
  restored : (rs : List Request) → replay-all (checkpoint rs) ≡ serve rs x₀
  restored rs = trans (to-the-last (spent rs x₀) (spent rs x₀) x₀ (≤-refl (spent rs x₀))) (sym (serve-is rs x₀))

  goes-on : (rs qs : List Request) → serve qs (snd (replay-all (checkpoint rs))) ≡ serve qs (snd (serve rs x₀))
  goes-on rs qs = cong (λ r → serve qs (snd r)) (restored rs)

  -- With one answer more, as CA19J asks with its own count.
  one-more : (rs : List Request) → more (suc (spent rs x₀) answers-within spent rs x₀) x₀ ≡ serve rs x₀
  one-more rs = trans (to-the-last (spent rs x₀) (suc (spent rs x₀)) x₀ (up (spent rs x₀))) (sym (serve-is rs x₀))

  -- The number of answers follows from it, and is no larger.
  delivered : (rs : List Request) → length (fst (serve rs x₀)) ≤ spent rs x₀
  delivered rs = subst (λ r → length (fst r) ≤ spent rs x₀) (restored rs) (at-most (spent rs x₀) (spent rs x₀) x₀)

------------------------------------------------------------------------
-- It is needed

-- What a client asks to see how much is left. It gets answers and a status, as with any request.
probe : Nat → List Request
probe q = (q answers-within q) ∷ []

private
  probed : (q : Nat) (x : Session A) → state-of (snd (serve (probe q) x)) ≡ status-of (ticks by-one q (resumed x))
  probed q x = cong (λ r → state-of (snd r)) (to-the-last q q x (≤-refl q))

  +-cancel : (a b n : Nat) → a + n ≡ b + n → a ≡ b
  +-cancel a b zero    e = trans (sym (+-zero a)) (trans e (+-zero b))
  +-cancel a b (suc n) e = +-cancel a b n (cong less (trans (sym (+-suc a n)) (trans e (+-suc b n))))
    where
    less : Nat → Nat
    less zero    = zero
    less (suc m) = m

-- Two sessions whose later statuses agree have as much left as one another.
as-much-left : (x y : Session A) → ((q : Nat) → state-of (snd (serve (probe q) x)) ≡ state-of (snd (serve (probe q) y)))
             → (n m : Nat) → Left n x → Left m y → n ≡ m
as-much-left x y same n m e f = ≤-antisym n m
  (by-then n m (resumed x) e (trans (sym (probed m x)) (trans (same m) (trans (probed m y) (over-by m m (resumed y) f (≤-refl m))))))
  (by-then m n (resumed y) f (trans (sym (probed n y)) (trans (sym (same n)) (trans (probed n x) (over-by n n (resumed x) e (≤-refl n))))))

module _ (first : Nat) (t : Tree A) where

  private
    x₀ = by-rounds first t

  -- The transitions of the whole search.
  all-of-it : Nat
  all-of-it = fst (ends (resumed x₀))

  same-spent : (rs rs′ : List Request) → ((q : Nat) → state-of (snd (serve (probe q) (snd (serve rs x₀)))) ≡ state-of (snd (serve (probe q) (snd (serve rs′ x₀)))))
             → spent rs x₀ ≡ spent rs′ x₀
  same-spent rs rs′ same = +-cancel (spent rs x₀) (spent rs′ x₀) n (trans (Ends-once _ _ (resumed x₀) (serve-ends rs n x₀ e) (serve-ends rs′ m x₀ f)) (cong (spent rs′ x₀ +_) (sym n-is-m)))
    where
    n = fst (ends (resumed (snd (serve rs x₀))))
    e = snd (ends (resumed (snd (serve rs x₀))))
    m = fst (ends (resumed (snd (serve rs′ x₀))))
    f = snd (ends (resumed (snd (serve rs′ x₀))))
    n-is-m : n ≡ m
    n-is-m = as-much-left (snd (serve rs x₀)) (snd (serve rs′ x₀)) same n m e f

  -- Whatever is kept, in any type. If the statuses of later replies can be told from it,
  -- two histories that keep the same have spent the same.
  needed : {C : Set} (keep : List Request → C) (tell : C → List Request → Status)
         → ((rs qs : List Request) → tell (keep rs) qs ≡ state-of (snd (serve qs (snd (serve rs x₀)))))
         → (rs rs′ : List Request) → keep rs ≡ keep rs′ → checkpoint first t rs ≡ checkpoint first t rs′
  needed keep tell right rs rs′ e = cong having-spent (same-spent rs rs′ λ q → trans (sym (right rs (probe q))) (trans (cong (λ c → tell c (probe q)) e) (right rs′ (probe q))))

  ----------------------------------------------------------------------
  -- Which numbers are checkpoints

  private
    accounted : (rs : List Request) → Σ Nat λ n → (all-of-it ≡ spent rs x₀ + n) × Left n (snd (serve rs x₀))
    accounted rs = let n , e = ends (resumed (snd (serve rs x₀))) in n , (Ends-once _ _ (resumed x₀) (snd (ends (resumed x₀))) (serve-ends rs n x₀ e) , e)

  at-most-all : (rs : List Request) → spent rs x₀ ≤ all-of-it
  at-most-all rs = let n , e , _ = accounted rs in subst (spent rs x₀ ≤_) (sym e) (subst (_≤ spent rs x₀ + n) (+-zero (spent rs x₀)) (≤-both (spent rs x₀) (spent rs x₀) 0 n (≤-refl (spent rs x₀)) tt))

  -- Each number up to that is one, and its replay spends just that.
  real : (T : Nat) → T ≤ all-of-it → spent (probe T) x₀ ≡ T
  real T p = +-cancel (spent (probe T) x₀) T d (trans (sym whole) all-is)
    where
    d = fst (remaining T all-of-it p)
    all-is : all-of-it ≡ T + d
    all-is = snd (remaining T all-of-it p)
    n = fst (accounted (probe T))
    d-left : (q : Nat) → status-of (ticks by-one q (resumed (snd (serve (probe T) x₀)))) ≡ status-of (ticks by-one q (ticks by-one T (resumed x₀)))
    d-left q = trans (cong (λ r → status-of (ticks by-one q (resumed (snd r)))) (to-the-last T T x₀ (≤-refl T)))
      (trans (cong (λ r → state-of (snd r)) (sym (stepped-+ T q x₀))) (cong status-of (ticks-+ T q (resumed x₀))))
    rest : Ends d (ticks by-one T (resumed x₀))
    rest = Ends-after T d (resumed x₀) (subst (λ m → Ends m (resumed x₀)) all-is (snd (ends (resumed x₀))))
    n-is-d : n ≡ d
    n-is-d = ≤-antisym n d
      (by-then n d (resumed (snd (serve (probe T) x₀))) (snd (snd (accounted (probe T)))) (trans (d-left d) (over-by d d (ticks by-one T (resumed x₀)) rest (≤-refl d))))
      (by-then d n (ticks by-one T (resumed x₀)) rest (trans (sym (d-left n)) (over-by n n (resumed (snd (serve (probe T) x₀))) (snd (snd (accounted (probe T)))) (≤-refl n))))
    whole : all-of-it ≡ spent (probe T) x₀ + d
    whole = trans (fst (snd (accounted (probe T)))) (cong (spent (probe T) x₀ +_) n-is-d)

------------------------------------------------------------------------
-- Going on from a number that may be anything

private
  -- The last transition is made apart, and only if something is left for it.
  last-one : List A × Session A → Maybe (List A × Session A)
  last-by : Status → List A → Session A → Maybe (List A × Session A)
  last-one (vs , y) = last-by (state-of y) vs y
  last-by exhausted vs y = nothing
  last-by cut       vs y = joined (more (1 answers-within 1) y)
    where
    joined : List _ × Session _ → Maybe (List _ × Session _)
    joined (ws , z) = just ((vs ++ ws) , z)

resume : {first : Nat} {t : Tree A} → Checkpoint first t → Maybe (List A × Session A)
resume {first = first} {t = t} (having-spent zero)    = just ([] , by-rounds first t)
resume {first = first} {t = t} (having-spent (suc T)) = last-one (more (T answers-within T) (by-rounds first t))

module _ (first : Nat) (t : Tree A) where

  private
    x₀ = by-rounds first t
    over = snd (ends (resumed x₀))

    before-last : (T : Nat) → state-of (snd (more (T answers-within T) x₀)) ≡ status-of (ticks by-one T (resumed x₀))
    before-last T = cong (λ r → state-of (snd r)) (to-the-last T T x₀ (≤-refl T))

    at-cut : (r : List A × Session A) → state-of (snd r) ≡ cut → last-one r ≡ just ((fst r ++ fst (more (1 answers-within 1) (snd r))) , snd (more (1 answers-within 1) (snd r)))
    at-cut (vs , y) c = cong (λ st → last-by st vs y) c

    at-end : (r : List A × Session A) → state-of (snd r) ≡ exhausted → last-one r ≡ nothing
    at-end (vs , y) e = cong (λ st → last-by st vs y) e

  -- Of a real number it gives what the replay gives.
  resumed-real : (T : Nat) → T ≤ all-of-it first t → resume {first = first} {t = t} (having-spent T) ≡ just (replay-all {first = first} {t = t} (having-spent T))
  resumed-real zero    p = cong just (sym (to-the-last 0 0 x₀ tt))
  resumed-real (suc T) p = trans (at-cut r (not-over (state-of (snd r)) refl)) (cong just (sym (trans (to-the-last (suc T) (suc T) x₀ (≤-refl T)) (trans (cong (λ m → stepped m x₀) one-later) (trans (stepped-+ T 1 x₀) split)))))
    where
    r = more (T answers-within T) x₀
    one-later : suc T ≡ T + 1
    one-later = sym (trans (+-suc T 0) (cong suc (+-zero T)))
    not-over : (st : Status) → state-of (snd r) ≡ st → state-of (snd r) ≡ cut
    not-over cut       e = e
    not-over exhausted e = ⊥-elim (one-too-many T (≤-trans (suc T) (all-of-it first t) T p (by-then (all-of-it first t) T (resumed x₀) over (trans (sym (before-last T)) e))))
    split : ((fst (stepped T x₀) ++ fst (stepped 1 (snd (stepped T x₀)))) , snd (stepped 1 (snd (stepped T x₀)))) ≡ ((fst r ++ fst (more (1 answers-within 1) (snd r))) , snd (more (1 answers-within 1) (snd r)))
    split = trans (cong (λ m → (fst m ++ fst (stepped 1 (snd m))) , snd (stepped 1 (snd m))) (sym (to-the-last T T x₀ (≤-refl T))))
      (cong (λ m → (fst r ++ fst m) , snd m) (sym (to-the-last 1 1 (snd r) tt)))

  -- So of a history's number it gives what was served.
  resumed-history : (rs : List Request) → resume (checkpoint first t rs) ≡ just (serve rs x₀)
  resumed-history rs = trans (resumed-real (spent rs x₀) (at-most-all first t rs)) (cong just (restored first t rs))

  -- Any other number is refused, and no history has it.
  refused-other : (T : Nat) → suc (all-of-it first t) ≤ T → (resume {first = first} {t = t} (having-spent T) ≡ nothing) × ((rs : List Request) → spent rs x₀ ≡ T → ⊥)
  refused-other (suc T) p = at-end (more (T answers-within T) x₀) (trans (before-last T) (over-by (all-of-it first t) T (resumed x₀) over p)) ,
    λ rs e → one-too-many (all-of-it first t) (≤-trans (suc (all-of-it first t)) (suc T) (all-of-it first t) p (subst (_≤ all-of-it first t) e (at-most-all first t rs)))
