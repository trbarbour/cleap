{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA36M, the traces of real searches. Not every list of bits is one: a search that begins with an answer is
-- over, and none is over after 2 transitions. So CA36M.Worst doesn't say yet that a credit is the least for
-- searches. Here it is, for every tree, every first limit, and every number of known transitions.
--
--   `enough`       the credit is enough for the search itself;
--   `worst-open`   if the search isn't over yet, some tree has given the same replies up to here and needs all
--                  of the credit;
--   `worst-ended`  if its end is known, some tree has given the same replies, ends there too, and needs all of it;
--   `least-open`, `least-ended`  so no smaller credit is enough for all trees that fit.
module CA36M.Real where

open import Kics.Base
open import Kics.Bag using (sym ; trans ; cong ; subst)
open import Kics.Runtime using (Tree ; cut ; _≤_ ; ≤-refl)
open import Agda.Builtin.Nat using (_-_)
open import CA11F.Machine using (item ; length)
open import CA11J.Rounds
open import CA19J.Runs using (stepped ; stepped-+ ; quotas ; ≤-trans)
open import CA20J.Checkpoint using (all-of-it)
open import CA20J.Remaining using (Ends ; ends ; Ends-once)
open import CA33M.Lengths using (up-to ; up-from)
open import CA34M.Schedules using (replay)
open import CA35M.Exact using (made ; stops-are)
open import CA35M.Last using (silent)
open import CA35M.Traces
open import CA36M.Partial
open import CA36M.Same
open import CA36M.Worst

private variable
  A : Set

module _ (first : Nat) where

  -- The search after T transitions, what j more of them show, and the credit that the pages need from there
  from : Nat → Tree A → Session A
  from T t = snd (stepped T (by-rounds first t))

  shown : (T j : Nat) → Tree A → Trace
  shown T j t = recorded j (from T t)

  needs : (T : Nat) → List Request → Tree A → Nat
  needs T rs t = replay T (made rs (from T t))

  -- What a client can tell apart in the first n transitions: answers and status after each
  Same-until : Nat → Tree A → Tree A → Set
  Same-until n t t′ = Same-replies n (by-rounds first t) (by-rounds first t′)

  -- What is said of the end is right.
  Ends-at : (T : Nat) → (end : Maybe Nat) → Tree A → Set
  Ends-at T nothing  t = ⊤
  Ends-at T (just e) t = all-of-it first t ≡ T + e

  private
    by-trace : (T j m : Nat) (rs : List Request) (t : Tree A) → quotas rs ≤ m → made rs (from T t) ≡ stops (shown T j t ++ recorded m (snd (stepped j (from T t)))) rs
    by-trace T j m rs t p = trans (stops-are rs (j + m) (from T t) (≤-trans (quotas rs) m (j + m) p (up-from j m))) (cong (λ bs → stops bs rs) (recorded-+ j m (from T t)))

    ends-there : (T e : Nat) (t : Tree A) → all-of-it first t ≡ T + e → Ends e (resumed (from T t))
    ends-there T e t p = fewer-left T e (by-rounds first t) (subst (λ n → Ends n (resumed (by-rounds first t))) p (snd (ends (resumed (by-rounds first t)))))

    as-long : (T j m e : Nat) (t : Tree A) → all-of-it first t ≡ T + e → e ≤ m → length (shown T j t ++ recorded m (snd (stepped j (from T t)))) ≡ e
    as-long T j m e t p q = trans (cong length (sym (recorded-+ j m (from T t)))) (whole-record e (j + m) (from T t) (ends-there T e t p) (≤-trans e m (j + m) q (up-from j m)))

  enough : (T j : Nat) (rs : List Request) (t : Tree A) (end : Maybe Nat) → Ends-at T end t
         → Σ Nat λ c → (reserve T (shown T j t) end rs ≡ just c) × (needs T rs t ≤ c)
  enough T j rs t end p = by (safe-credit T rs (shown T j t) end (shown T j t ++ later end) (goes end p))
    where
    room : Maybe Nat → Nat
    room nothing  = quotas rs
    room (just e) = quotas rs + e
    later : Maybe Nat → Trace
    later end = recorded (room end) (snd (stepped j (from T t)))
    goes : (end : Maybe Nat) → Ends-at T end t → Goes-on (shown T j t) end (shown T j t ++ later end)
    goes nothing  p = later nothing , (refl , tt)
    goes (just e) p = later (just e) , (refl , as-long T j (quotas rs + e) e t p (up-from (quotas rs) e))
    fits-in : (end : Maybe Nat) → quotas rs ≤ room end
    fits-in nothing  = ≤-refl (quotas rs)
    fits-in (just e) = up-to (quotas rs) e
    by : _ → Σ Nat λ c → (reserve T (shown T j t) end rs ≡ just c) × (needs T rs t ≤ c)
    by (c , (i , q)) = c , (i , subst (λ ns → replay T ns ≤ c) (sym (by-trace T j (room end) rs t (fits-in end))) q)

  private
    a-tree : (t : Tree A) (s : Session A) → Same-places (by-rounds first t) s → Σ (Tree A) λ t′ → s ≡ by-rounds first t′
    a-tree t (session (item _ _ t′ ∷ []) [])     ((refl , (refl , _)) , _) = t′ , refl
    a-tree t (session (item _ _ _ ∷ _ ∷ _) _)    ((_ , (_ , ())) , _)
    a-tree t (session (item _ _ _ ∷ []) (_ ∷ _)) (_ , ())
    a-tree t (session [] _)                      (() , _)

    later-same : (T j : Nat) (s s′ : Session A) → Same-replies (T + j) s s′ → Same-replies j (snd (stepped T s)) (snd (stepped T s′))
    later-same zero    j s s′ r             = r
    later-same (suc T) j s s′ (_ , (_ , r)) = subst (λ a → Same-replies j (snd a) (snd (stepped (suc T) s′))) (sym (stepped-+ 1 T s))
      (subst (λ a → Same-replies j (snd (stepped T (next s))) (snd a)) (sym (stepped-+ 1 T s′)) (later-same T j (next s) (next s′) r))

    shown-same : (T j : Nat) (t t′ : Tree A) → Same-until (T + j) t t′ → shown T j t′ ≡ shown T j t
    shown-same T j t t′ r = sym (same-record j (from T t) (from T t′) (later-same T j (by-rounds first t) (by-rounds first t′) r))

    -- What comes after T and j transitions comes after T + j.
    together : (T j : Nat) (t : Tree A) → snd (stepped (T + j) (by-rounds first t)) ≡ snd (stepped j (from T t))
    together T j t = cong snd (stepped-+ T j (by-rounds first t))

  worst-open : (T j : Nat) (rs : List Request) (t : Tree A) → state-of (from (T + j) t) ≡ cut
             → Σ (Tree A) λ t′ → Same-until (T + j) t t′ × (needs T rs t′ ≡ replay-known T (known (shown T j t) nothing) rs)
  worst-open {A} T j rs t c = by (long (T + j) (by-rounds first t) c (quotas rs))
    where
    N = quotas rs
    by : (Σ (Session A) λ s′ → Same-places (by-rounds first t) s′ × (Same-replies (T + j) (by-rounds first t) s′ × (recorded N (snd (stepped (T + j) s′)) ≡ silent N)))
       → Σ (Tree A) λ t′ → Same-until (T + j) t t′ × (needs T rs t′ ≡ replay-known T (known (shown T j t) nothing) rs)
    by (s′ , (p , (r , q))) = on (a-tree t s′ p)
      where
      on : _ → Σ (Tree A) λ t′ → Same-until (T + j) t t′ × (needs T rs t′ ≡ replay-known T (known (shown T j t) nothing) rs)
      on (t′ , i) = t′ , (r′ , cong (replay T) (trans (by-trace T j N rs t′ (≤-refl N)) (trans (cong (λ bs → stops bs rs) same-bits)
          (sym (trans (no-end rs (shown T j t) N (≤-refl N)) (is-filled rs (shown T j t) N))))))
        where
        r′ = subst (Same-replies (T + j) (by-rounds first t)) i r
        same-bits : shown T j t′ ++ recorded N (snd (stepped j (from T t′))) ≡ filled (shown T j t) N
        same-bits = trans (cong (_++ recorded N (snd (stepped j (from T t′)))) (shown-same T j t t′ r′))
          (cong (shown T j t ++_) (trans (cong (recorded N) (sym (together T j t′))) (subst (λ s → recorded N (snd (stepped (T + j) s)) ≡ silent N) i q)))

  worst-ended : (T j e : Nat) (rs : List Request) (t : Tree A) → all-of-it first t ≡ T + e
              → Σ (Tree A) λ t′ → Same-until (T + j) t t′ × ((all-of-it first t′ ≡ T + e) × (reserve T (shown T j t) (just e) rs ≡ just (needs T rs t′)))
  worst-ended {A} T j e rs t p = by (quiet (T + j) (by-rounds first t))
    where
    m = quotas rs + e
    N = all-of-it first t
    left-over = recorded m (snd (stepped (T + j) (by-rounds first t)))
    a = length left-over
    by : (Σ (Session A) λ s′ → Same-places (by-rounds first t) s′ × (Same-replies (T + j) (by-rounds first t) s′
          × (((N : Nat) → Ends N (resumed (by-rounds first t)) → Ends N (resumed s′)) × ((m : Nat) → recorded m (snd (stepped (T + j) s′)) ≡ silent (length (recorded m (snd (stepped (T + j) (by-rounds first t)))))))))
       → Σ (Tree A) λ t′ → Same-until (T + j) t t′ × ((all-of-it first t′ ≡ T + e) × (reserve T (shown T j t) (just e) rs ≡ just (needs T rs t′)))
    by (s′ , (o , (r , (E , q)))) = on (a-tree t s′ o)
      where
      on : _ → Σ (Tree A) λ t′ → Same-until (T + j) t t′ × ((all-of-it first t′ ≡ T + e) × (reserve T (shown T j t) (just e) rs ≡ just (needs T rs t′)))
      on (t′ , i) = t′ , (r′ , (trans end-same p , trans (cong (planned-by T rs) (fits e (shown T j t) (subst (length (shown T j t) ≤_) sum (up-to (length (shown T j t)) a))))
          (cong just (trans (cong (λ a → replay-known T (known (shown T j t) (just a)) rs) (trans (cong (_- length (shown T j t)) (sym sum)) (minus-front (length (shown T j t)) a)))
            (cong (replay T) (trans (is-filled rs (shown T j t) a) (sym (trans (by-trace T j m rs t′ (up-to (quotas rs) e)) (cong (λ bs → stops bs rs) same-bits)))))))))
        where
        r′ = subst (Same-replies (T + j) (by-rounds first t)) i r
        end-same : all-of-it first t′ ≡ N
        end-same = Ends-once (all-of-it first t′) N (resumed (by-rounds first t′)) (snd (ends (resumed (by-rounds first t′)))) (subst (λ s → Ends N (resumed s)) i (E N (snd (ends (resumed (by-rounds first t))))))
        sum : length (shown T j t) + a ≡ e
        sum = trans (cong (λ s → length (shown T j t) + length (recorded m s)) (together T j t))
          (trans (sym (length-++ (shown T j t) (recorded m (snd (stepped j (from T t)))))) (as-long T j m e t p (up-from (quotas rs) e)))
        same-bits : shown T j t′ ++ recorded m (snd (stepped j (from T t′))) ≡ filled (shown T j t) a
        same-bits = trans (cong (_++ recorded m (snd (stepped j (from T t′)))) (shown-same T j t t′ r′))
          (cong (shown T j t ++_) (trans (cong (recorded m) (sym (together T j t′))) (subst (λ s → recorded m (snd (stepped (T + j) s)) ≡ silent a) i (q m))))

  -- Whoever chooses one number for all trees that fit what is known
  least-open : (T j : Nat) (rs : List Request) (t : Tree A) → state-of (from (T + j) t) ≡ cut
             → (d : Nat) → ((t′ : Tree A) → Same-until (T + j) t t′ → needs T rs t′ ≤ d) → replay-known T (known (shown T j t) nothing) rs ≤ d
  least-open T j rs t c d all = by (worst-open T j rs t c)
    where
    by : _ → replay-known T (known (shown T j t) nothing) rs ≤ d
    by (t′ , (r , e)) = subst (_≤ d) e (all t′ r)

  least-ended : (T j e : Nat) (rs : List Request) (t : Tree A) → all-of-it first t ≡ T + e
              → (d : Nat) → ((t′ : Tree A) → Same-until (T + j) t t′ → all-of-it first t′ ≡ T + e → needs T rs t′ ≤ d)
              → Σ Nat λ c → (reserve T (shown T j t) (just e) rs ≡ just c) × (c ≤ d)
  least-ended {A} T j e rs t p d all = by (worst-ended T j e rs t p)
    where
    by : (Σ (Tree A) λ t′ → Same-until (T + j) t t′ × ((all-of-it first t′ ≡ T + e) × (reserve T (shown T j t) (just e) rs ≡ just (needs T rs t′)))) → Σ Nat λ c → (reserve T (shown T j t) (just e) rs ≡ just c) × (c ≤ d)
    by (t′ , (r , (f , i))) = needs T rs t′ , (i , all t′ r f)
