{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA23A, what discarding changes and what it costs, for every tree, first limit,
-- policy, store and list of requests. N are the transitions of the whole search.
--
--   `same-pages`   nothing changes in the answers, numbers and statuses: they are those of
--                  one search on the list that never stopped;
--   `extra`        the transitions made again are the sum of the numbers at which a session
--                  was built anew (`rebuilds`), and no store is in that sum;
--   `quadratic`    n pages of one transition, with a discard after each: n * (n - 1) / 2 of
--                  them. There is such a search for every n (`path-long`);
--   `linear`       if each of these numbers is at least twice the one before, all replays
--                  together are at most twice the number of the last page;
--   `geometric-linear`   the geometric policy always meets that condition.
module CA23A.Exact where

open import Kics.Base
open import Kics.Bag using (sym; trans; cong; subst)
open import Kics.Runtime
open import Agda.Builtin.Nat using (_-_; _<_; _*_)
open import CA11F.Machine using (Item; item)
open import CA11J.Rounds
open import CA11J.RoundsStores hiding (serve-on)
open import CA11J.RoundsStoresCertified using (Alike; opened-alike-in; more-alike; serve-alike; state-alike)
open import CA14G.Demand using (ticks; asked; ask-is; used)
open import CA14G.Machine using (Waiting; module Keep)
open import CA19J.Runs
open import CA20J.Checkpoint using (all-of-it; at-most-all; real)
open import CA20J.Remaining using (ends; over-by; by-then; status-of)
open import CA21A.Counting
open import CA21A.Exact using (same-reply-in; same-replies-in; same-numbers; adds-up-in)
open import CA21B.Exact using (spent-++)
open import CA23A.Paging
open Keep using (Search; search′; state; tick)

private variable
  A S : Set

private
  assoc : (a b c : Nat) → (a + b) + c ≡ a + (b + c)
  assoc zero    b c = refl
  assoc (suc a) b c = cong suc (assoc a b c)

  comm : (a b : Nat) → a + b ≡ b + a
  comm zero    b = sym (+-zero b)
  comm (suc a) b = trans (cong suc (comm a b)) (sym (+-suc b a))

  minus : (m : Nat) {n k : Nat} → m + n ≡ m + k → n ≡ k
  minus zero    e = e
  minus (suc m) e = minus m (cong (_- 1) e)

  up-to : (a n : Nat) → a ≤ a + n
  up-to a n = subst (_≤ a + n) (+-zero a) (≤-both a a 0 n (≤-refl a) tt)

  not-both : exhausted ≡ cut → ⊥
  not-both ()

sum : List Nat → Nat
sum []       = 0
sum (n ∷ ns) = n + sum ns

------------------------------------------------------------------------
-- One search that never stopped, and what discarding costs. No store is in these two.

Read : Set → Set
Read A = (List A × Nat) × Status

reading : List Request → (T : Nat) → Session A → List (Read A)
reading []       T y = []
reading (r ∷ rs) T y = ((fst (more r y) , T + used-by r y) , state-of (snd (more r y))) ∷ reading rs (T + used-by r y) (snd (more r y))

-- The number at the end.
ending-at : List Request → (T : Nat) → Session A → Nat
ending-at []       T y = T
ending-at (r ∷ rs) T y = ending-at rs (T + used-by r y) (snd (more r y))

is-discard : After → Bool
is-discard keep        = false
is-discard (discard _) = true

is-away : Kept A → Bool
is-away (held _ _) = false
is-away (away _)   = true

if-away : Bool → Nat → List Nat → List Nat
if-away true  T ns = T ∷ ns
if-away false T ns = ns

-- The numbers at which a session is built anew: at a request that finds it discarded.
module _ (P : Policy) where

  rebuilds : State P → Bool → List Request → (T : Nat) → Session A → List Nat
  rebuilds p b []       T y = []
  rebuilds p b (r ∷ rs) T y = if-away b T (rebuilds (snd (decide P p (T + used-by r y))) (is-discard (fst (decide P p (T + used-by r y)))) rs (T + used-by r y) (snd (more r y)))

-- The client's own account.
without-cost : Page A → Read A
without-cost (page vs T st _) = (vs , T) , st

cost-of : Page A → Nat
cost-of (page _ _ _ m) = m

all-read : List (Page A) → List (Read A)
all-read []       = []
all-read (q ∷ qs) = without-cost q ∷ all-read qs

made-again : List (Page A) → Nat
made-again []       = 0
made-again (q ∷ qs) = cost-of q + made-again qs

------------------------------------------------------------------------
-- Sessions and their numbers

module _ (first : Nat) (t : Tree A) where

  private
    x₀ = by-rounds first t
    N  = all-of-it first t

    begin : (h : Keeping) → SessionIn h A
    begin h = by-rounds-in h first t

    after-spent : (rs : List Request) → snd (serve rs x₀) ≡ snd (stepped (spent rs x₀) x₀)
    after-spent rs = cong snd (serve-is rs x₀)

  -- What the list has left after d transitions.
  left-after : Nat → Session A
  left-after d = snd (stepped d x₀)

  -- Some requests lead there, on the store h.
  data At (h : Keeping) (d : Nat) : SessionIn h A → Set where
    after-requests : (rs : List Request) → spent rs x₀ ≡ d → At h d (left-in (serve-counted-in h rs (begin h)))

  at-start : (h : Keeping) → At h 0 (begin h)
  at-start h = after-requests [] refl

  within-all : {h : Keeping} {d : Nat} {x : SessionIn h A} → At h d x → d ≤ N
  within-all (after-requests rs refl) = at-most-all first t rs

  private
    lefts : {h : Keeping} (a : ReplyIn h A) → left-in a ≡ snd (uncounted-in a)
    lefts (reply-in _ _ _) = refl
    firsts : {h : Keeping} (a : ReplyIn h A) → answers-in a ≡ fst (uncounted-in a)
    firsts (reply-in _ _ _) = refl

    alike-at : {h : Keeping} {d : Nat} {x : SessionIn h A} → At h d x → Alike h x (left-after d)
    alike-at {h} (after-requests rs refl) = subst (Alike h (left-in (serve-counted-in h rs (begin h)))) (after-spent rs)
      (subst (λ y → Alike h y (snd (serve rs x₀))) (sym (trans (lefts (serve-counted-in h rs (begin h))) (cong snd (same-replies-in h rs (begin h)))))
        (snd (serve-alike h rs _ _ (opened-alike-in h first t))))

    one-more : (h : Keeping) (r : Request) (qs : List Request) (y : SessionIn h A)
             → left-in (serve-counted-in h (qs ++ r ∷ []) y) ≡ left-in (more-counted-in h r (left-in (serve-counted-in h qs y)))
    one-more h r []       y = by (more-counted-in h r y)
      where
      by : (a : ReplyIn h A) → left-in (serve-counted-in-on h [] a) ≡ left-in a
      by (reply-in _ _ _) = refl
    one-more h r (q ∷ qs) y = by (more-counted-in h q y)
      where
      through : (vs : List A) (n : Nat) (a : ReplyIn h A) → left-in (together-in vs n a) ≡ left-in a
      through vs n (reply-in _ _ _) = refl
      by : (a : ReplyIn h A) → left-in (serve-counted-in-on h (qs ++ r ∷ []) a) ≡ left-in (more-counted-in h r (left-in (serve-counted-in-on h qs a)))
      by (reply-in vs z n) = trans (through vs n (serve-counted-in h (qs ++ r ∷ []) z))
        (trans (one-more h r qs z) (cong (λ z → left-in (more-counted-in h r z)) (sym (through vs n (serve-counted-in h qs z)))))

  -- One counted request: the page, the number and the status of the list, and a session
  -- after so many transitions more.
  record Turn (h : Keeping) (d : Nat) (r : Request) (a : ReplyIn h A) : Set where
    field
      its-page   : answers-in a ≡ fst (more r (left-after d))
      its-number : transitions-in a ≡ used-by r (left-after d)
      its-status : state-in h (left-in a) ≡ state-of (snd (more r (left-after d)))
      goes-to    : At h (d + used-by r (left-after d)) (left-in a)
  open Turn public

  turn : {h : Keeping} {d : Nat} {x : SessionIn h A} (r : Request) → At h d x → Turn h d r (more-counted-in h r x)
  turn {h} r a@(after-requests rs refl) = record
    { its-page = trans (firsts reply) (trans (cong fst (same-reply-in h r x)) (fst both-alike))
    ; its-number = number
    ; its-status = trans (cong (state-in h) (trans (lefts reply) (cong snd (same-reply-in h r x)))) (state-alike h _ _ (snd both-alike))
    ; goes-to = subst (At h (spent rs x₀ + used-by r y)) (one-more h r rs (begin h)) (after-requests (rs ++ r ∷ []) spends)
    }
    where
    x = left-in (serve-counted-in h rs (begin h))
    y = left-after (spent rs x₀)
    reply = more-counted-in h r x
    both-alike = more-alike h r x y (alike-at a)
    spends : spent (rs ++ r ∷ []) x₀ ≡ spent rs x₀ + used-by r y
    spends = trans (spent-++ rs (r ∷ []) x₀) (cong (spent rs x₀ +_) (trans (+-zero (used-by r (snd (serve rs x₀)))) (cong (used-by r) (after-spent rs))))
    alone : (a : ReplyIn h A) → transitions-in (serve-counted-in-on h [] a) ≡ transitions-in a
    alone (reply-in _ _ n) = +-zero n
    number : transitions-in reply ≡ used-by r y
    number = minus (spent rs x₀) (trans (trans (cong (_+ transitions-in reply) (sym (same-numbers first t h rs)))
      (trans (cong (transitions-in (serve-counted-in h rs (begin h)) +_) (sym (alone reply))) (trans (sym (adds-up-in h rs (r ∷ []) (begin h))) (same-numbers first t h (rs ++ r ∷ []))))) spends)

  left-later : (d : Nat) (r : Request) → left-after (d + used-by r (left-after d)) ≡ snd (more r (left-after d))
  left-later d r = trans (cong snd (stepped-+ d (used-by r (left-after d)) x₀)) (sym (cong snd (more-is-stepped r (left-after d))))

  -- The replay of a number that the search has makes just so many transitions.
  whole-again : (T : Nat) → T ≤ N → used-by (whole T) x₀ ≡ T
  whole-again T p = trans (sym (+-zero (used-by (whole T) x₀))) (real first t T p)

  -- Fewer than all: the client isn't told that the search is over.
  still-cut : (d : Nat) → suc d ≤ N → state-of (left-after d) ≡ cut
  still-cut d p = by (state-of (left-after d)) refl
    where
    by : (st : Status) → state-of (left-after d) ≡ st → st ≡ cut
    by cut       e = refl
    by exhausted e = ⊥-elim (one-too-many d (≤-trans (suc d) N d p (by-then N d (resumed x₀) (snd (ends (resumed x₀))) e)))

  over-later : (d : Nat) → N ≤ d → state-of (left-after d) ≡ exhausted
  over-later d = over-by N d (resumed x₀) (snd (ends (resumed x₀)))

------------------------------------------------------------------------
-- The pages, and the account

module _ (build : S → Tree A) (first : Nat) (s : S) (P : Policy) where

  private
    t  = build s
    x₀ = by-rounds first t
    N  = all-of-it first t
    go = pages build first s P

  -- What is held belongs to the number, and a number that is kept is one of the search.
  Belongs : Nat → Kept A → Set
  Belongs T (held h x) = At first t h T x
  Belongs T (away h)   = T ≤ N

  private
    -- One page whose replay cost m. What is claimed of the rest is given.
    Claim : State P → (T m : Nat) → Bool → List Request → List (Page A) → Set
    Claim p T m b rs qs = (all-read qs ≡ reading rs T (left-after first t T)) × (made-again qs ≡ m + sum (rebuilds P p b rs T (left-after first t T)))

    on-pages : {p : State P} {T : Nat} {k : Kept A} → Belongs T k → (rs : List Request) → Claim p T 0 (is-away k) rs (go p T k rs)
    on-turned : {h : Keeping} (p : State P) (T m : Nat) (r : Request) (rs : List Request) (a : ReplyIn h A) → Turn first t h T r a
                → Claim p T m false (r ∷ rs) (turned build first s P p T m rs a)
    on-given : {h : Keeping} (T m : Nat) (rs : List Request) (vs : List A) (x : SessionIn h A) (d : After × State P) → At first t h T x
                 → let y = left-after first t T in
                   (all-read (given-out build first s P T m rs vs x d) ≡ ((vs , T) , state-in h x) ∷ reading rs T y)
                 × (made-again (given-out build first s P T m rs vs x d) ≡ m + sum (rebuilds P (snd d) (is-discard (fst d)) rs T y))

    on-pages                 _ []       = refl , refl
    on-pages {p} {T} {held h x} a (r ∷ rs) = on-turned p T 0 r rs (more-counted-in h r x) (turn first t r a)
    on-pages {p} {T} {away h}   v (r ∷ rs) = by (more-counted-in h (whole T) (fresh build first s h)) (turn first t (whole T) (at-start first t h))
      where
      by : (a : ReplyIn h A) → Turn first t h 0 (whole T) a → Claim p T 0 true (r ∷ rs) (rebuilt build first s P p T r rs a)
      by (reply-in ws x m) f = on (trans (its-number f) (whole-again first t T v)) (goes-to f)
        where
        on : m ≡ T → At first t h (used-by (whole T) x₀) x → Claim p T 0 true (r ∷ rs) (turned build first s P p T m rs (more-counted-in h r x))
        on refl a = on-turned p T T r rs (more-counted-in h r x) (turn first t r (subst (λ d → At first t h d x) (whole-again first t T v) a))

    on-turned {h} p T m r rs (reply-in .(fst (more r (left-after first t T))) x .(used-by r (left-after first t T))) record { its-page = refl ; its-number = refl ; its-status = q ; goes-to = a } =
      let e , c = on-given (T + used-by r y) m rs (fst (more r y)) x (decide P p (T + used-by r y)) a
          later = left-later first t T r
      in trans e (trans (cong (λ st → ((fst (more r y) , T + used-by r y) , st) ∷ reading rs (T + used-by r y) (left-after first t (T + used-by r y))) q)
                   (cong (λ z → ((fst (more r y) , T + used-by r y) , state-of (snd (more r y))) ∷ reading rs (T + used-by r y) z) later))
       , trans c (cong (λ z → m + sum (rebuilds P (snd (decide P p (T + used-by r y))) (is-discard (fst (decide P p (T + used-by r y)))) rs (T + used-by r y) z)) later)
      where y = left-after first t T

    on-given T m rs vs x (keep , p) a =
      let e , c = on-pages {p} {T} {held _ x} a rs in cong (((vs , T) , state-in _ x) ∷_) e , cong (m +_) c
    on-given T m rs vs x (discard h′ , p) a =
      let e , c = on-pages {p} {T} {away h′} (within-all first t a) rs in cong (((vs , T) , state-in _ x) ∷_) e , cong (m +_) c

  -- From any point between two pages. The store and the policy aren't on the right.
  same-pages : (p : State P) (T : Nat) (k : Kept A) → Belongs T k → (rs : List Request) → all-read (go p T k rs) ≡ reading rs T (left-after first t T)
  same-pages p T k b rs = fst (on-pages {p} {T} {k} b rs)

  -- The exact cost. The stores aren't on the right.
  extra : (p : State P) (T : Nat) (k : Kept A) → Belongs T k → (rs : List Request) → made-again (go p T k rs) ≡ sum (rebuilds P p (is-away k) rs T (left-after first t T))
  extra p T k b rs = snd (on-pages {p} {T} {k} b rs)

  -- From the beginning.
  all-pages : (h : Keeping) (p : State P) (rs : List Request) → all-read (from-start build first s P h p rs) ≡ reading rs 0 x₀
  all-pages h p = same-pages p 0 (held h (fresh build first s h)) (at-start first t h)

  all-extra : (h : Keeping) (p : State P) (rs : List Request) → made-again (from-start build first s P h p rs) ≡ sum (rebuilds P p false rs 0 x₀)
  all-extra h p = extra p 0 (held h (fresh build first s h)) (at-start first t h)

------------------------------------------------------------------------
-- Quadratic: one transition for each page, and a discard after each

private
  -- A page of one answer within one transition makes that transition.
  one-used : (y : Session A) → state-of y ≡ cut → used-by (1 answers-within 1) y ≡ 1
  one-used (session [] [])                            ()
  one-used (session [] (_ ∷ _))                       e = refl
  one-used (session (item n δ (ret _) ∷ _) _)         e = refl
  one-used (session (item n δ (choice _ _ _) ∷ _) _)  e = refl
  one-used (session (item n δ fail ∷ _) _)            e = refl

ones : Nat → List Request
ones zero    = []
ones (suc n) = (1 answers-within 1) ∷ ones n

-- 0 + 1 + ... + (n - 1)
triangle : Nat → Nat
triangle zero    = 0
triangle (suc n) = n + triangle n

twice-triangle : (n : Nat) → (triangle n + triangle n) + n ≡ n * n
twice-triangle zero    = refl
twice-triangle (suc n) = trans (+-suc _ n) (cong suc (trans (cong (_+ n) (swap n (triangle n))) (trans (assoc (n + n) (triangle n + triangle n) n) (trans (cong ((n + n) +_) (twice-triangle n)) (trans (assoc n n (n * n)) (cong (n +_) (sym (by-suc n n))))))))
  where
  swap : (a b : Nat) → (a + b) + (a + b) ≡ (a + a) + (b + b)
  swap a b = trans (assoc a b (a + b)) (trans (cong (a +_) (trans (sym (assoc b a b)) (trans (cong (_+ b) (comm b a)) (assoc a b b)))) (sym (assoc a a (b + b))))
  by-suc : (a b : Nat) → a * suc b ≡ a + a * b
  by-suc zero    b = refl
  by-suc (suc a) b = cong suc (trans (cong (b +_) (by-suc a b)) (trans (sym (assoc b a (a * b))) (trans (cong (_+ a * b) (comm b a)) (assoc a b (a * b)))))

private
  times-zero : (n : Nat) → n * 0 ≡ 0
  times-zero zero    = refl
  times-zero (suc n) = times-zero n

  times-suc : (a b : Nat) → a * suc b ≡ a + a * b
  times-suc zero    b = refl
  times-suc (suc a) b = cong suc (trans (cong (b +_) (times-suc a b)) (trans (sym (assoc b a (a * b))) (trans (cong (_+ a * b) (comm b a)) (assoc a b (a * b)))))

module _ (first : Nat) (t : Tree A) (h : Keeping) where

  private
    N = all-of-it first t

    -- After the page that ends at T.
    rises : (n T : Nat) → T + n ≤ N → sum (rebuilds (always h) tt true (ones n) T (left-after first t T)) ≡ n * T + triangle n
    rises zero    T p = refl
    rises (suc n) T p = trans (cong (T +_) (trans (next-is (used-by one y) (one-used y (still-cut first t T more-left)) (left-later first t T one)) (rises n (suc T) p′)))
      (trans (cong (λ m → T + (m + triangle n)) (times-suc n T)) (rearranged T n (n * T) (triangle n)))
      where
      one = 1 answers-within 1
      y = left-after first t T
      p′ : suc T + n ≤ N
      p′ = subst (_≤ N) (+-suc T n) p
      more-left : suc T ≤ N
      more-left = ≤-trans (suc T) (suc T + n) N (up-to (suc T) n) p′
      next-is : (u : Nat) → u ≡ 1 → left-after first t (T + u) ≡ snd (more one y)
              → sum (rebuilds (always h) tt true (ones n) (T + u) (snd (more one y))) ≡ sum (rebuilds (always h) tt true (ones n) (suc T) (left-after first t (suc T)))
      next-is .1 refl e = trans (cong (λ z → sum (rebuilds (always h) tt true (ones n) (T + 1) z)) (sym e))
        (cong (λ T → sum (rebuilds (always h) tt true (ones n) T (left-after first t T))) (trans (+-suc T 0) (cong suc (+-zero T))))
      rearranged : (a b c d : Nat) → a + ((b + c) + d) ≡ (a + c) + (b + d)
      rearranged a b c d = trans (cong (a +_) (trans (cong (_+ d) (comm b c)) (assoc c b d))) (sym (assoc a c (b + d)))

  -- The first page has its session.
  by-ones-sum : (n : Nat) → n ≤ N → sum (rebuilds (always h) tt false (ones n) 0 (by-rounds first t)) ≡ triangle n
  by-ones-sum zero    p = refl
  by-ones-sum (suc n) p = trans (next-is (used-by one x₀) (one-used x₀ refl) (left-later first t 0 one)) (trans (rises n 1 p) (cong (_+ triangle n) (trans (times-suc n 0) (trans (cong (n +_) (times-zero n)) (+-zero n)))))
    where
    one = 1 answers-within 1
    x₀ = by-rounds first t
    next-is : (u : Nat) → u ≡ 1 → left-after first t u ≡ snd (more one x₀)
            → sum (rebuilds (always h) tt true (ones n) u (snd (more one x₀))) ≡ sum (rebuilds (always h) tt true (ones n) 1 (left-after first t 1))
    next-is .1 refl e = cong (λ z → sum (rebuilds (always h) tt true (ones n) 1 z)) (sym e)

-- n transitions are read, and with `twice-triangle` n * (n - 1) / 2 are made again.
quadratic : (build : S → Tree A) (first : Nat) (s : S) (h h′ : Keeping) (n : Nat) → n ≤ all-of-it first (build s)
          → made-again (from-start build first s (always h′) h tt (ones n)) ≡ triangle n
quadratic build first s h h′ n p = trans (all-extra build first s (always h′) h tt (ones n)) (by-ones-sum first (build s) h′ n p)

-- A search that is long enough, for every n: a choice, and in both sides the same again.
-- Only the first of these choices is open.
path : Nat → Tree Nat
path zero    = ret 0
path (suc n) = choice [] (path n) (path n)

private
  goes-down : (n m g : Nat) (vs : List Nat) (δ : Decisions) (k : List (Item Nat)) (ws : List (Waiting Nat))
            → n ≤ m → status-of (ticks by-one n (search′ g (state vs (item m δ (path n) ∷ k) ws))) ≡ cut
  goes-down zero    m       g vs δ k ws p = refl
  goes-down (suc n) (suc m) g vs δ k ws p with Kics.Runtime.decided [] δ
  ... | just false = goes-down n (suc m) g vs δ k ws (≤-suc n m p)
  ... | just true  = goes-down n (suc m) g vs δ k ws (≤-suc n m p)
  ... | nothing    = goes-down n m g vs (([] , false) ∷ δ) (item m (([] , true) ∷ δ) (path n) ∷ k) ws p

path-long : (n : Nat) → n ≤ all-of-it n (path n)
path-long n = by (all-of-it n (path n)) refl (either n (all-of-it n (path n)))
  where
  either : (a b : Nat) → (a ≤ b) ⊎ (b ≤ a)
  either zero    b       = inl tt
  either (suc a) zero    = inr tt
  either (suc a) (suc b) = either a b
  by : (N : Nat) → all-of-it n (path n) ≡ N → (n ≤ all-of-it n (path n)) ⊎ (all-of-it n (path n) ≤ n) → n ≤ all-of-it n (path n)
  by N e (inl p) = p
  by N e (inr p) = ⊥-elim (not-both (trans (sym (over-later n (path n) n p)) (goes-down n n 0 [] [] [] [] (≤-refl n))))

------------------------------------------------------------------------
-- Linear, if the numbers double

-- Each is at least twice the one before, and the first is at least twice p. So with p = 0
-- numbers 0 at the front don't matter.
Doubling : Nat → List Nat → Set
Doubling p []       = ⊤
Doubling p (q ∷ qs) = (p + p ≤ q) × Doubling q qs

last-of : Nat → List Nat → Nat
last-of p []       = p
last-of p (q ∷ qs) = last-of q qs

doubling-sum : (p : Nat) (qs : List Nat) → Doubling p qs → (p + p) + sum qs ≤ last-of p qs + last-of p qs
doubling-sum p []       d       = ≤-is (+-zero (p + p))
doubling-sum p (q ∷ qs) (a , d) = ≤-trans ((p + p) + (q + sum qs)) ((q + q) + sum qs) (last-of q qs + last-of q qs)
  (subst ((p + p) + (q + sum qs) ≤_) (sym (assoc q q (sum qs))) (≤-both (p + p) q (q + sum qs) (q + sum qs) a (≤-refl (q + sum qs)))) (doubling-sum q qs d)

module _ (P : Policy) where

  -- No session is built anew past the end of the pages.
  within-end : (p : State P) (b : Bool) (rs : List Request) (T q : Nat) (y : Session A) → q ≤ T → last-of q (rebuilds P p b rs T y) ≤ ending-at rs T y
  within-end p b     []       T q y l = l
  within-end p b (r ∷ rs) T q y l = by b
    where
    u = used-by r y
    d = decide P p (T + u)
    by : (b : Bool) → last-of q (if-away b T (rebuilds P (snd d) (is-discard (fst d)) rs (T + u) (snd (more r y)))) ≤ ending-at rs (T + u) (snd (more r y))
    by true  = within-end (snd d) (is-discard (fst d)) rs (T + u) T (snd (more r y)) (up-to T u)
    by false = within-end (snd d) (is-discard (fst d)) rs (T + u) q (snd (more r y)) (≤-trans q T (T + u) l (up-to T u))

  doubled-costs : (p : State P) (rs : List Request) (y : Session A) → Doubling 0 (rebuilds P p false rs 0 y)
                → sum (rebuilds P p false rs 0 y) ≤ ending-at rs 0 y + ending-at rs 0 y
  doubled-costs p rs y d = ≤-trans (sum ns) (last-of 0 ns + last-of 0 ns) (E + E) (doubling-sum 0 ns d) (≤-both (last-of 0 ns) E (last-of 0 ns) E less less)
    where
    ns = rebuilds P p false rs 0 y
    E  = ending-at rs 0 y
    less = within-end p false rs 0 0 y tt

linear : (build : S → Tree A) (first : Nat) (s : S) (P : Policy) (h : Keeping) (p : State P) (rs : List Request)
       → let y = by-rounds first (build s) in Doubling 0 (rebuilds P p false rs 0 y) → made-again (from-start build first s P h p rs) ≤ ending-at rs 0 y + ending-at rs 0 y
linear build first s P h p rs d = subst (_≤ ending-at rs 0 y + ending-at rs 0 y) (sym (all-extra build first s P h p rs)) (doubled-costs P p rs y d)
  where y = by-rounds first (build s)

private
  not-less : (a b : Nat) → (a < b) ≡ false → b ≤ a
  not-less a       zero    e = tt
  not-less (suc a) (suc b) e = not-less a b e

-- The geometric policy meets the condition, for every search and all requests.
geometric-doubles : (h : Keeping) (p : Nat) (rs : List Request) (T : Nat) (y : Session A) → Doubling p (rebuilds (geometric h) p false rs T y)
geometric-doubles h p []       T y = tt
geometric-doubles h p (r ∷ rs) T y = by rs ((T + used-by r y) < (p + p)) refl
  where
  T′ = T + used-by r y
  z = snd (more r y)
  by : (rs : List Request) (b : Bool) → (T′ < (p + p)) ≡ b → Doubling p (rebuilds (geometric h) (snd (decide (geometric h) p T′)) (is-discard (fst (decide (geometric h) p T′))) rs T′ z)
  by rs       b     e with T′ < (p + p) in f
  by rs       b     e | true  = geometric-doubles h p rs T′ z
  by []       b     e | false = tt
  by (q ∷ rs) b     e | false = not-less T′ (p + p) f , geometric-doubles h T′ (q ∷ rs) T′ z

geometric-linear : (build : S → Tree A) (first : Nat) (s : S) (h h′ : Keeping) (rs : List Request)
                 → let y = by-rounds first (build s) in made-again (from-start build first s (geometric h′) h 0 rs) ≤ ending-at rs 0 y + ending-at rs 0 y
geometric-linear build first s h h′ rs = linear build first s (geometric h′) h 0 rs (geometric-doubles h′ 0 rs 0 (by-rounds first (build s)))
