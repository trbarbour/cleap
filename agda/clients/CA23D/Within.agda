{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA23D, what holds of the client with one credit, for every tree, first limit, store
-- and list of events. N are the transitions of the whole search.
--
--   `accounts`      all charges and the credit that is left are the credit given at first. So
--   `never-more`    all replays together, abandoned ones included, cost no more than that;
--   `is-charged`    a charge is the number of transitions that the store's search reports;
--   `refusal`       `refused` only stands beside a session that made all N transitions, and
--                   then the number is larger than N;
--   `never-refused` so no number up to N is refused, whatever was abandoned or cut short;
--   `one-search`    all pages together are those of one search on the list that began at T, and
--                   if a history was counted (`after-history`), those that follow it;
--   `settles`       replays without a move decide after as many transitions as are missing or
--                   left in the search, if the credit and the allowances reach so far, and
--                   cost just these: `comes-there` and `finds-out`;
--   `undecided`     with less credit no events ever decide.
module CA23D.Within where

open import Kics.Base
open import Kics.Bag using (sym; trans; cong; subst)
open import Kics.Runtime
open import Agda.Builtin.Nat using (_-_; _<_)
open import CA11J.Rounds
open import CA11J.RoundsStores hiding (serve-on)
open import CA11J.RoundsStoresCertified using (Alike; opened-alike-in; more-alike; serve-alike; state-alike)
open import CA14G.Demand using (ticks)
open import CA19J.Runs
open import CA20J.Checkpoint using (all-of-it; at-most-all; same-spent; real; probe; to-the-last)
open import CA20J.Remaining using (ends; over-by; by-then)
open import CA20K.Stores using (spent-in; same-count)
open import CA21A.Counting
open import CA21A.Exact using (same-reply-in; same-replies-in; same-numbers; adds-up-in)
open import CA21B.Exact using (read; then-left; spent-++)
open import CA21D.Checking using (smaller)
open import CA23D.Limited

private variable
  A S : Set

------------------------------------------------------------------------
-- Numbers

private
  either : (a b : Nat) → (a ≤ b) ⊎ (suc b ≤ a)
  either zero    b       = inl tt
  either (suc a) zero    = inr tt
  either (suc a) (suc b) = either a b

  no-less : (a b : Nat) → a ≤ b → suc b ≤ a → ⊥
  no-less a b p q = one-too-many b (≤-trans (suc b) a b q p)

  assoc : (a b c : Nat) → (a + b) + c ≡ a + (b + c)
  assoc zero    b c = refl
  assoc (suc a) b c = cong suc (assoc a b c)

  and-rest : (n C : Nat) → n ≤ C → n + (C - n) ≡ C
  and-rest zero    C       p = refl
  and-rest (suc n) (suc C) p = cong suc (and-rest n C p)

  least-of : (a b : Nat) → (smaller a b ≤ a) × ((smaller a b ≤ b) × ((smaller a b ≡ a) ⊎ (smaller a b ≡ b)))
  least-of a b with a < b in e
  ... | true  = ≤-refl a , (below a b e , inl refl)
    where
    below : (a b : Nat) → (a < b) ≡ true → a ≤ b
    below zero    b       e = tt
    below (suc a) (suc b) e = below a b e
  ... | false = above a b e , (≤-refl b , inr refl)
    where
    above : (a b : Nat) → (a < b) ≡ false → b ≤ a
    above a       zero    e = tt
    above (suc a) (suc b) e = above a b e

  up-to : (a n : Nat) → a ≤ a + n
  up-to a n = subst (_≤ a + n) (+-zero a) (≤-both a a 0 n (≤-refl a) tt)

  on-left : (d : Nat) {a b : Nat} → a ≤ b → d + a ≤ d + b
  on-left d {a} {b} p = ≤-both d d a b (≤-refl d) p

  off-left : (d : Nat) {a b : Nat} → d + a ≤ d + b → a ≤ b
  off-left zero    p = p
  off-left (suc d) p = off-left d p

  minus : (m : Nat) {n k : Nat} → m + n ≡ m + k → n ≡ k
  minus zero    e = e
  minus (suc m) e = minus m (cong (_- 1) e)

------------------------------------------------------------------------
-- The parts of a step, and what comes after some events

client-of : Step A → Client A
client-of (_ costing _ then c) = c

cost-of : Step A → Nat
cost-of (_ costing n then _) = n

shown-of : Step A → Shown A
shown-of (o costing _ then _) = o

number-of credit-of : Client A → Nat
number-of (client T _ _) = T
credit-of (client _ C _) = C

standing-of : Client A → Standing A
standing-of (client _ _ s) = s

module _ (build : S → Tree A) (first : Nat) (s : S) where

  after-all : List Event → Client A → Client A
  after-all []       c = c
  after-all (e ∷ es) c = after-all es (client-of (step build first s e c))

  -- All that was charged.
  charged : List Event → Client A → Nat
  charged []       c = zero
  charged (e ∷ es) c = cost-of (step build first s e c) + charged es (client-of (step build first s e c))

------------------------------------------------------------------------
-- After how many transitions a session is

module _ (first : Nat) (t : Tree A) where

  private
    x₀ = by-rounds first t
    N  = all-of-it first t

    begin : (h : Keeping) → SessionIn h A
    begin h = by-rounds-in h first t

  -- What the list has left after d transitions.
  left-after : Nat → Session A
  left-after d = snd (stepped d x₀)

  -- Some requests lead there. They are the calls of a replay, pages, or both.
  data At (h : Keeping) (d : Nat) : SessionIn h A → Set where
    after-requests : (rs : List Request) → spent rs x₀ ≡ d → At h d (left-in (serve-counted-in h rs (begin h)))

  at-start : (h : Keeping) → At h 0 (begin h)
  at-start h = after-requests [] refl

  private
    lefts : {h : Keeping} (a : ReplyIn h A) → left-in a ≡ snd (uncounted-in a)
    lefts (reply-in _ _ _) = refl

    firsts : {h : Keeping} (a : ReplyIn h A) → answers-in a ≡ fst (uncounted-in a)
    firsts (reply-in _ _ _) = refl

    after-spent : (rs : List Request) → snd (serve rs x₀) ≡ left-after (spent rs x₀)
    after-spent rs = cong snd (serve-is rs x₀)

  -- It is the list's session, as far as a client can see, and has made no more than all.
  alike-at : {h : Keeping} {d : Nat} {x : SessionIn h A} → At h d x → Alike h x (left-after d)
  alike-at {h} (after-requests rs refl) = subst (Alike h (left-in (serve-counted-in h rs (begin h)))) (after-spent rs)
    (subst (λ y → Alike h y (snd (serve rs x₀))) (sym (trans (lefts (serve-counted-in h rs (begin h))) (cong snd (same-replies-in h rs (begin h)))))
      (snd (serve-alike h rs _ _ (opened-alike-in h first t))))

  within-all : {h : Keeping} {d : Nat} {x : SessionIn h A} → At h d x → d ≤ N
  within-all (after-requests rs refl) = at-most-all first t rs

  private
    state-at : {h : Keeping} {d : Nat} {x : SessionIn h A} → At h d x → state-in h x ≡ state-of (left-after d)
    state-at {h} {d} {x} a = state-alike h x (left-after d) (alike-at a)

    all-end = snd (ends (resumed x₀))

    over : (d : Nat) → N ≤ d → state-of (left-after d) ≡ exhausted
    over d = over-by N d (resumed x₀) all-end

  over-at : {h : Keeping} {d : Nat} {x : SessionIn h A} → At h d x → state-in h x ≡ exhausted → d ≡ N
  over-at {h} {d} a e = ≤-antisym d N (within-all a) (by-then N d (resumed x₀) all-end (trans (sym (state-at a)) e))

  not-over-at : {h : Keeping} {d : Nat} {x : SessionIn h A} → At h d x → state-in h x ≡ cut → suc d ≤ N
  not-over-at {h} {d} {x} a e with either N d
  ... | inr p = p
  ... | inl p = ⊥-elim (not-both (trans (sym (trans (state-at a) (over d p))) e))
    where
    not-both : exhausted ≡ cut → ⊥
    not-both ()

  begins-cut : suc 0 ≤ N
  begins-cut = not-over-at (at-start list) refl

  ----------------------------------------------------------------------
  -- One counted request

  -- Its number is the list's, and the session is after so many more.
  request-at : {h : Keeping} {d : Nat} {x : SessionIn h A} (r : Request) → At h d x
             → (transitions-in (more-counted-in h r x) ≡ used-by r (left-after d)) × At h (d + transitions-in (more-counted-in h r x)) (left-in (more-counted-in h r x))
  request-at {h} r (after-requests rs refl) = number , subst (At h (spent rs x₀ + transitions-in reply)) (last (serve-counted-in h rs (begin h)) rs refl) (after-requests (rs ++ r ∷ []) sum)
    where
    x = left-in (serve-counted-in h rs (begin h))
    reply = more-counted-in h r x
    alone : (a : ReplyIn h A) → transitions-in (serve-counted-in-on h [] a) ≡ transitions-in a
    alone (reply-in _ _ n) = +-zero n
    all-numbers : spent rs x₀ + transitions-in reply ≡ spent (rs ++ r ∷ []) x₀
    all-numbers = trans (cong (_+ transitions-in reply) (sym (same-numbers first t h rs)))
      (trans (cong (transitions-in (serve-counted-in h rs (begin h)) +_) (sym (alone reply))) (trans (sym (adds-up-in h rs (r ∷ []) (begin h))) (same-numbers first t h (rs ++ r ∷ []))))
    sum : spent (rs ++ r ∷ []) x₀ ≡ spent rs x₀ + transitions-in reply
    sum = sym all-numbers
    number : transitions-in reply ≡ used-by r (left-after (spent rs x₀))
    number = minus (spent rs x₀) (trans all-numbers (trans (spent-++ rs (r ∷ []) x₀)
      (cong (spent rs x₀ +_) (trans (+-zero _) (cong (used-by r) (after-spent rs))))))
    on-one : (a : ReplyIn h A) → left-in (serve-counted-in-on h [] a) ≡ left-in a
    on-one (reply-in _ _ _) = refl
    lasts : (qs : List Request) (y : SessionIn h A) → left-in (serve-counted-in h (qs ++ r ∷ []) y) ≡ left-in (more-counted-in h r (left-in (serve-counted-in h qs y)))
    lasts []       y = on-one (more-counted-in h r y)
    lasts (q ∷ qs) y = by (more-counted-in h q y)
      where
      through : (vs : List A) (n : Nat) (a : ReplyIn h A) → left-in (together-in vs n a) ≡ left-in a
      through vs n (reply-in _ _ _) = refl
      by : (a : ReplyIn h A) → left-in (serve-counted-in-on h (qs ++ r ∷ []) a) ≡ left-in (more-counted-in h r (left-in (serve-counted-in-on h qs a)))
      by (reply-in vs z n) = trans (through vs n (serve-counted-in h (qs ++ r ∷ []) z)) (trans (lasts qs z) (cong (λ z → left-in (more-counted-in h r z)) (sym (through vs n (serve-counted-in h qs z)))))
    last : (a : ReplyIn h A) (qs : List Request) → a ≡ serve-counted-in h qs (begin h) → left-in (serve-counted-in h (qs ++ r ∷ []) (begin h)) ≡ left-in (more-counted-in h r (left-in a))
    last a qs refl = lasts qs (begin h)

  private
    last-left : (r : Request) (y : Session A) → snd (serve (r ∷ []) y) ≡ snd (more r y)
    last-left r y = by (more r y)
      where
      by : (m : List A × Session A) → snd (serve-on [] m) ≡ snd m
      by (_ , _) = refl

    all-made : (m : Nat) (y : Session A) → snd (more (whole m) y) ≡ snd (stepped m y)
    all-made m y = cong snd (to-the-last m m y (≤-refl m))

    further : (d m : Nat) → snd (stepped m (left-after d)) ≡ left-after (d + m)
    further d m = sym (cong snd (stepped-+ d m x₀))

    stays-over : (d q : Nat) → N ≤ d → state-of (snd (serve (probe q) (left-after d))) ≡ exhausted
    stays-over d q p = trans (cong state-of (trans (last-left (whole q) (left-after d)) (trans (all-made q (left-after d)) (further d q))))
      (over (d + q) (≤-trans N d (d + q) p (up-to d q)))

    -- After T transitions that the search has, this many were spent.
    spent-at : (rs : List Request) (T : Nat) → snd (serve rs x₀) ≡ left-after T → T ≤ N → spent rs x₀ ≡ T
    spent-at rs T e p = trans (same-spent first t rs (probe T) λ q → cong (λ y → state-of (snd (serve (probe q) y))) (trans e (sym there-too))) (real first t T p)
      where
      there-too : snd (serve (probe T) x₀) ≡ left-after T
      there-too = trans (after-spent (probe T)) (cong left-after (real first t T p))

    spent-over : (rs : List Request) (d : Nat) → snd (serve rs x₀) ≡ left-after d → N ≤ d → spent rs x₀ ≡ N
    spent-over rs d e p = trans (same-spent first t rs (probe N) λ q →
        trans (trans (cong (λ y → state-of (snd (serve (probe q) y))) e) (stays-over d q p)) (sym (trans (cong (λ y → state-of (snd (serve (probe q) y))) there-too) (stays-over N q (≤-refl N)))))
      (real first t N (≤-refl N))
      where
      there-too : snd (serve (probe N) x₀) ≡ left-after N
      there-too = trans (after-spent (probe N)) (cong left-after (real first t N (≤-refl N)))

  -- A call with the quota m makes m transitions, or all that are left.
  call-at : {h : Keeping} {d : Nat} {x : SessionIn h A} (m : Nat) → At h d x
          → (transitions-in (more-counted-in h (whole m) x) ≤ m) × ((transitions-in (more-counted-in h (whole m) x) ≡ m) ⊎ (d + transitions-in (more-counted-in h (whole m) x) ≡ N))
  call-at {h} {d} m a@(after-requests rs refl) = most , by (either (d + m) N)
    where
    x = left-in (serve-counted-in h rs (begin h))
    y = left-after d
    u = transitions-in (more-counted-in h (whole m) x)
    is : u ≡ used-by (whole m) y
    is = fst (request-at (whole m) a)
    most : u ≤ m
    most = subst (_≤ m) (sym is) (subst (used-by (whole m) y ≤_) (+-zero m) (subst (_≤ m + 0) (+-zero (used-by (whole m) y)) (spent-within (whole m ∷ []) y)))
    rs′ = rs ++ whole m ∷ []
    spends : spent rs′ x₀ ≡ d + u
    spends = trans (spent-++ rs (whole m ∷ []) x₀) (cong (d +_) (trans (+-zero _) (trans (cong (used-by (whole m)) (after-spent rs)) (sym is))))
    leads : snd (serve rs′ x₀) ≡ left-after (d + m)
    leads = trans (then-left rs (whole m) x₀) (trans (cong (λ y → snd (more (whole m) y)) (after-spent rs)) (trans (all-made m y) (further d m)))
    by : (d + m ≤ N) ⊎ (suc N ≤ d + m) → (u ≡ m) ⊎ (d + u ≡ N)
    by (inl p) = inl (minus d (trans (sym spends) (spent-at rs′ (d + m) leads p)))
    by (inr p) = inr (trans (sym spends) (spent-over rs′ (d + m) leads (≤-trans N (suc N) (d + m) (≤-suc N N (≤-refl N)) p)))

  ----------------------------------------------------------------------
  -- What a client may hold when its number is T

  -- A session that made all N transitions of the search and is over. T is larger.
  record Overrun (T : Nat) : Set where
    constructor overrun
    field
      {on}          : Keeping
      {its-session} : SessionIn on A
      made-all      : At on N its-session
      is-over       : state-in on its-session ≡ exhausted
      too-large     : suc N ≤ T

  -- For a replay it is after d transitions, r + 1 are missing, and the search has more.
  Fits : Nat → Standing A → Set
  Fits T (replaying h r x) = Σ Nat λ d → At h d x × ((d + suc r ≡ T) × (suc d ≤ N))
  Fits T (ready h x)       = At h T x
  Fits T refused           = Overrun T

  fits-begun : (h : Keeping) (T : Nat) → Fits T (missing-from h T (begin h))
  fits-begun h zero    = at-start h
  fits-begun h (suc r) = 0 , (at-start h , (refl , begins-cut))

  -- u of the missing transitions were made.
  fits-settled : {h : Keeping} {d T : Nat} {x : SessionIn h A} (R u : Nat) → At h (d + u) x → u ≤ R → d + R ≡ T → Fits T (settled h (R - u) x)
  fits-settled {h} {d} {T} {x} R u a p e = by (R - u) (and-rest u R p)
    where
    by : (q : Nat) → u + q ≡ R → Fits T (settled h q x)
    by zero    i = subst (λ d → At h d x) (trans (cong (d +_) (trans (sym (+-zero u)) i)) e) a
    by (suc q) i with state-in h x in st
    ... | cut       = d + u , (a , (sum , not-over-at a st))
      where sum = trans (assoc d u (suc q)) (trans (cong (d +_) i) e)
    ... | exhausted = overrun (subst (λ d → At h d x) all a) st (subst (suc N ≤_) sum (subst (_≤ N + suc q) (trans (+-suc N 0) (cong suc (+-zero N))) (on-left N {1} {suc q} tt)))
      where
      all = over-at a st
      sum : N + suc q ≡ T
      sum = trans (cong (_+ suc q) (sym all)) (trans (assoc d u (suc q)) (trans (cong (d +_) i) e))

------------------------------------------------------------------------
-- What a call is granted, and what a step keeps

private
  granted-most : (w C R : Nat) → (granted w C R ≤ w) × ((granted w C R ≤ C) × (granted w C R ≤ R))
  granted-most w C R =
    let p , (q , _) = least-of w (smaller C R)
        a , (b , _) = least-of C R
    in p , (≤-trans (granted w C R) (smaller C R) C q a , ≤-trans (granted w C R) (smaller C R) R q b)

  -- Less than the credit and than what is missing is all that was allowed.
  granted-all : (w C R : Nat) → suc (granted w C R) ≤ C → suc (granted w C R) ≤ R → granted w C R ≡ w
  granted-all w C R p q with least-of w (smaller C R) | least-of C R
  ... | _ , (_ , inl e) | _               = e
  ... | _ , (_ , inr e) | _ , (_ , inl f) = ⊥-elim (one-too-many C (subst (λ g → suc g ≤ C) (trans e f) p))
  ... | _ , (_ , inr e) | _ , (_ , inr f) = ⊥-elim (one-too-many R (subst (λ g → suc g ≤ R) (trans e f) q))

  worked-is : {h : Keeping} (T C R : Nat) (a : ReplyIn h A)
            → worked h T C R a ≡ told (transitions-in a) (client T (C - transitions-in a) (settled h (R - transitions-in a) (left-in a)))
  worked-is T C R (reply-in _ _ _) = refl

module _ (build : S → Tree A) (first : Nat) (s : S) where

  private
    t  = build s
    N  = all-of-it first t
    go = step build first s

    next : Event → Client A → Client A
    next e c = client-of (go e c)

    the-call : (h : Keeping) (w C r : Nat) (x : SessionIn h A) → ReplyIn h A
    the-call h w C r x = more-counted-in h (whole (granted w C (suc r))) x

  Good : Client A → Set
  Good (client T _ z) = Fits first t T z

  good-begun : (h : Keeping) (T C : Nat) → Good (begun build first s h T C)
  good-begun h T C = fits-begun first t h T

  -- The charge of a call is what its request reports. Nothing else is charged.
  is-charged : (h : Keeping) (w T C r : Nat) (x : SessionIn h A) → cost-of (go (work w) (client T C (replaying h r x))) ≡ transitions-in (the-call h w C r x)
  is-charged h w T C r x = cong cost-of (worked-is T C (suc r) (the-call h w C r x))

  after-work : (h : Keeping) (w T C r : Nat) (x : SessionIn h A)
             → next (work w) (client T C (replaying h r x)) ≡ client T (C - transitions-in (the-call h w C r x)) (settled h (suc r - transitions-in (the-call h w C r x)) (left-in (the-call h w C r x)))
  after-work h w T C r x = cong client-of (worked-is T C (suc r) (the-call h w C r x))

  private
    turned-good : {h : Keeping} (T C : Nat) (a : ReplyIn h A) → At first t h (T + transitions-in a) (left-in a) → Good (client-of (turned h T C a))
    turned-good T C (reply-in _ _ _) a = a

  step-good : (e : Event) (c : Client A) → Good c → Good (next e c)
  step-good (work w)    (client T C (replaying h r x)) (d , (a , (e , p))) =
    subst Good (sym (after-work h w T C r x)) (fits-settled first t (suc r) (transitions-in (the-call h w C r x)) (snd (request-at first t (whole g) a)) (≤-trans (transitions-in (the-call h w C r x)) g (suc r) (fst (call-at first t g a)) (snd (snd (granted-most w C (suc r))))) e)
    where g = granted w C (suc r)
  step-good (work w)    (client T C (ready h x))       f              = f
  step-good (work w)    (client T C refused)           f              = f
  step-good (page r)    (client T C (replaying h _ x)) f              = f
  step-good (page r)    (client T C (ready h x))       a    = turned-good T C (more-counted-in h r x) (snd (request-at first t r a))
  step-good (page r)    (client T C refused)           f              = f
  step-good (move-to h) (client T C (replaying _ _ _)) f              = good-begun h T C
  step-good (move-to h) (client T C (ready _ _))       f              = good-begun h T C
  step-good (move-to h) (client T C refused)           f              = f

  good-after : (es : List Event) (c : Client A) → Good c → Good (after-all build first s es c)
  good-after []       c f = f
  good-after (e ∷ es) c f = good-after es (next e c) (step-good e c f)

  ----------------------------------------------------------------------
  -- The account

  private
    turned-paid : {h : Keeping} (T C : Nat) (a : ReplyIn h A) → cost-of (turned h T C a) + credit-of (client-of (turned h T C a)) ≡ C
    turned-paid T C (reply-in _ _ _) = refl

  step-paid : (e : Event) (c : Client A) → Good c → cost-of (go e c) + credit-of (next e c) ≡ credit-of c
  step-paid (work w)    (client T C (replaying h r x)) (d , (a , (e , p))) =
    trans (cong (_+ credit-of (next (work w) (client T C (replaying h r x)))) (is-charged h w T C r x))
      (trans (cong (λ c → transitions-in (the-call h w C r x) + credit-of c) (after-work h w T C r x))
        (and-rest (transitions-in (the-call h w C r x)) C (≤-trans (transitions-in (the-call h w C r x)) g C (fst (call-at first t g a)) (fst (snd (granted-most w C (suc r)))))))
    where g = granted w C (suc r)
  step-paid (work w)    (client T C (ready h x))       f = refl
  step-paid (work w)    (client T C refused)           f = refl
  step-paid (page r)    (client T C (replaying h _ x)) f = refl
  step-paid (page r)    (client T C (ready h x))       f = turned-paid T C (more-counted-in h r x)
  step-paid (page r)    (client T C refused)           f = refl
  step-paid (move-to h) (client T C (replaying _ _ _)) f = refl
  step-paid (move-to h) (client T C (ready _ _))       f = refl
  step-paid (move-to h) (client T C refused)           f = refl

  accounts : (es : List Event) (c : Client A) → Good c → charged build first s es c + credit-of (after-all build first s es c) ≡ credit-of c
  accounts []       c f = refl
  accounts (e ∷ es) c f = trans (assoc (cost-of (go e c)) (charged build first s es (next e c)) _)
    (trans (cong (cost-of (go e c) +_) (accounts es (next e c) (step-good e c f))) (step-paid e c f))

  -- For any store, number, credit and events.
  never-more : (h : Keeping) (T C : Nat) (es : List Event) → charged build first s es (begun build first s h T C) ≤ C
  never-more h T C es = subst (charged build first s es c ≤_) (accounts es c (good-begun h T C)) (up-to (charged build first s es c) (credit-of (after-all build first s es c)))
    where c = begun build first s h T C

  -- A call is never charged more than it was allowed.
  within-allowance : (w : Nat) (c : Client A) → Good c → cost-of (go (work w) c) ≤ w
  within-allowance w (client T C (replaying h r x)) (d , (a , (e , p))) =
    subst (_≤ w) (sym (is-charged h w T C r x)) (≤-trans (transitions-in (the-call h w C r x)) g w (fst (call-at first t g a)) (fst (granted-most w C (suc r))))
    where g = granted w C (suc r)
  within-allowance w (client T C (ready h x)) f = tt
  within-allowance w (client T C refused)     f = tt

  ----------------------------------------------------------------------
  -- Refusal

  private
    turned-within : {h : Keeping} (T C : Nat) (a : ReplyIn h A) → T + transitions-in a ≤ N → number-of (client-of (turned h T C a)) ≤ N
    turned-within T C (reply-in _ _ _) p = p

    step-within : (e : Event) (c : Client A) → Good c → number-of c ≤ N → number-of (next e c) ≤ N
    step-within (work w)    (client T C (replaying h r x)) f           p = subst (λ c → number-of c ≤ N) (sym (after-work h w T C r x)) p
    step-within (work w)    (client T C (ready h x))       f           p = p
    step-within (work w)    (client T C refused)           f           p = p
    step-within (page r)    (client T C (replaying h _ x)) f           p = p
    step-within (page r)    (client T C (ready h x))       a p = turned-within T C (more-counted-in h r x) (within-all first t (snd (request-at first t r a)))
    step-within (page r)    (client T C refused)           f           p = p
    step-within (move-to h) (client T C (replaying _ _ _)) f           p = p
    step-within (move-to h) (client T C (ready _ _))       f           p = p
    step-within (move-to h) (client T C refused)           f           p = p

    within-after : (es : List Event) (c : Client A) → Good c → number-of c ≤ N → number-of (after-all build first s es c) ≤ N
    within-after []       c f p = p
    within-after (e ∷ es) c f p = within-after es (next e c) (step-good e c f) (step-within e c f p)

  IsRefused : Client A → Set
  IsRefused c = standing-of c ≡ refused

  refusal : (c : Client A) → Good c → IsRefused c → Overrun first t (number-of c)
  refusal (client T C .refused) o refl = o

  never-refused : (h : Keeping) (T C : Nat) → T ≤ N → (es : List Event) → IsRefused (after-all build first s es (begun build first s h T C)) → ⊥
  never-refused h T C p es e = no-less (number-of (after-all build first s es c)) N (within-after es c (good-begun h T C) p) (Overrun.too-large (refusal (after-all build first s es c) (good-after es c (good-begun h T C)) e))
    where c = begun build first s h T C

  -- And for the number that came from outside.
  refused-means : (h : Keeping) (T C : Nat) (es : List Event) → IsRefused (after-all build first s es (begun build first s h T C)) → suc N ≤ T
  refused-means h T C es e with either T N
  ... | inl p = ⊥-elim (never-refused h T C p es e)
  ... | inr p = p

  ----------------------------------------------------------------------
  -- The pages

  -- The requests that found the client ready, and what they were answered.
  answered-of : Shown A → List (List A × Nat) → List (List A × Nat)
  answered-of (answered vs T _) ps = (vs , T) ∷ ps
  answered-of _                 ps = ps

  pages : List Event → Client A → List (List A × Nat)
  pages []       c = []
  pages (e ∷ es) c = answered-of (shown-of (go e c)) (pages es (next e c))

  served-if : Request → Standing A → List Request → List Request
  served-if r (ready _ _) rs = r ∷ rs
  served-if r _           rs = rs

  served : List Event → Client A → List Request
  served []            c = []
  served (page r ∷ es) c = served-if r (standing-of c) (served es (next (page r) c))
  served (e ∷ es)      c = served es (next e c)

  private
    nothing-answered : (n : Nat) (c : Client A) (ps : List (List A × Nat)) → answered-of (shown-of (told n c)) ps ≡ ps
    nothing-answered n (client T C       (ready _ _))       ps = refl
    nothing-answered n (client T zero    (replaying _ _ _)) ps = refl
    nothing-answered n (client T (suc _) (replaying _ _ _)) ps = refl
    nothing-answered n (client T C       refused)           ps = refl

    left-later : (d : Nat) (r : Request) → left-after first t (d + used-by r (left-after first t d)) ≡ snd (more r (left-after first t d))
    left-later d r = trans (cong snd (stepped-+ d (used-by r (left-after first t d)) (by-rounds first t))) (sym (cong snd (more-is-stepped r (left-after first t d))))

    list-page : {h : Keeping} {T : Nat} {x : SessionIn h A} (r : Request) → At first t h T x → answers-in (more-counted-in h r x) ≡ fst (more r (left-after first t T))
    list-page {h} {T} {x} r a = trans (firsts (more-counted-in h r x)) (trans (cong fst (same-reply-in h r x)) (fst (more-alike h r x (left-after first t T) (alike-at first t a))))
      where
      firsts : (m : ReplyIn h A) → answers-in m ≡ fst (uncounted-in m)
      firsts (reply-in _ _ _) = refl

  -- All pages, over all stores and moves, are those of one search on the list that made T
  -- transitions before the first of them and never stopped (CA21B's reader).
  one-search : (es : List Event) (c : Client A) → Good c → pages es c ≡ read (served es c) (number-of c) (left-after first t (number-of c))
  one-search []            c f = refl
  one-search (work w ∷ es) c@(client T C (replaying h r x)) f =
    trans (cong (λ m → answered-of (shown-of m) (pages es (client-of m))) (worked-is T C (suc r) a))
      (trans (nothing-answered (transitions-in a) c′ (pages es c′)) (trans (one-search es c′ (subst Good (after-work h w T C r x) (step-good (work w) c f)))
        (cong (λ c → read (served es c) T (left-after first t T)) (sym (after-work h w T C r x)))))
    where
    a  = the-call h w C r x
    c′ = client T (C - transitions-in a) (settled h (suc r - transitions-in a) (left-in a))
  one-search (work w ∷ es) c@(client T C (ready h x)) f = one-search es c f
  one-search (work w ∷ es) c@(client T C refused)     f = one-search es c f
  one-search (page r ∷ es) c@(client T C (replaying h _ x)) f = trans (nothing-answered 0 c (pages es c)) (one-search es c f)
  one-search (page r ∷ es) (client T C (ready h x)) a = by (more-counted-in h r x) (list-page r a) (fst (request-at first t r a)) (snd (request-at first t r a))
    where
    y = left-after first t T
    by : (m : ReplyIn h A) → answers-in m ≡ fst (more r y) → transitions-in m ≡ used-by r y → At first t h (T + transitions-in m) (left-in m)
       → answered-of (shown-of (turned h T C m)) (pages es (client-of (turned h T C m))) ≡ read (r ∷ served es (client-of (turned h T C m))) T y
    by (reply-in .(fst (more r y)) z .(used-by r y)) refl refl b = cong ((fst (more r y) , T + used-by r y) ∷_)
      (trans (one-search es (client (T + used-by r y) C (ready h z)) b) (cong (read (served es (client (T + used-by r y) C (ready h z))) (T + used-by r y)) (left-later T r)))
  one-search (page r ∷ es) c@(client T C refused) f = one-search es c f
  one-search (move-to h ∷ es) (client T C (replaying _ _ _)) f = trans (nothing-answered 0 c (pages es c)) (one-search es c (good-begun h T C))
    where c = begun build first s h T C
  one-search (move-to h ∷ es) (client T C (ready _ _))       f = trans (nothing-answered 0 c (pages es c)) (one-search es c (good-begun h T C))
    where c = begun build first s h T C
  one-search (move-to h ∷ es) c@(client T C refused)         f = one-search es c f

  -- The number may be what either store counted for a history (CA21C). Then the pages, on
  -- whatever stores, are those that follow this history.
  after-history : (h₀ h : Keeping) (rs : List Request) (C : Nat) (es : List Event) → let c = begun build first s h (spent-in h₀ rs (by-rounds-in h₀ first t)) C in
                  pages es c ≡ read (served es c) (number-of c) (snd (serve rs (by-rounds first t)))
  after-history h₀ h rs C es = trans (one-search es c (good-begun h T C))
    (cong (read (served es c) T) (trans (cong (left-after first t) (same-count h₀ first t rs)) (sym (cong snd (serve-is rs (by-rounds first t))))))
    where
    T = spent-in h₀ rs (by-rounds-in h₀ first t)
    c = begun build first s h T C

  ----------------------------------------------------------------------
  -- Replay without a move

  works : List Nat → List Event
  works []       = []
  works (w ∷ ws) = work w ∷ works ws

  sum : List Nat → Nat
  sum []       = 0
  sum (w ∷ ws) = w + sum ws

  -- Ready or refused.
  Decided : Standing A → Set
  Decided (replaying _ _ _) = ⊥
  Decided (ready _ _)       = ⊤
  Decided refused           = ⊤

  -- G transitions decide it: as many as are missing, or as many as the search has left.
  record Decides (d R G : Nat) : Set where
    constructor decides
    field
      in-need   : G ≤ R
      in-search : d + G ≤ N
      enough    : (G ≡ R) ⊎ (d + G ≡ N)

  private
    drop : (a b : Nat) → (a + b) - a ≡ b
    drop zero    b = refl
    drop (suc a) b = drop a b

    minus-+ : (a b c : Nat) → a - (b + c) ≡ (a - b) - c
    minus-+ a       zero    c       = refl
    minus-+ zero    (suc b) zero    = refl
    minus-+ zero    (suc b) (suc c) = refl
    minus-+ (suc a) (suc b) c       = minus-+ a b c

    stay-decided : (ws : List Nat) (T C : Nat) (z : Standing A) → Decided z → after-all build first s (works ws) (client T C z) ≡ client T C z
    stay-decided []       T C z           p = refl
    stay-decided (w ∷ ws) T C (ready h x) p = stay-decided ws T C (ready h x) p
    stay-decided (w ∷ ws) T C refused     p = stay-decided ws T C refused p

    over-decides : (h : Keeping) (q : Nat) (x : SessionIn h A) → (q ≡ 0) ⊎ (state-in h x ≡ exhausted) → Decided (settled h q x)
    over-decides h zero    x e       = tt
    over-decides h (suc q) x (inr e) with state-in h x
    over-decides h (suc q) x (inr refl) | .exhausted = tt

    cut-goes-on : (h : Keeping) (q : Nat) (x : SessionIn h A) → state-in h x ≡ cut → settled h (suc q) x ≡ replaying h q x
    cut-goes-on h q x e with state-in h x
    cut-goes-on h q x refl | .cut = refl

    over-when : {h : Keeping} {d : Nat} {x : SessionIn h A} → At first t h d x → d ≡ N → state-in h x ≡ exhausted
    over-when {h} {d} {x} a e with state-in h x in st
    ... | exhausted = refl
    ... | cut       = ⊥-elim (one-too-many N (subst (λ d → suc d ≤ N) e (not-over-at first t a st)))

    cut-when : {h : Keeping} {d : Nat} {x : SessionIn h A} → At first t h d x → suc d ≤ N → state-in h x ≡ cut
    cut-when {h} {d} {x} a p with state-in h x in st
    ... | cut       = refl
    ... | exhausted = ⊥-elim (one-too-many N (subst (λ d → suc d ≤ N) (over-at first t a st) p))

    not-nothing : (G d r : Nat) → Decides d (suc r) G → suc d ≤ N → G ≡ 0 → ⊥
    not-nothing G d r k p z = by (Decides.enough k)
      where
      by : (G ≡ suc r) ⊎ (d + G ≡ N) → ⊥
      by (inl o) = ≤-is (trans (sym o) z)
      by (inr n) = one-too-many N (subst (λ d → suc d ≤ N) (trans (sym (trans (cong (d +_) z) (+-zero d))) n) p)

    all-gone : (a : Nat) → a - a ≡ 0
    all-gone zero    = refl
    all-gone (suc a) = all-gone a

    -- d after so many, r + 1 missing, C of credit, G that decide.
    settle : (ws : List Nat) (h : Keeping) (T C r d G : Nat) (x : SessionIn h A) → At first t h d x → d + suc r ≡ T → suc d ≤ N → Decides d (suc r) G → G ≤ C → G ≤ sum ws
           → Σ (Standing A) λ z → (after-all build first s (works ws) (client T C (replaying h r x)) ≡ client T (C - G) z) × Decided z
    settle []       h T C r d G x a e p k c q = ⊥-elim (not-nothing G d r k p (≤-antisym G 0 q tt))
    settle (w ∷ ws) h T C r d G x a e p (decides i j k) c q = by (either G u)
      where
      R = suc r
      g = granted w C R
      m = the-call h w C r x
      u = transitions-in m
      y = left-in m
      goes : At first t h (d + u) y
      goes = snd (request-at first t (whole g) a)
      u≤g : u ≤ g
      u≤g = fst (call-at first t g a)
      u≤R : u ≤ R
      u≤R = ≤-trans u g R u≤g (snd (snd (granted-most w C R)))
      now : client T (C - u) (settled h (R - u) y) ≡ next (work w) (client T C (replaying h r x))
      now = sym (after-work h w T C r x)
      Result : Client A → Set
      Result c = Σ (Standing A) λ z → (after-all build first s (works ws) c ≡ client T (C - G) z) × Decided z
      by : (G ≤ u) ⊎ (suc u ≤ G) → Result (next (work w) (client T C (replaying h r x)))
      by (inl f) = subst Result now (settled h (R - u) y , (trans (stay-decided ws T (C - u) (settled h (R - u) y) it-does) (cong (λ u → client T (C - u) (settled h (R - transitions-in m) y)) u-is-G) , it-does))
        where
        reached : (G ≡ R) ⊎ (d + G ≡ N) → (u ≡ R) ⊎ (d + u ≡ N)
        reached (inl o) = inl (≤-antisym u R u≤R (subst (_≤ u) o f))
        reached (inr o) = inr (≤-antisym (d + u) N (within-all first t goes) (subst (_≤ d + u) o (on-left d {G} {u} f)))
        u-is-G : u ≡ G
        u-is-G = ≤-antisym u G (most k) f
          where
          most : (G ≡ R) ⊎ (d + G ≡ N) → u ≤ G
          most (inl o) = subst (u ≤_) (sym o) u≤R
          most (inr o) = off-left d {u} {G} (subst (d + u ≤_) (sym o) (within-all first t goes))
        over-there : (u ≡ R) ⊎ (d + u ≡ N) → (R - u ≡ 0) ⊎ (state-in h y ≡ exhausted)
        over-there (inl o) = inl (trans (cong (_- u) (sym o)) (all-gone u))
        over-there (inr o) = inr (over-when goes o)
        it-does : Decided (settled h (R - u) y)
        it-does = over-decides h (R - u) y (over-there (reached k))
      by (inr f) = subst Result now (on (remaining (suc u) G f) (remaining (suc u) R (≤-trans (suc u) G R f i)))
        where
        all-of-w : (u ≡ g) ⊎ (d + u ≡ N) → u ≡ w
        all-of-w (inr o) = ⊥-elim (one-too-many u (≤-trans (suc u) G u f (off-left d {G} {u} (subst (d + G ≤_) (sym o) j))))
        all-of-w (inl o) = trans o (granted-all w C R (subst (λ u → suc u ≤ C) o (≤-trans (suc u) G C f c)) (subst (λ u → suc u ≤ R) o (≤-trans (suc u) G R f i)))
        u-is-w : u ≡ w
        u-is-w = all-of-w (snd (call-at first t g a))
        on : (Σ Nat λ G′ → G ≡ suc u + G′) → (Σ Nat λ R′ → R ≡ suc u + R′) → Result (client T (C - u) (settled h (R - u) y))
        on (G′ , G-is) (R′ , R-is) = subst (λ z → Result (client T (C - u) z)) (sym standing)
          (let z , (o , p) = settle ws h T (C - u) R′ (d + u) (suc G′) y goes sum-is more-left (decides (off-left u {suc G′} {suc R′} (subst₂ G-is′ R-is′ i)) (subst (_≤ N) d-G j) (still k)) (off-left u {suc G′} {C - u} (subst₂ G-is′ (sym (and-rest u C (≤-trans u (suc u) C (≤-suc u u (≤-refl u)) (≤-trans (suc u) G C f c)))) c)) (off-left u {suc G′} {sum ws} (subst₂ G-is′ (cong (_+ sum ws) (sym u-is-w)) q))
           in z , (trans o (cong (λ C → client T C z) (trans (sym (minus-+ C u (suc G′))) (cong (C -_) (sym G-is′)))) , p))
          where
          subst₂ : {a b c d : Nat} → a ≡ b → c ≡ d → a ≤ c → b ≤ d
          subst₂ refl refl p = p
          G-is′ : G ≡ u + suc G′
          G-is′ = trans G-is (sym (+-suc u G′))
          R-is′ : R ≡ u + suc R′
          R-is′ = trans R-is (sym (+-suc u R′))
          d-G : d + G ≡ (d + u) + suc G′
          d-G = trans (cong (d +_) G-is′) (sym (assoc d u (suc G′)))
          more-left : suc (d + u) ≤ N
          more-left = ≤-trans (suc (d + u)) (d + G) N (subst (_≤ d + G) (+-suc d u) (on-left d {suc u} {G} f)) j
          sum-is : (d + u) + suc R′ ≡ T
          sum-is = trans (assoc d u (suc R′)) (trans (cong (d +_) (sym R-is′)) e)
          standing : settled h (R - u) y ≡ replaying h R′ y
          standing = trans (cong (λ q → settled h q y) (trans (cong (_- u) R-is′) (drop u (suc R′)))) (cut-goes-on h R′ y (cut-when goes more-left))
          still : (G ≡ R) ⊎ (d + G ≡ N) → (suc G′ ≡ suc R′) ⊎ ((d + u) + suc G′ ≡ N)
          still (inl o) = inl (minus u (trans (sym G-is′) (trans o R-is′)))
          still (inr o) = inr (trans (sym d-G) o)

    -- Decided, so ready with a number that the search has, and refused with a larger one.
    ready-if : (T C : Nat) (z : Standing A) → Fits first t T z → Decided z → T ≤ N → Σ Keeping λ h → Σ (SessionIn h A) λ x → client T C z ≡ client T C (ready h x)
    ready-if T C (replaying _ _ _) f () p
    ready-if T C (ready h x)       f o p = h , (x , refl)
    ready-if T C refused           f o p = ⊥-elim (no-less T N p (Overrun.too-large f))

    refused-if : (T C : Nat) (z : Standing A) → Fits first t T z → Decided z → suc N ≤ T → client T C z ≡ client T C refused
    refused-if T C (replaying _ _ _) f () p
    refused-if T C (ready h x)       a o p = ⊥-elim (no-less T N (within-all first t a) p)
    refused-if T C refused           f o p = refl

  -- A replay with a number that the search has, under way or just begun by a move. If the
  -- credit and the allowances reach T, it comes there, and pays what was missing.
  comes-there : (ws : List Nat) (h : Keeping) (T C r : Nat) (x : SessionIn h A) → Good (client T C (replaying h r x)) → T ≤ N → suc r ≤ C → suc r ≤ sum ws
              → Σ Keeping λ h′ → Σ (SessionIn h′ A) λ x′ → after-all build first s (works ws) (client T C (replaying h r x)) ≡ client T (C - suc r) (ready h′ x′)
  comes-there ws h T C r x f@(d , (a , (e , p))) v c q =
    let z , (o , i) = settle ws h T C r d (suc r) x a e p (decides (≤-refl r) (subst (_≤ N) (sym e) v) (inl refl)) c q
        h′ , (x′ , j) = ready-if T (C - suc r) z (subst Good o (good-after (works ws) (client T C (replaying h r x)) f)) i v
    in h′ , (x′ , trans o j)

  -- With a larger one: L transitions of the search are left. The replay finds that out, and
  -- pays those.
  finds-out : (ws : List Nat) (h : Keeping) (T C r d L : Nat) (x : SessionIn h A) → At first t h d x → d + suc r ≡ T → d + suc L ≡ N → suc N ≤ T → suc L ≤ C → suc L ≤ sum ws
            → after-all build first s (works ws) (client T C (replaying h r x)) ≡ client T (C - suc L) refused
  finds-out ws h T C r d L x a e n v c q =
    let z , (o , i) = settle ws h T C r d (suc L) x a e more-left (decides less (≤-is n) (inr n)) c q
    in trans o (refused-if T (C - suc L) z (subst Good o (good-after (works ws) (client T C (replaying h r x)) (d , (a , (e , more-left))))) i v)
    where
    more-left : suc d ≤ N
    more-left = subst (suc d ≤_) n (subst (_≤ d + suc L) (trans (+-suc d 0) (cong suc (+-zero d))) (on-left d {1} {suc L} tt))
    less : L ≤ r
    less = off-left d {suc L} {suc r} (subst (d + suc L ≤_) (sym e) (subst (_≤ T) (sym n) (≤-trans N (suc N) T (≤-suc N N (≤-refl N)) v)))

  ----------------------------------------------------------------------
  -- Without the credit

  Replaying : Client A → Set
  Replaying (client _ _ (replaying _ _ _)) = ⊤
  Replaying (client _ _ _)                 = ⊥

  private
    -- What was made and what may still be made are less than T and than the whole search.
    Short : Nat → Nat → Standing A → Set
    Short T C (replaying h r x) = Σ Nat λ d → At first t h d x × ((d + suc r ≡ T) × ((suc (d + C) ≤ T) × (suc (d + C) ≤ N)))
    Short T C _                 = ⊥

    Stuck : Client A → Set
    Stuck (client T C z) = Short T C z

    short-begun : (h : Keeping) (T C : Nat) → suc C ≤ T → suc C ≤ N → Stuck (begun build first s h T C)
    short-begun h (suc r) C p q = 0 , (at-start first t h , (refl , (p , q)))

    up : (d C : Nat) → C ≤ d + C
    up d C = ≤-both 0 d C C tt (≤-refl C)

    step-stuck : (e : Event) (c : Client A) → Stuck c → Stuck (next e c)
    step-stuck (work w) (client T C (replaying h r x)) (d , (a , (e , (p , q)))) = subst Stuck (sym (after-work h w T C r x)) (by (remaining (suc u) R u<R))
      where
      R = suc r
      g = granted w C R
      u = transitions-in (the-call h w C r x)
      y = left-in (the-call h w C r x)
      goes : At first t h (d + u) y
      goes = snd (request-at first t (whole g) a)
      u≤C : u ≤ C
      u≤C = ≤-trans u g C (fst (call-at first t g a)) (fst (snd (granted-most w C R)))
      u<R : suc u ≤ R
      u<R = off-left d {suc u} {R} (subst (d + suc u ≤_) (sym e) (subst (_≤ T) (sym (+-suc d u)) (≤-trans (suc (d + u)) (suc (d + C)) T (on-left d {u} {C} u≤C) p)))
      same : (d + u) + (C - u) ≡ d + C
      same = trans (assoc d u (C - u)) (cong (d +_) (and-rest u C u≤C))
      by : (Σ Nat λ R′ → R ≡ suc u + R′) → Short T (C - u) (settled h (R - u) y)
      by (R′ , i) = subst (Short T (C - u)) (sym (trans (cong (λ q → settled h q y) (trans (cong (_- u) i′) (drop u (suc R′))))
          (cut-goes-on h R′ y (cut-when goes (≤-trans (suc (d + u)) (suc (d + C)) N (on-left d {u} {C} u≤C) q)))))
        (d + u , (goes , (trans (assoc d u (suc R′)) (trans (cong (d +_) (sym i′)) e) , (subst (λ m → suc m ≤ T) (sym same) p , subst (λ m → suc m ≤ N) (sym same) q))))
        where
        i′ : R ≡ u + suc R′
        i′ = trans i (sym (+-suc u R′))
    step-stuck (page _)    (client T C (replaying h r x)) f = f
    step-stuck (move-to h) (client T C (replaying _ r x)) (d , (_ , (_ , (p , q)))) =
      short-begun h T C (≤-trans (suc C) (suc (d + C)) T (up d C) p) (≤-trans (suc C) (suc (d + C)) N (up d C) q)

    stuck-after : (es : List Event) (c : Client A) → Stuck c → Stuck (after-all build first s es c)
    stuck-after []       c f = f
    stuck-after (e ∷ es) c f = stuck-after es (next e c) (step-stuck e c f)

    only-replaying : (c : Client A) → Stuck c → Replaying c
    only-replaying (client _ _ (replaying _ _ _)) f = tt

  -- Credit for less than the number and less than the search: neither a page nor a refusal,
  -- whatever the events. So the credit in `comes-there` and `finds-out` can't be smaller.
  undecided : (h : Keeping) (T C : Nat) → suc C ≤ T → suc C ≤ N → (es : List Event) → Replaying (after-all build first s es (begun build first s h T C))
  undecided h T C p q es = only-replaying (after-all build first s es (begun build first s h T C)) (stuck-after es (begun build first s h T C) (short-begun h T C p q))
