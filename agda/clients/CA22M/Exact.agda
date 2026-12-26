{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA22M, what the client shows. Two readers say it, which know nothing of stores,
-- moves or replays: `Reading` for a number that the search has, and `hopeless` for a larger
-- one. For every tree, first limit, store and list of events:
--
--   `as-read`    from a number up to the whole search, each page, number and status is that
--                of one search on the list that never stopped (`expected`);
--   `overrun`    from a larger number no page is ever shown. It is missing until the calls
--                have made all transitions of the search, and then there is no such number;
--   `in-parts`, `overrun-in-parts`   only the sum of the allowances matters;
--   `holds`, `same-origins`  the session that the client holds belongs to its number, and at
--                equal places two such sessions serve answers of one certified origin,
--                whatever stores, moves and calls led there.
module CA22M.Exact where

open import Kics.Base
open import Kics.Bag using (sym; trans; cong; subst)
open import Kics.Runtime
open import Agda.Builtin.Nat using (_-_; _<_)
open import Meaning.Demand using (Val)
open import CA10J.Linked
open import CA11F.Machine using (Item; item; length)
open import CA14G.Machine using (module Keep)
open import CA14G.Demand using (asked; ask-is; used)
open import CA11J.Rounds
open import CA11J.RoundsStores hiding (serve-on)
open import CA11J.RoundsStoresCertified
open import CA18A.Occurrences using (place)
open import CA19I.Stores
open import CA19J.Runs hiding (≤-both)
open import CA20J.Checkpoint using (all-of-it; at-most-all; real)
open import CA20J.Remaining using (Ends; ends; Ends-once; Left; one-left; serve-ends)
open import CA21A.Counting
open import CA21A.Exact using (same-reply-in; same-count-in; same-replies-in; same-next)
open import CA21B.Exact using (spent-++)
open import CA21D.Checking using (smaller)
open import CA22M.Client
open Keep using (Search; search′; state; still; advance; opened)

private variable
  A S : Set

------------------------------------------------------------------------
-- Numbers

least : Nat → Nat → Nat
least zero    b       = zero
least (suc a) zero    = zero
least (suc a) (suc b) = suc (least a b)

private
  smaller-is : (a b : Nat) → smaller a b ≡ least a b
  smaller-is zero    zero    = refl
  smaller-is zero    (suc b) = refl
  smaller-is (suc a) zero    = refl
  smaller-is (suc a) (suc b) = trans (up a b) (cong suc (smaller-is a b))
    where
    up : (a b : Nat) → smaller (suc a) (suc b) ≡ suc (smaller a b)
    up a b with a < b
    ... | true  = refl
    ... | false = refl

  assoc : (a b c : Nat) → (a + b) + c ≡ a + (b + c)
  assoc zero    b c = refl
  assoc (suc a) b c = cong suc (assoc a b c)

  cancel : (a : Nat) {b c : Nat} → a + b ≡ a + c → b ≡ c
  cancel zero    e = e
  cancel (suc a) e = cancel a (cong (_- 1) e)

  cancel-≤ : (a : Nat) {b c : Nat} → a + b ≤ a + c → b ≤ c
  cancel-≤ zero    p = p
  cancel-≤ (suc a) p = cancel-≤ a p

  least-≤ : (w R L : Nat) → R ≤ L → least (least w R) L ≡ least w R
  least-≤ zero    R       L       p = refl
  least-≤ (suc w) zero    L       p = refl
  least-≤ (suc w) (suc R) (suc L) p = cong suc (least-≤ w R L p)

  least-over : (w L c : Nat) → least (least w (L + c)) L ≡ least w L
  least-over zero    L       c = refl
  least-over (suc w) zero    zero    = refl
  least-over (suc w) zero    (suc c) = refl
  least-over (suc w) (suc L) c = cong suc (least-over w L c)

  minus-least : (w R : Nat) → R - least w R ≡ R - w
  minus-least zero    R       = refl
  minus-least (suc w) zero    = refl
  minus-least (suc w) (suc R) = minus-least w R

  over-least : (w L c : Nat) → (L + c) - least w L ≡ (L - w) + c
  over-least zero    L       c = refl
  over-least (suc w) zero    c = refl
  over-least (suc w) (suc L) c = over-least w L c

  least-and-rest : (w L : Nat) → least w L + (L - w) ≡ L
  least-and-rest zero    L       = refl
  least-and-rest (suc w) zero    = refl
  least-and-rest (suc w) (suc L) = cong suc (least-and-rest w L)

  minus-+ : (a b c : Nat) → (a - b) - c ≡ a - (b + c)
  minus-+ a       zero    c       = refl
  minus-+ zero    (suc b) zero    = refl
  minus-+ zero    (suc b) (suc c) = refl
  minus-+ (suc a) (suc b) c       = minus-+ a b c

sum : List Nat → Nat
sum []       = 0
sum (w ∷ ws) = w + sum ws

------------------------------------------------------------------------
-- A request for as many answers as transitions uses its quota, or all that is left

private
  enough : (t : Tree A) (k q : Nat) → q ≤ k → q ≤ still t k
  enough (ret _)        k q p = p
  enough (choice _ _ _) k q p = ≤-suc q k p
  enough fail           k q p = ≤-suc q k p

  ask-all : (k q L : Nat) (s : Search A) → q ≤ k → Ends L s → used (ask-is by-one k q s) ≡ least q L
  ask-all zero    zero    L       s                                       p e       = refl
  ask-all (suc k) zero    L       s                                       p e       = refl
  ask-all (suc k) (suc q) zero    (search′ g (state vs [] []))            p e       = refl
  ask-all (suc k) (suc q) (suc L) (search′ g (state vs [] []))            p (() , _)
  ask-all (suc k) (suc q) zero    (search′ g (state vs [] (_ ∷ _)))       p ()
  ask-all (suc k) (suc q) zero    (search′ g (state vs (_ ∷ _) _))        p ()
  ask-all (suc k) (suc q) (suc L) (search′ g (state vs [] ws@(_ ∷ _)))    p (_ , e)
    with ask-is by-one (suc k) q (search′ (by-one g) (state vs (opened g ws []) [])) | ask-all (suc k) q L (search′ (by-one g) (state vs (opened g ws []) [])) (≤-suc q k p) e
  ... | asked u _ _ (inl _) | h = cong suc h
  ... | asked u _ _ (inr _) | h = cong suc h
  ask-all (suc k) (suc q) (suc L) (search′ g (state vs (item n δ t ∷ i) ws)) p (_ , e)
    with ask-is by-one (still t k) q (search′ g (advance vs ws n δ t i)) | ask-all (still t k) q L (search′ g (advance vs ws n δ t i)) (enough t k q p) e
  ... | asked u _ _ (inl _) | h = cong suc h
  ... | asked u _ _ (inr _) | h = cong suc h

  whole-uses : (m L : Nat) (y : Session A) → Left L y → used-by (whole m) y ≡ least m L
  whole-uses m L y = ask-all m m L (resumed y) (≤-refl m)

------------------------------------------------------------------------
-- What a client should see. These readers have the list store's own session after so many
-- transitions, and go through no replay.

told : Nat → Shown A
told zero    = there
told (suc m) = missing (suc m)

-- R are missing of the number T, and y is what is left after T.
expected : List Event → (R T : Nat) → Session A → List (Shown A)
expected []                R       T y = []
expected (allow w ∷ es)    R       T y = told (R - w) ∷ expected es (R - w) T y
expected (page r ∷ es)     zero    T y = answered (fst (more r y)) (T + used-by r y) (state-of (snd (more r y))) ∷ expected es zero (T + used-by r y) (snd (more r y))
expected (page r ∷ es)     (suc m) T y = missing (suc m) ∷ expected es (suc m) T y
expected (move-to h ∷ es)  R       T y = told T ∷ expected es T T y

-- The number is suc g more than the N transitions of the search, and L of those are still to
-- be made. After the last one nothing helps any more.
unmet : (g L : Nat) → Shown A
unmet g zero    = no-such-number
unmet g (suc l) = missing (suc l + suc g)

left-by : (N : Nat) → Event → Nat → Nat
left-by N (allow w)   L       = L - w
left-by N (page r)    L       = L
left-by N (move-to h) zero    = zero
left-by N (move-to h) (suc l) = N

hopeless : (N g : Nat) → List Event → Nat → List (Shown A)
hopeless N g []       L = []
hopeless N g (e ∷ es) L = unmet g (left-by N e L) ∷ hopeless N g es (left-by N e L)

client-of : Step A → Client A
client-of (_ then c) = c

-- The client after some events.
module _ (build : S → Tree A) (first : Nat) (s : S) where

  next : Event → Client A → Client A
  next e c = client-of (step build first s e c)

  after-all : List Event → Client A → Client A
  after-all []       c = c
  after-all (e ∷ es) c = after-all es (next e c)

------------------------------------------------------------------------
-- A session of either store after d transitions of one search

module _ (first : Nat) (t : Tree A) where

  private
    x₀ = by-rounds first t
    N  = all-of-it first t

    begin : (h : Keeping) → SessionIn h A
    begin h = by-rounds-in h first t

  -- What the list has left after d transitions.
  left-after : Nat → Session A
  left-after d = snd (stepped d x₀)

  -- Some requests lead there. They are the calls of a check, pages, or both.
  record At (h : Keeping) (d : Nat) (x : SessionIn h A) : Set where
    constructor by-way-of
    field
      way   : List Request
      is    : x ≡ snd (serve-in h way (begin h))
      spends : spent way x₀ ≡ d
  open At public

  at-start : (h : Keeping) → At h 0 (begin h)
  at-start h = by-way-of [] refl refl

  private
    list-is : {h : Keeping} {d : Nat} {x : SessionIn h A} (a : At h d x) → snd (serve (way a) x₀) ≡ left-after d
    list-is (by-way-of rs _ refl) = cong snd (serve-is rs x₀)

    alike-at : {h : Keeping} {d : Nat} {x : SessionIn h A} → At h d x → Alike h x (left-after d)
    alike-at {h} a@(by-way-of rs refl _) = subst (Alike h _) (list-is a) (snd (serve-alike h rs _ _ (opened-alike-in h first t)))

    state-at : {h : Keeping} {d : Nat} {x : SessionIn h A} → At h d x → state-in h x ≡ state-of (left-after d)
    state-at {h} {d} {x} a = state-alike h x (left-after d) (alike-at a)

    within-all : {h : Keeping} {d : Nat} {x : SessionIn h A} → At h d x → d ≤ N
    within-all (by-way-of rs _ e) = subst (_≤ N) e (at-most-all first t rs)

    -- What is left of it.
    rest-at : {h : Keeping} {d : Nat} {x : SessionIn h A} → At h d x → Σ Nat λ L → Left L (left-after d) × (d + L ≡ N)
    rest-at a@(by-way-of rs _ refl) =
      let L , e = ends (resumed (snd (serve rs x₀))) in
      L , (subst (Left L) (list-is a) e , Ends-once _ _ (resumed x₀) (serve-ends rs L x₀ e) (snd (ends (resumed x₀))))

    one-more : (h : Keeping) (rs : List Request) (r : Request) (x : SessionIn h A) → snd (serve-in h (rs ++ r ∷ []) x) ≡ snd (more-in h r (snd (serve-in h rs x)))
    one-more h []       r x = refl
    one-more h (q ∷ rs) r x = one-more h rs r (snd (more-in h q x))

    counted-left : (h : Keeping) (rs : List Request) → left-in (serve-counted-in h rs (begin h)) ≡ snd (serve-in h rs (begin h))
    counted-left h rs = trans (lefts (serve-counted-in h rs (begin h))) (cong snd (same-replies-in h rs (begin h)))
      where
      lefts : (r : ReplyIn h A) → left-in r ≡ snd (uncounted-in r)
      lefts (reply-in _ _ _) = refl

  -- One counted request: the list's page and number, and again such a session.
  record Turn (h : Keeping) (d : Nat) (r : Request) (a : ReplyIn h A) : Set where
    field
      its-page   : answers-in a ≡ fst (more r (left-after d))
      its-number : transitions-in a ≡ used-by r (left-after d)
      its-state  : state-in h (left-in a) ≡ state-of (snd (more r (left-after d)))
      goes-to    : At h (d + used-by r (left-after d)) (left-in a)
  open Turn

  left-later : (d : Nat) (r : Request) → left-after (d + used-by r (left-after d)) ≡ snd (more r (left-after d))
  left-later d r = trans (cong snd (stepped-+ d (used-by r (left-after d)) x₀)) (sym (cong snd (more-is-stepped r (left-after d))))

  turn : {h : Keeping} {d : Nat} {x : SessionIn h A} (r : Request) → At h d x → Turn h d r (more-counted-in h r x)
  turn {h} {d} {x} r a@(by-way-of rs refl spends) = record
    { its-page = trans (firsts reply) (trans (cong fst same) (fst alike-then))
    ; its-number = trans number (cong (used-by r) (trans (serve-is-list rs) (list-is a)))
    ; its-state = trans (cong (state-in h) (trans (lefts reply) (cong snd same))) (state-alike h _ _ (snd alike-then))
    ; goes-to = by-way-of (rs ++ r ∷ []) (trans (lefts reply) (trans (cong snd same) (sym (one-more h rs r (begin h)))))
        (trans (spent-++ rs (r ∷ []) x₀) (sums spends (trans (+-zero _) (cong (used-by r) (list-is a)))))
    }
    where
    reply = more-counted-in h r x
    same = same-reply-in h r x
    alike-then = more-alike h r x (left-after d) (alike-at a)
    firsts : (m : ReplyIn h A) → answers-in m ≡ fst (uncounted-in m)
    firsts (reply-in _ _ _) = refl
    lefts : (m : ReplyIn h A) → left-in m ≡ snd (uncounted-in m)
    lefts (reply-in _ _ _) = refl
    sums : {a b c d : Nat} → a ≡ b → c ≡ d → a + c ≡ b + d
    sums refl refl = refl
    serve-is-list : (rs : List Request) → snd (serve-in list rs x₀) ≡ snd (serve rs x₀)
    serve-is-list rs = snd (serve-alike list rs x₀ x₀ refl)
    number : transitions-in reply ≡ used-by r (snd (serve-in list rs x₀))
    number = trans (cong (λ y → transitions-in (more-counted-in h r y)) (sym (counted-left h rs)))
      (trans (same-next first t h list rs r) (trans (same-count-in list r _) (cong (used-by r) (counted-left list rs))))

  ----------------------------------------------------------------------
  -- One call of the check, at a session with L transitions left

  private
    cut-if : {L l : Nat} {y : Session A} → Left L y → L ≡ suc l → state-of y ≡ cut
    cut-if (c , _) refl = c

    cut-with : (n q : Nat) (y : Session A) → Left n y → suc q ≤ n → state-of y ≡ cut
    cut-with (suc n) q y (c , _) p = c

    over-if : {L : Nat} {y : Session A} → Left L y → L ≡ zero → state-of y ≡ exhausted
    over-if e refl = e

    called-is : (h : Keeping) (T R n : Nat) (a : ReplyIn h A) → transitions-in a ≡ n → called h T R a ≡ settled h T (R - n) (left-in a)
    called-is h T R n (reply-in _ x .n) refl = refl

    settled-cut : (h : Keeping) (T R : Nat) (x : SessionIn h A) → (R ≡ zero) ⊎ (state-in h x ≡ cut) → settled h T R x ≡ client h T R x
    settled-cut h T zero    x e       = refl
    settled-cut h T (suc r) x (inr e) with state-in h x
    settled-cut h T (suc r) x (inr refl) | .cut = refl

    settled-over : (h : Keeping) (T R r : Nat) (x : SessionIn h A) → R ≡ suc r → state-in h x ≡ exhausted → settled h T R x ≡ refused
    settled-over h T .(suc r) r x refl e with state-in h x
    settled-over h T .(suc r) r x refl refl | .exhausted = refl

    -- What the call leaves: the transitions it used, and the rest.
    leaves : (d w L m : Nat) → Left L (left-after d) → used-by (whole m) (left-after d) ≡ least w L → Left (L - w) (snd (more (whole m) (left-after d)))
    leaves d w L m e u =
      let n , f = ends (resumed (snd (more (whole m) (left-after d)))) in
      subst (λ n → Left n (snd (more (whole m) (left-after d))))
        (cancel (least w L) (trans (trans (cong (_+ n) (sym u)) (Ends-once _ _ (resumed (left-after d)) (one-left (whole m) n (left-after d) f) e)) (sym (least-and-rest w L)))) f

  ----------------------------------------------------------------------
  -- The two situations of a client

  -- R are missing of a number T that the search has.
  data Right (T : Nat) : Nat → Client A → Set where
    arrived : {h : Keeping} {x : SessionIn h A} → At h T x → Right T zero (ready h T x)
    onward  : {h : Keeping} {d r : Nat} {x : SessionIn h A} → At h d x → d + suc r ≡ T → T ≤ N → Right T (suc r) (checking h T r x)

  -- The number is suc g too large, and L transitions of the search are left.
  data Wrong (g : Nat) : Nat → Client A → Set where
    known   : Wrong g zero refused
    unknown : {h : Keeping} {d l r : Nat} {x : SessionIn h A} → At h d x → d + suc l ≡ N → suc r ≡ suc l + suc g → Wrong g (suc l) (checking h (N + suc g) r x)

  private
    right-client : {h : Keeping} {d : Nat} {x : SessionIn h A} (T R : Nat) → At h d x → d + R ≡ T → T ≤ N → Right T R (client h T R x)
    right-client {h} {d} {x} T zero    a e p = arrived (subst (λ d → At h d x) (trans (sym (+-zero d)) e) a)
    right-client             T (suc r) a e p = onward a e p

    right-verdict : {T R : Nat} {c : Client A} → Right T R c → verdict c ≡ told R
    right-verdict (arrived _)    = refl
    right-verdict (onward _ _ _) = refl

    wrong-verdict : {g L : Nat} {c : Client A} → Wrong g L c → verdict c ≡ unmet g L
    wrong-verdict known            = refl
    wrong-verdict (unknown _ _ e) = cong missing e

    right-call : {h : Keeping} {d T r : Nat} {x : SessionIn h A} (w : Nat) → At h d x → d + suc r ≡ T → T ≤ N
               → Right T (suc r - w) (called h T (suc r) (more-counted-in h (whole (smaller w (suc r))) x))
    right-call {h} {d} {T} {r} {x} w a e p with rest-at a
    ... | L , (f , g) = subst (Right T (suc r - w)) (sym is-client) (right-client T (suc r - w) (goes-to k) sum-is p)
      where
      R = suc r
      m = smaller w R
      y = left-after d
      k = turn (whole m) a
      R≤L : R ≤ L
      R≤L = cancel-≤ d (subst (_≤ d + L) (sym e) (subst (T ≤_) (sym g) p))
      uses : used-by (whole m) y ≡ least w R
      uses = trans (whole-uses m L y f) (trans (cong (λ m → least m L) (smaller-is w R)) (least-≤ w R L R≤L))
      sum-is : (d + used-by (whole m) y) + (R - w) ≡ T
      sum-is = trans (cong (λ u → (d + u) + (R - w)) uses) (trans (assoc d (least w R) (R - w)) (trans (cong (d +_) (least-and-rest w R)) e))
      still-some : (R - w ≡ zero) ⊎ (state-in h (left-in (more-counted-in h (whole m) x)) ≡ cut)
      still-some with R - w | least-and-rest w R | ends (resumed (snd (more (whole m) y)))
      ... | zero  | _ | _ = inl refl
      ... | suc q | i | n , j = inr (trans (its-state k) (cut-with n q _ j (cancel-≤ (least w R) (subst (_≤ least w R + n) (sym i) (subst (R ≤_) (sym all) R≤L)))))
        where
        all : least w R + n ≡ L
        all = trans (cong (_+ n) (sym uses)) (Ends-once _ _ (resumed y) (one-left (whole m) n y j) f)
      is-client : called h T R (more-counted-in h (whole m) x) ≡ client h T (R - w) (left-in (more-counted-in h (whole m) x))
      is-client = trans (called-is h T R (least w R) (more-counted-in h (whole m) x) (trans (its-number k) uses))
        (trans (cong (λ q → settled h T q (left-in (more-counted-in h (whole m) x))) (minus-least w R)) (settled-cut h T (R - w) _ still-some))

    wrong-call : {h : Keeping} {d g l r : Nat} {x : SessionIn h A} (w : Nat) → At h d x → d + suc l ≡ N → suc r ≡ suc l + suc g
               → Wrong g (suc l - w) (called h (N + suc g) (suc r) (more-counted-in h (whole (smaller w (suc r))) x))
    wrong-call {h} {d} {g} {l} {r} {x} w a e j with rest-at a
    ... | L′ , (f′ , i) = subst (Wrong g (L - w)) (sym (called-is h T R (least w L) a′ (trans (its-number k) uses))) (by (L - w) refl)
      where
      L = suc l
      R = suc r
      T = N + suc g
      m = smaller w R
      y = left-after d
      a′ = more-counted-in h (whole m) x
      k = turn (whole m) a
      f : Left L y
      f = subst (λ L → Left L y) (cancel d (trans i (sym e))) f′
      uses : used-by (whole m) y ≡ least w L
      uses = trans (whole-uses m L y f) (trans (cong (λ m → least m L) (trans (smaller-is w R) (cong (least w) j))) (least-over w L (suc g)))
      then-left : Left (L - w) (snd (more (whole m) y))
      then-left = leaves d w L m f uses
      too-many : R - least w L ≡ (L - w) + suc g
      too-many = trans (cong (_- least w L) j) (over-least w L (suc g))
      by : (q : Nat) → L - w ≡ q → Wrong g q (settled h T (R - least w L) (left-in a′))
      by zero    q = subst (Wrong g zero) (sym (settled-over h T (R - least w L) g (left-in a′) (trans too-many (cong (_+ suc g) q)) (trans (its-state k) (over-if then-left q)))) known
      by (suc l′) q = subst (Wrong g (suc l′)) (sym (trans (cong (λ R → settled h T R (left-in a′)) (trans too-many (cong (_+ suc g) q))) (settled-cut h T (suc l′ + suc g) (left-in a′) (inr (trans (its-state k) (cut-if then-left q))))))
        (unknown (goes-to k) (trans (cong (λ u → (d + u) + suc l′) uses) (trans (assoc d (least w L) (suc l′)) (trans (cong (d +_) (trans (cong (least w L +_) (sym q)) (least-and-rest w L))) e))) refl)

    has-some : Σ Nat λ n → N ≡ suc n
    has-some with all-of-it first t | snd (ends (resumed x₀))
    ... | zero  | ()
    ... | suc n | _ = n , refl

  wrong-start : {g : Nat} (h : Keeping) → Wrong g N (client h (N + suc g) (N + suc g) (begin h))
  wrong-start {g} h = by N refl
    where
    by : (n : Nat) → N ≡ n → Wrong g n (client h (N + suc g) (n + suc g) (begin h))
    by zero    e = ⊥-elim (none (trans (sym e) (snd has-some)))
      where
      none : {n : Nat} → zero ≡ suc n → ⊥
      none ()
    by (suc n) e = unknown (at-start h) (sym e) refl

  ----------------------------------------------------------------------
  -- Event by event

  module _ (build : S → Tree A) (s : S) (same : build s ≡ t) where

    private
      start-is : (h : Keeping) (T : Nat) → from-number build first s h T ≡ client h T T (begin h)
      start-is h T = cong (λ t → client h T T (by-rounds-in h first t)) same

      go  = show-all build first s
      go′ = show-then build first s

    right-runs : (es : List Event) {R T : Nat} {c : Client A} → Right T R c → go es c ≡ expected es R T (left-after T)
    right-seen : (es : List Event) {R T : Nat} {c : Client A} → Right T R c → go′ es (seen c) ≡ told R ∷ expected es R T (left-after T)
    right-seen es {R} {T} g = trans (cong (_∷ go es _) (right-verdict g)) (cong (told R ∷_) (right-runs es g))
    right-runs []               g               = refl
    right-runs (allow w ∷ es) {T = T} (arrived a) = trans (right-seen es (arrived a)) (cong (λ m → told m ∷ expected es m T (left-after T)) (sym (nothing-less w)))
      where
      nothing-less : (w : Nat) → zero - w ≡ zero
      nothing-less zero    = refl
      nothing-less (suc w) = refl
    right-runs (allow w ∷ es)   (onward a e p)  = right-seen es (right-call w a e p)
    right-runs (page r ∷ es) {T = T} (arrived {h} {x} a) = by (more-counted-in h r x) (turn r a)
      where
      y = left-after T
      by : (m : ReplyIn h A) → Turn h T r m → go′ es (turned h T m) ≡ answered (fst (more r y)) (T + used-by r y) (state-of (snd (more r y))) ∷ expected es zero (T + used-by r y) (snd (more r y))
      by (reply-in .(fst (more r y)) z .(used-by r y)) record { its-page = refl ; its-number = refl ; its-state = q ; goes-to = b } =
        trans (cong (λ st → answered (fst (more r y)) (T + used-by r y) st ∷ go es (ready h (T + used-by r y) z)) q)
          (cong (answered (fst (more r y)) (T + used-by r y) (state-of (snd (more r y))) ∷_) (trans (right-runs es (arrived b)) (cong (expected es zero (T + used-by r y)) (left-later T r))))
    right-runs (page r ∷ es)    g@(onward _ _ _) = right-seen es g
    right-runs (move-to h ∷ es) {T = T} (arrived a)    = trans (cong (λ c → go′ es (seen c)) (start-is h T)) (right-seen es (right-client T T (at-start h) refl (within-all a)))
    right-runs (move-to h ∷ es) {T = T} (onward _ _ p) = trans (cong (λ c → go′ es (seen c)) (start-is h T)) (right-seen es (right-client T T (at-start h) refl p))

    wrong-runs : (es : List Event) {g L : Nat} {c : Client A} → Wrong g L c → go es c ≡ hopeless N g es L
    wrong-seen : (es : List Event) {g L : Nat} {c : Client A} → Wrong g L c → go′ es (seen c) ≡ unmet g L ∷ hopeless N g es L
    wrong-seen es {g} {L} i = trans (cong (_∷ go es _) (wrong-verdict i)) (cong (unmet g L ∷_) (wrong-runs es i))
    wrong-runs []               i               = refl
    wrong-runs (allow zero ∷ es)    known       = wrong-seen es known
    wrong-runs (allow (suc w) ∷ es) known       = wrong-seen es known
    wrong-runs (allow w ∷ es)   (unknown a e j) = wrong-seen es (wrong-call w a e j)
    wrong-runs (page r ∷ es)    known           = wrong-seen es known
    wrong-runs (page r ∷ es)    i@(unknown _ _ _) = wrong-seen es i
    wrong-runs (move-to h ∷ es) known           = wrong-seen es known
    wrong-runs (move-to h ∷ es) {g} (unknown _ _ _) = trans (cong (λ c → go′ es (seen c)) (start-is h (N + suc g))) (wrong-seen es (wrong-start h))

    -- The client itself stays in the first situation, with some number.
    right-next : (e : Event) {R T : Nat} {c : Client A} → Right T R c → Σ Nat λ T′ → Σ Nat λ R′ → Right T′ R′ (next build first s e c)
    right-next (allow w)   (arrived a)     = _ , (_ , arrived a)
    right-next (allow w)   (onward a e p)  = _ , (_ , right-call w a e p)
    right-next (page r) {T = T} (arrived {h} {x} a) = _ , (_ , by (more-counted-in h r x) (turn r a))
      where
      by : (m : ReplyIn h A) → Turn h T r m → Right (T + used-by r (left-after T)) zero (client-of (turned h T m))
      by (reply-in vs z .(used-by r (left-after T))) record { its-number = refl ; goes-to = b } = arrived b
    right-next (page r)    g@(onward _ _ _) = _ , (_ , g)
    right-next (move-to h) (arrived a)     = _ , (_ , subst (Right _ _) (sym (start-is h _)) (right-client _ _ (at-start h) refl (within-all a)))
    right-next (move-to h) (onward _ _ p)  = _ , (_ , subst (Right _ _) (sym (start-is h _)) (right-client _ _ (at-start h) refl p))

    right-after : (es : List Event) {R T : Nat} {c : Client A} → Right T R c → Σ Nat λ T′ → Σ Nat λ R′ → Right T′ R′ (after-all build first s es c)
    right-after []       g = _ , (_ , g)
    right-after (e ∷ es) g = right-after es (snd (snd (right-next e g)))

------------------------------------------------------------------------
-- What a client is told

module _ (build : S → Tree A) (first : Nat) (s : S) where

  private
    t  = build s
    x₀ = by-rounds first t
    N  = all-of-it first t
    shows : Keeping → Nat → List Event → List (Shown A)
    shows h T es = show-all build first s es (from-number build first s h T)

  private
    begins-right : (h : Keeping) (T : Nat) → T ≤ N → Right first t T T (from-number build first s h T)
    begins-right h zero    p = arrived (at-start first t h)
    begins-right h (suc r) p = onward (at-start first t h) refl p

  -- From any number that the search has. The store isn't on the right.
  as-read : (h : Keeping) (T : Nat) → T ≤ N → (es : List Event) → shows h T es ≡ expected es T T (left-after first t T)
  as-read h T p es = right-runs first t build s refl es (begins-right h T p)

  -- A history of the public search, on either store, with its number: what comes is what
  -- comes after that history.
  after-history : (h : Keeping) (rs : List Request) (es : List Event) → shows h (spent rs x₀) es ≡ expected es (spent rs x₀) (spent rs x₀) (snd (serve rs x₀))
  after-history h rs es = trans (as-read h (spent rs x₀) (at-most-all first t rs) es) (cong (expected es (spent rs x₀) (spent rs x₀)) (sym (cong snd (serve-is rs x₀))))

  -- Whatever was done, the session that it holds belongs to the number that it holds. With
  -- `same-origins` its pages have the origins of any other client at that number.
  holds : (h : Keeping) (T : Nat) → T ≤ N → (es : List Event) {h′ : Keeping} {T′ : Nat} {x : SessionIn h′ A}
        → after-all build first s es (from-number build first s h T) ≡ ready h′ T′ x → At first t h′ T′ x
  holds h T p es e = subst Belongs e (at (snd (snd (right-after first t build s refl es (begins-right h T p)))))
    where
    Belongs : Client A → Set
    Belongs (ready h T x) = At first t h T x
    Belongs _             = ⊤
    at : {T R : Nat} {c : Client A} → Right first t T R c → Belongs c
    at (arrived a)    = a
    at (onward _ _ _) = tt

  overrun : (h : Keeping) (g : Nat) (es : List Event) → shows h (N + suc g) es ≡ hopeless N g es N
  overrun h g es = wrong-runs first t build s refl es (wrong-start first t h)

------------------------------------------------------------------------
-- Calls of the check alone

calls : List Nat → List Event
calls []       = []
calls (w ∷ ws) = allow w ∷ calls ws

-- What they are answered, when each is told by f.
countdown : (Nat → Shown A) → List Nat → Nat → List (Shown A)
countdown f []       R = []
countdown f (w ∷ ws) R = f (R - w) ∷ countdown f ws (R - w)

private
  after-sum : (f : Nat → List (Shown A)) (R w : Nat) (ws : List Nat) → f ((R - w) - sum ws) ≡ f (R - sum (w ∷ ws))
  after-sum f R w ws = cong f (minus-+ R w (sum ws))

in-parts : (ws : List Nat) (es : List Event) (R T : Nat) (y : Session A) → expected (calls ws ++ es) R T y ≡ countdown told ws R ++ expected es (R - sum ws) T y
in-parts []       es R T y = refl
in-parts (w ∷ ws) es R T y = cong (told (R - w) ∷_) (trans (in-parts ws es (R - w) T y) (cong (countdown told ws (R - w) ++_) (after-sum (λ R → expected es R T y) R w ws)))

overrun-in-parts : (N g : Nat) (ws : List Nat) (es : List Event) (L : Nat) → hopeless {A = A} N g (calls ws ++ es) L ≡ countdown (unmet g) ws L ++ hopeless N g es (L - sum ws)
overrun-in-parts N g []       es L = refl
overrun-in-parts N g (w ∷ ws) es L = cong (unmet g (L - w) ∷_) (trans (overrun-in-parts N g ws es (L - w)) (cong (countdown (unmet g) ws (L - w) ++_) (after-sum (hopeless N g es) L w ws)))

-- No page is ever shown for a number that is too large.
Without-page : List (Shown A) → Set
Without-page []                       = ⊤
Without-page (answered _ _ _ ∷ _)     = ⊥
Without-page (there ∷ _)              = ⊥
Without-page (missing _ ∷ os)         = Without-page os
Without-page (no-such-number ∷ os)    = Without-page os

no-page : (N g : Nat) (es : List Event) (L : Nat) → Without-page (hopeless {A = A} N g es L)
no-page N g []       L = tt
no-page N g (e ∷ es) L with left-by N e L
... | zero  = no-page N g es zero
... | suc l = no-page N g es (suc l)

------------------------------------------------------------------------
-- Certified origins

module _ (p : Linked) (first : Nat) where

  private
    t = shape p

    as-long : {h h′ : Keeping} {d : Nat} {x : SessionIn h (Val (ty p))} {x′ : SessionIn h′ (Val (ty p))} (a : At first t h d x) (a′ : At first t h′ d x′) (qs qs′ : List Request)
            → length (page₁ h p first (way a) qs) ≡ length (page₁ h′ p first (way a′) qs′)
    as-long a a′ qs qs′ = cong length (trans (delivered a) (sym (delivered a′)))
      where
      delivered : {h : Keeping} {d : Nat} {x : SessionIn h (Val (ty p))} (a : At first t h d x) → fst (serve-in h (way a) (by-rounds-in h first t)) ≡ fst (stepped d (by-rounds first t))
      delivered {h} (by-way-of rs _ refl) = trans (fst (serve-alike h rs _ _ (opened-alike-in h first t))) (cong fst (serve-is rs (by-rounds first t)))

  -- Two sessions at one number, such as the one before a restart and the one after it. What
  -- each serves next has the same origin at the same place.
  same-origins : {h h′ : Keeping} {d : Nat} {x : SessionIn h (Val (ty p))} {x′ : SessionIn h′ (Val (ty p))} (a : At first t h d x) (a′ : At first t h′ d x′) (qs qs′ : List Request)
                 {v w : Val (ty p)} (m : v ∈ page₂ h p first (way a) qs) (n : w ∈ page₂ h′ p first (way a′) qs′)
               → place (page₂ h p first (way a) qs) m ≡ place (page₂ h′ p first (way a′) qs′) n
               → origin₂ h p first (way a) qs m ≡ origin₂ h′ p first (way a′) qs′ n
  same-origins {h} {h′} a a′ qs qs′ m n e = same-origin-on-pages p first h h′ (way a) qs (way a′) qs′ m n (sums (as-long a a′ qs qs′) e)
    where
    sums : {a b c d : Nat} → a ≡ b → c ≡ d → a + c ≡ b + d
    sums refl refl = refl
