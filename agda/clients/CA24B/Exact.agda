{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA24B, what holds of the check, for every tree, first limit, store, number and list
-- of allowances:
--
--   `stretch-is`  a stretch of any session is CA11J's counted request for as many answers
--                 as transitions, without the answers. It is nothing just when that
--                 request made fewer transitions;
--   `same`        so after every call the check is CA22M's client, which makes such
--                 requests: the session, what is missing, and the refusal;
--   `says`, `says-overrun`  what it says after each call, from the number and the length of
--                 the search alone, and so for both stores the same;
--   `as-the-list` with either store it is CA23B's check of the list, at a session alike;
--   `same-work`, `all-calls`  and makes as many transitions.
module CA24B.Exact where

open import Kics.Base
open import Kics.Bag using (sym; trans; cong; subst)
open import Kics.Runtime
open import Agda.Builtin.Nat using (_-_)
open import CA11F.Machine using (Item; item; onto)
open import CA13B.Simulation using (_∼_)
open import CA14G.Machine using (Waiting; module Keep)
open import CA11J.Rounds
open import CA11J.RoundsStores
open import CA11J.RoundsStoresCertified using (Alike; opened-alike-in; state-alike)
open import CA11J.RoundsCounted using (ReplyIn; reply-in; left-in; transitions-in; more-counted-in)
open import CA17D.Same using (_∼ʷ_; _≈_; alike; advance-alike; opened-alike)
open import CA20I.Counting using (more-counted; ask-counted; _with-unspent_; counted-from; Stopped)
open import CA20J.Checkpoint using (all-of-it)
open import CA21A.Counting using (more-countedᶜ; from-list; ask-countedᶜ; _with-restᶜ_; counted-fromᶜ; Stoppedᶜ)
open import CA21D.Checking using (smaller)
open import CA22A.Replay using (after-transitions; skip; skip-on)
open import CA22M.Client using (Client; Event; verdict; checking; ready; refused; Shown; there; missing; no-such-number; whole; called; settled; client; from-number; allow; show-all)
open import CA22M.Exact using (after-all; next; calls; told; unmet; countdown; expected; hopeless; as-read; overrun; in-parts; overrun-in-parts; left-after; sum)
open import CA23B.Forgetful as Listed using (stretch; last-step; _left-at_)
open import CA23B.Same as Listed′ using (moves; moves-on; moved; last-count; stretch-moves)
open import CA24B.Checking
open import CA11C.Compressed using (at)
import CA17D.Machine as C
import CA21D.Right as CA21D

private variable
  A S : Set

------------------------------------------------------------------------
-- The list's walk, written like `walkᶜ`. It is CA23B's `stretch`

private
  walkˡ : Nat → List (Item A) → List (Waiting A) → Maybe (Session A)
  walkˡ-on : Nat → Keep.State A → Maybe (Session A)
  walkˡ zero    ps               ws         = just (session ps ws)
  walkˡ (suc n) []               []         = nothing
  walkˡ (suc n) []               ws@(_ ∷ _) = walkˡ n (Keep.opened zero ws []) []
  walkˡ (suc n) (item k δ t ∷ p) ws         = walkˡ-on n (Keep.advance [] ws k δ t p)
  walkˡ-on n (Keep.state _ ps ws) = walkˡ n ps ws

  opaque
    unfolding after-transitions

    last-of : (n : Nat) (ps : List (Item A)) (ws : List (Waiting A)) → walkˡ (suc n) ps ws ≡ last-step (skip n ps ws)
    last-of zero    []               []         = refl
    last-of zero    []               (_ ∷ _)    = refl
    last-of zero    (item k δ t ∷ p) ws         = refl
    last-of (suc n) []               []         = refl
    last-of (suc n) []               ws@(_ ∷ _) = last-of n (Keep.opened zero ws []) []
    last-of (suc n) (item k δ t ∷ p) ws         = last-of n (Keep.now (Keep.advance [] ws k δ t p)) (Keep.later (Keep.advance [] ws k δ t p))

    is-stretch : (n : Nat) (ps : List (Item A)) (ws : List (Waiting A)) → stretch n (session ps ws) ≡ walkˡ n ps ws
    is-stretch zero    ps ws = refl
    is-stretch (suc n) ps ws = sym (last-of n ps ws)

    -- CA23B counts the transitions before the last one, and the last. Together they are the
    -- transitions of this walk.
    count-last : (n : Nat) (ps : List (Item A)) (ws : List (Waiting A)) → moves n ps ws + last-count (skip n ps ws) ≡ moves (suc n) ps ws
    count-last zero    []               []         = refl
    count-last zero    []               (_ ∷ _)    = refl
    count-last zero    (item k δ t ∷ p) ws         = refl
    count-last (suc n) []               []         = refl
    count-last (suc n) []               ws@(_ ∷ _) = cong suc (count-last n (Keep.opened zero ws []) [])
    count-last (suc n) (item k δ t ∷ p) ws         = cong suc (count-last n (Keep.now (Keep.advance [] ws k δ t p)) (Keep.later (Keep.advance [] ws k δ t p)))

    is-count : (n : Nat) (ps : List (Item A)) (ws : List (Waiting A)) → stretch-moves n (session ps ws) ≡ moves n ps ws
    is-count zero    ps ws = refl
    is-count (suc n) ps ws = count-last n ps ws

------------------------------------------------------------------------
-- The transitions that the check makes, counted along its own steps

movesᶜ : Nat → List (C.Item A) → List (C.Waiting A) → Nat
movesᶜ-on : Nat → C.State A → Nat
movesᶜ zero    ps                 ws         = zero
movesᶜ (suc n) []                 []         = zero
movesᶜ (suc n) []                 ws@(_ ∷ _) = suc (movesᶜ n (C.opened zero ws []) [])
movesᶜ (suc n) (C.item k τ t ∷ p) ws         = suc (movesᶜ-on n (C.advance [] ws k τ t p))
movesᶜ-on n (C.state _ ps ws) = movesᶜ n ps ws

moves-in : (h : Keeping) → Nat → SessionIn h A → Nat
moves-in list       n x                = stretch-moves n x
moves-in compressed n (sessionᶜ ps ws) = movesᶜ n ps ws

module _ {h : Keeping} {first : Nat} {t : Tree A} {T : Nat} where

  work : Nat → Verified h first t T → Nat
  work w (pending r x) = moves-in h (smaller w (suc r)) x
  work w _             = zero

  work-in : List Nat → Verified h first t T → Nat
  work-in []       v = zero
  work-in (w ∷ ws) v = work w v + work-in ws (go-on w v)

------------------------------------------------------------------------
-- A stretch beside CA11J's counted request, for any session

private
  -- For so many transitions: what the walk gives, how many it made, and where the request
  -- stopped with which rest of its quota.
  data Wentᶜ {A : Set} (n : Nat) : Maybe (Sessionᶜ A) → Nat → Stoppedᶜ A → Set where
    reached : {g : Nat} {vs : List A} {ps : List (C.Item A)} {ws : List (C.Waiting A)} → Wentᶜ n (just (sessionᶜ ps ws)) n (C.search′ g (C.state vs ps ws) with-restᶜ zero)
    over    : {g m r : Nat} {vs : List A} → m + suc r ≡ n → Wentᶜ n nothing m (C.search′ g (C.state vs [] []) with-restᶜ suc r)

  data Wentˡ {A : Set} (n : Nat) : Maybe (Session A) → Nat → Stopped A → Set where
    reached : {g : Nat} {vs : List A} {ps : List (Item A)} {ws : List (Waiting A)} → Wentˡ n (just (session ps ws)) n (Keep.search′ g (Keep.state vs ps ws) with-unspent zero)
    over    : {g m r : Nat} {vs : List A} → m + suc r ≡ n → Wentˡ n nothing m (Keep.search′ g (Keep.state vs [] []) with-unspent suc r)

  oneᶜ : {n m : Nat} {a : Maybe (Sessionᶜ A)} {b : Stoppedᶜ A} → Wentᶜ n a m b → Wentᶜ (suc n) a (suc m) b
  oneᶜ reached  = reached
  oneᶜ (over e) = over (cong suc e)
  oneˡ : {n m : Nat} {a : Maybe (Session A)} {b : Stopped A} → Wentˡ n a m b → Wentˡ (suc n) a (suc m) b
  oneˡ reached  = reached
  oneˡ (over e) = over (cong suc e)

  -- The answers that are held never decide what comes next, and k is enough for them all.
  asksᶜ : (k n : Nat) → n ≤ k → (vs : List A) (ps : List (C.Item A)) (ws : List (C.Waiting A))
        → Wentᶜ n (walkᶜ n ps ws) (movesᶜ n ps ws) (ask-countedᶜ k n (C.search′ zero (C.state vs ps ws)))
  asksᶜ-if : (d : Maybe Bool) (k n : Nat) → n ≤ k → (vs : List A) (ws : List (C.Waiting A)) (f : Nat) (τ : _) (i : ID) (l r : Tree A) (p : List (C.Item A))
           → Wentᶜ n (walkᶜ-on n (C.advanceC d [] ws f τ i l r p)) (movesᶜ-on n (C.advanceC d [] ws f τ i l r p)) (ask-countedᶜ k n (C.search′ zero (C.advanceC d vs ws f τ i l r p)))
  asksᶜ zero    zero    q vs ps                               ws         = reached
  asksᶜ (suc k) zero    q vs ps                               ws         = reached
  asksᶜ (suc k) (suc n) q vs []                               []         = over refl
  asksᶜ (suc k) (suc n) q vs []                               ws@(_ ∷ _) = oneᶜ (asksᶜ (suc k) n (≤-suc n k q) vs (C.opened zero ws []) [])
  asksᶜ (suc k) (suc n) q vs (C.item f τ (ret v) ∷ p)        ws         = oneᶜ (asksᶜ k n q (v ∷ vs) p ws)
  asksᶜ (suc k) (suc n) q vs (C.item f τ (choice i l r) ∷ p) ws         = oneᶜ (asksᶜ-if (at τ i) (suc k) n (≤-suc n k q) vs ws f τ i l r p)
  asksᶜ (suc k) (suc n) q vs (C.item f τ fail ∷ p)           ws         = oneᶜ (asksᶜ (suc k) n (≤-suc n k q) vs p ws)
  asksᶜ-if (just false) k n q vs ws f       τ i l r p = asksᶜ k n q vs _ ws
  asksᶜ-if (just true)  k n q vs ws f       τ i l r p = asksᶜ k n q vs _ ws
  asksᶜ-if nothing      k n q vs ws zero    τ i l r p = asksᶜ k n q vs p _
  asksᶜ-if nothing      k n q vs ws (suc f) τ i l r p = asksᶜ k n q vs _ ws

  asksˡ : (k n : Nat) → n ≤ k → (vs : List A) (ps : List (Item A)) (ws : List (Waiting A))
        → Wentˡ n (walkˡ n ps ws) (moves n ps ws) (ask-counted k n (Keep.search′ zero (Keep.state vs ps ws)))
  asksˡ-if : (d : Maybe Bool) (k n : Nat) → n ≤ k → (vs : List A) (ws : List (Waiting A)) (f : Nat) (δ : Decisions) (i : ID) (l r : Tree A) (p : List (Item A))
           → Wentˡ n (walkˡ-on n (Keep.advanceC d [] ws f δ i l r p)) (moves-on n (Keep.advanceC d [] ws f δ i l r p)) (ask-counted k n (Keep.search′ zero (Keep.advanceC d vs ws f δ i l r p)))
  asksˡ zero    zero    q vs ps                             ws         = reached
  asksˡ (suc k) zero    q vs ps                             ws         = reached
  asksˡ (suc k) (suc n) q vs []                             []         = over refl
  asksˡ (suc k) (suc n) q vs []                             ws@(_ ∷ _) = oneˡ (asksˡ (suc k) n (≤-suc n k q) vs (Keep.opened zero ws []) [])
  asksˡ (suc k) (suc n) q vs (item f δ (ret v) ∷ p)        ws         = oneˡ (asksˡ k n q (v ∷ vs) p ws)
  asksˡ (suc k) (suc n) q vs (item f δ (choice i l r) ∷ p) ws         = oneˡ (asksˡ-if (decided i δ) (suc k) n (≤-suc n k q) vs ws f δ i l r p)
  asksˡ (suc k) (suc n) q vs (item f δ fail ∷ p)           ws         = oneˡ (asksˡ (suc k) n (≤-suc n k q) vs p ws)
  asksˡ-if (just false) k n q vs ws f       δ i l r p = asksˡ k n q vs _ ws
  asksˡ-if (just true)  k n q vs ws f       δ i l r p = asksˡ k n q vs _ ws
  asksˡ-if nothing      k n q vs ws zero    δ i l r p = asksˡ k n q vs p _
  asksˡ-if nothing      k n q vs ws (suc f) δ i l r p = asksˡ k n q vs _ ws

  without : (m r : Nat) → (m + r) - r ≡ m
  without m       zero    = +0 m
    where
    +0 : (m : Nat) → m + zero ≡ m
    +0 zero    = refl
    +0 (suc m) = cong suc (+0 m)
  without m       (suc r) = trans (cong (_- suc r) (+s m r)) (without m r)
    where
    +s : (m r : Nat) → m + suc r ≡ suc (m + r)
    +s zero    r = refl
    +s (suc m) r = cong suc (+s m r)

-- A stretch of n transitions, the transitions that it made, and the reply to the request.
data Stretched (h : Keeping) {A : Set} (n : Nat) : Maybe (SessionIn h A) → Nat → ReplyIn h A → Set where
  reached : {vs : List A} {x : SessionIn h A} → Stretched h n (just x) n (reply-in vs x n)
  over    : {vs : List A} {x : SessionIn h A} {m : Nat} (r : Nat) → m + suc r ≡ n → state-in h x ≡ exhausted → Stretched h n nothing m (reply-in vs x m)

opaque
  unfolding more-countedᶜ more-counted from-list

  stretch-is : (h : Keeping) (n : Nat) (x : SessionIn h A) → Stretched h n (stretch-in h n x) (moves-in h n x) (more-counted-in h (whole n) x)
  stretch-is {A = A} list n (session ps ws) =
    subst (λ a → Stretched list n a (stretch-moves n (session ps ws)) reply) (sym (is-stretch n ps ws))
      (subst (λ m → Stretched list n (walkˡ n ps ws) m reply) (sym (is-count n ps ws)) (by (asksˡ n n (≤-refl n) [] ps ws)))
    where
    reply : ReplyIn list A
    reply = more-counted-in list (whole n) (session ps ws)
    by : {a : Maybe (Session A)} {m : Nat} {b : Stopped A} → Wentˡ n a m b → Stretched list n a m (from-list (counted-from n b))
    by reached              = reached
    by (over {m = m} {r} {vs} refl) = subst (λ u → Stretched list {A} n nothing m (reply-in (onto vs []) (session [] []) u)) (sym (without m (suc r))) (over r refl refl)
  stretch-is {A = A} compressed n (sessionᶜ ps ws) = by (asksᶜ n n (≤-refl n) [] ps ws)
    where
    by : {a : Maybe (Sessionᶜ A)} {m : Nat} {b : Stoppedᶜ A} → Wentᶜ n a m b → Stretched compressed n a m (counted-fromᶜ n b)
    by reached              = reached
    by (over {m = m} {r} {vs} refl) = subst (λ u → Stretched compressed {A} n nothing m (reply-in (onto vs []) (sessionᶜ [] []) u)) (sym (without m (suc r))) (over r refl refl)

------------------------------------------------------------------------
-- The check is CA22M's client

private
  smaller-≤ : (a b : Nat) → smaller a b ≤ b
  smaller-≤ a b with smaller-if a b
    where
    open import Agda.Builtin.Nat using (_<_)
    smaller-if : (a b : Nat) → (smaller a b ≡ b) ⊎ (smaller a b ≤ b)
    smaller-if zero    zero    = inl refl
    smaller-if zero    (suc b) = inr tt
    smaller-if (suc a) zero    = inl refl
    smaller-if (suc a) (suc b) with a < b | smaller-if a b
    ... | true  | inl e = inr (subst (_≤ b) (sym e) (≤-refl b))
    ... | true  | inr p = inr p
    ... | false | _     = inl refl
  ... | inl e = subst (_≤ b) (sym e) (≤-refl b)
  ... | inr p = p

module _ {h : Keeping} {first : Nat} {t : Tree A} {T : Nat} where

  as-client : Verified h first t T → Client A
  as-client (success x)   = ready h T x
  as-client invalid       = refused
  as-client (pending r x) = checking h T r x

  private
    settles : (R : Nat) (x : SessionIn h A) → as-client (settle {h = h} {first} {t} {T} R x) ≡ settled h T R x
    settles zero    x = refl
    settles (suc r) x with state-in h x
    ... | exhausted = refl
    ... | cut       = refl

    -- The end, before the number.
    ends-it : (m r c : Nat) (x : SessionIn h A) → state-in h x ≡ exhausted → refused ≡ settled h T (((m + suc r) + c) - m) x
    ends-it zero    r c x e with state-in h x
    ends-it zero    r c x refl | .exhausted = refl
    ends-it (suc m) r c x e = ends-it m r c x e

    split : (n R : Nat) → n ≤ R → Σ Nat λ c → R ≡ n + c
    split zero    R       p = R , refl
    split (suc n) (suc R) p = let c , e = split n R p in c , cong suc e

    one-part : (R n : Nat) → n ≤ R → {a : Maybe (SessionIn h A)} {m : Nat} {b : ReplyIn h A} → Stretched h n a m b
             → as-client (stretched-to {first = first} {t} {T} (R - n) a) ≡ called h T R b
    one-part R n p (reached {x = x})       = settles (R - n) x
    one-part R n p (over {x = x} {m} r refl e) with split n R p
    ... | c , refl = ends-it m r c x e

  module _ (build : S → Tree A) (s : S) where
    opaque
      unfolding go-on

      one-call : (w : Nat) (v : Verified h first t T) → as-client (go-on w v) ≡ next build first s (allow w) (as-client v)
      one-call w (success x)   = refl
      one-call w invalid       = refl
      one-call w (pending r x) = one-part (suc r) (smaller w (suc r)) (smaller-≤ w (suc r)) (stretch-is h (smaller w (suc r)) x)

    all-of-them : (ws : List Nat) (v : Verified h first t T) → as-client (in-calls ws v) ≡ after-all build first s (calls ws) (as-client v)
    all-of-them []       v = refl
    all-of-them (w ∷ ws) v = trans (all-of-them ws (go-on w v)) (cong (after-all build first s (calls ws)) (one-call w v))

------------------------------------------------------------------------
-- What the check says after each call, and what comes later

module _ {h : Keeping} {first : Nat} {t : Tree A} {T : Nat} where

  -- The place itself, that it can't be, or how many transitions are missing.
  verdict-of : Verified h first t T → Shown A
  verdict-of (success _)   = there
  verdict-of invalid       = no-such-number
  verdict-of (pending r _) = missing (suc r)

  -- After each of these calls.
  said : List Nat → Verified h first t T → List (Shown A)
  said []       v = []
  said (w ∷ ws) v = verdict-of (go-on w v) ∷ said ws (go-on w v)

private
  +-zero : (m : Nat) → m + zero ≡ m
  +-zero zero    = refl
  +-zero (suc m) = cong suc (+-zero m)

  ++-[] : (xs : List A) → xs ++ [] ≡ xs
  ++-[] []       = refl
  ++-[] (x ∷ xs) = cong (x ∷_) (++-[] xs)

  rest-of : (xs : List A) {ys zs : List A} → xs ++ ys ≡ xs ++ zs → ys ≡ zs
  rest-of []       e = e
  rest-of (x ∷ xs) e = rest-of xs (cong rest e)
    where
    rest : List _ → List _
    rest []       = []
    rest (_ ∷ ys) = ys

module _ (build : S → Tree A) (first : Nat) (s : S) (h : Keeping) (T : Nat) where

  -- What the client shows that goes on from such a check.
  shows : List Event → Verified h first (build s) T → List (Shown A)
  shows es v = show-all build first s es (as-client v)

  private
    N = all-of-it first (build s)

    v₀ : Verified h first (build s) T
    v₀ = begin h first (build s) T

    begins : as-client v₀ ≡ from-number build first s h T
    begins = by h T T
      where
      by : (h : Keeping) (T R : Nat) → as-client {T = T} (settle {first = first} {build s} {T} R (by-rounds-in h first (build s))) ≡ client h T R (by-rounds-in h first (build s))
      by h          T zero    = refl
      by list       T (suc r) = refl
      by compressed T (suc r) = refl

    said-and-shown : (ws : List Nat) (es : List Event) (v : Verified h first (build s) T) → shows (calls ws ++ es) v ≡ said ws v ++ shows es (in-calls ws v)
    said-and-shown []       es v = refl
    said-and-shown (w ∷ ws) es v = trans (first-one v refl) (cong (verdict-of (go-on w v) ∷_) (said-and-shown ws es (go-on w v)))
      where
      verdicts : (v : Verified h first (build s) T) → verdict (as-client v) ≡ verdict-of v
      verdicts (success _)   = refl
      verdicts invalid       = refl
      verdicts (pending _ _) = refl
      seen-is : (c : Client A) → c ≡ as-client (go-on w v) → verdict c ∷ show-all build first s (calls ws ++ es) c ≡ verdict-of (go-on w v) ∷ shows (calls ws ++ es) (go-on w v)
      seen-is .(as-client (go-on w v)) refl = cong (_∷ shows (calls ws ++ es) (go-on w v)) (verdicts (go-on w v))
      stepwise : (c : Client A) → show-all build first s (allow w ∷ (calls ws ++ es)) c ≡ verdict (next build first s (allow w) c) ∷ show-all build first s (calls ws ++ es) (next build first s (allow w) c)
      stepwise (checking _ _ _ _) = refl
      stepwise (ready _ _ _)      = refl
      stepwise refused            = refl
      first-one : (v′ : Verified h first (build s) T) → v′ ≡ v → shows (allow w ∷ (calls ws ++ es)) v′ ≡ verdict-of (go-on w v) ∷ shows (calls ws ++ es) (go-on w v)
      first-one .v refl = trans (stepwise (as-client v)) (seen-is _ (sym (one-call build s w v)))

  -- After every call the check is that client: session, missing number and refusal.
  same : (ws : List Nat) → as-client (in-calls ws v₀) ≡ after-all build first s (calls ws) (from-number build first s h T)
  same ws = trans (all-of-them build s ws v₀) (cong (after-all build first s (calls ws)) begins)

  private
    from-here : (es : List Event) → shows es v₀ ≡ show-all build first s es (from-number build first s h T)
    from-here es = cong (show-all build first s es) begins

  -- A number that the search has. The store isn't on the right.
  says : T ≤ N → (ws : List Nat) → said ws v₀ ≡ countdown told ws T
  says p ws = trans (sym (++-[] _)) (trans (sym (said-and-shown ws [] v₀)) (trans (from-here (calls ws ++ [])) (trans (as-read build first s h T p (calls ws ++ [])) (trans (in-parts ws [] T T _) (++-[] _)))))

  -- And after the calls each page and each number is that of the search that never stopped.
  goes-on : T ≤ N → (ws : List Nat) (es : List Event) → shows es (in-calls ws v₀) ≡ expected es (T - sum ws) T (left-after first (build s) T)
  goes-on p ws es = rest-of (said ws v₀) (trans (sym (said-and-shown ws es v₀)) (trans (from-here (calls ws ++ es)) (trans (as-read build first s h T p (calls ws ++ es)) (trans (in-parts ws es T T _) (cong (_++ _) (sym (says p ws)))))))

  -- A larger number: missing until the calls allow the whole search, and refused from then on.
  says-overrun : (g : Nat) → T ≡ N + suc g → (ws : List Nat) → said ws v₀ ≡ countdown (unmet g) ws N
  says-overrun g e ws = trans (sym (++-[] _)) (trans (sym (said-and-shown ws [] v₀)) (trans (from-here (calls ws ++ []))
    (trans (cong (λ T → show-all build first s (calls ws ++ []) (from-number build first s h T)) e) (trans (overrun build first s h g _) (trans (overrun-in-parts N g ws [] N) (++-[] _))))))

------------------------------------------------------------------------
-- With either store it is CA23B's check of the list

private
  -- The same outcome of a stretch, and the same count.
  data Both (h : Keeping) {A : Set} : Maybe (SessionIn h A) → Maybe (Session A) → Set where
    neither : Both h nothing nothing
    at-both : {x : SessionIn h A} {y : Session A} → Alike h x y → Both h (just x) (just y)

  walks : (n : Nat) (ps : List (C.Item A)) (ws : List (C.Waiting A)) (qs : List (Item A)) (us : List (Waiting A)) → ps ∼ qs → ws ∼ʷ us
        → Both compressed (walkᶜ n ps ws) (walkˡ n qs us) × (movesᶜ n ps ws ≡ moves n qs us)
  walks-on : (n : Nat) (σ : C.State A) (ρ : Keep.State A) → σ ≈ ρ → Both compressed (walkᶜ-on n σ) (walkˡ-on n ρ) × (movesᶜ-on n σ ≡ moves-on n ρ)
  walks zero    ps                 ws         qs               us         e                 w = at-both (e , w) , refl
  walks (suc n) []                 []         []               []         e                 w = neither , refl
  walks (suc n) []                 ws@(_ ∷ _) []               us@(_ ∷ _) e                 w = let b , c = walks n _ [] _ [] (opened-alike zero ws us w [] [] tt) tt in b , cong suc c
  walks (suc n) (C.item k τ t ∷ p) ws         (item .k δ .t ∷ q) us       (refl , a , refl , e) w = let b , c = walks-on n _ _ (advance-alike [] ws us w k τ δ a t p q e) in b , cong suc c
  walks (suc n) []                 _          (_ ∷ _)          _          ()                w
  walks (suc n) (_ ∷ _)            _          []               _          ()                w
  walks (suc n) []                 []         []               (_ ∷ _)    e                 ()
  walks (suc n) []                 (_ ∷ _)    []               []         e                 ()
  walks-on n (C.state _ ps ws) (Keep.state _ qs us) (alike _ e w) = walks n ps ws qs us e w

  stretches : (h : Keeping) (n : Nat) (x : SessionIn h A) (y : Session A) → Alike h x y → Both h (stretch-in h n x) (stretch n y) × (moves-in h n x ≡ stretch-moves n y)
  stretches list       n x .x refl = one (stretch n x) , refl
    where
    one : (a : Maybe (Session _)) → Both list a a
    one nothing  = neither
    one (just x) = at-both refl
  stretches compressed n (sessionᶜ ps ws) (session qs us) (e , w) = let b , c = walks n ps ws qs us e w in subst (Both compressed _) (sym (is-stretch n qs us)) b , trans c (sym (is-count n qs us))

module _ {h : Keeping} {first : Nat} {t : Tree A} {T : Nat} where

  -- At the same place of the search, with stores that agree on every key.
  data Same-place : Verified h first t T → Listed.Verified first t T → Set where
    done    : {x : SessionIn h A} {y : Session A} → Alike h x y → Same-place (success x) (Listed.success y)
    no-such : Same-place invalid Listed.invalid
    open-at : (r : Nat) {x : SessionIn h A} {y : Session A} → Alike h x y → Same-place (pending r x) (Listed.pending (r left-at y))

  private
    settled-alike : (r : Nat) (x : SessionIn h A) (y : Session A) → Alike h x y → Same-place (settle r x) (Listed.settle r y)
    settled-alike zero    x y e = done e
    settled-alike (suc r) x y e with state-in h x | state-alike h x y e
    settled-alike (suc r) x (session [] [])      e | .exhausted | refl = no-such
    settled-alike (suc r) x (session [] (_ ∷ _)) e | .cut       | refl = open-at r e
    settled-alike (suc r) x (session (_ ∷ _) _)  e | .cut       | refl = open-at r e

    arrived : (r : Nat) {a : Maybe (SessionIn h A)} {b : Maybe (Session A)} → Both h a b → Same-place (stretched-to r a) (Listed.stretched-to r b)
    arrived r neither                 = no-such
    arrived r (at-both {x} {y} e) = settled-alike r x y e

    opaque
      unfolding go-on Listed.go-on

      alike-on : (w : Nat) {v : Verified h first t T} {u : Listed.Verified first t T} → Same-place v u → Same-place (go-on w v) (Listed.go-on w u)
      alike-on w (done e)                = done e
      alike-on w no-such                 = no-such
      alike-on w (open-at r {x} {y} e) = arrived (suc r - smaller w (suc r)) (fst (stretches h (smaller w (suc r)) x y e))

    alike-in : (ws : List Nat) {v : Verified h first t T} {u : Listed.Verified first t T} → Same-place v u → Same-place (in-calls ws v) (Listed.in-calls ws u)
    alike-in []       a = a
    alike-in (w ∷ ws) a = alike-in ws (alike-on w a)

    alike-start : Same-place (begin h first t T) (Listed.begin first t T)
    alike-start = settled-alike T _ _ (opened-alike-in h first t)

    work-on : (w : Nat) {v : Verified h first t T} {u : Listed.Verified first t T} → Same-place v u → work w v ≡ Listed′.work w u
    work-on w (done e)                = refl
    work-on w no-such                 = refl
    work-on w (open-at r {x} {y} e) = snd (stretches h (smaller w (suc r)) x y e)

    work-all : (ws : List Nat) {v : Verified h first t T} {u : Listed.Verified first t T} → Same-place v u → work-in ws v ≡ Listed′.work-in ws u
    work-all []       a = refl
    work-all (w ∷ ws) {v} {u} a = trans (cong (_+ work-in ws (go-on w v)) (work-on w a)) (cong (Listed′.work w u +_) (work-all ws (alike-on w a)))

  as-the-list : (ws : List Nat) → Same-place (in-calls ws (begin h first t T)) (Listed.in-calls ws (Listed.begin first t T))
  as-the-list ws = alike-in ws alike-start

  same-work : (ws : List Nat) → work-in ws (begin h first t T) ≡ Listed′.work-in ws (Listed.begin first t T)
  same-work ws = work-all ws alike-start

  -- So however often the check stops, no transition is made twice, and none past the end.
  all-calls : (ws : List Nat) → (work-in ws (begin h first t T) ≤ CA21D.sum ws) × ((work-in ws (begin h first t T) ≤ T) × (work-in ws (begin h first t T) ≤ all-of-it first t))
  all-calls ws = subst (λ m → (m ≤ CA21D.sum ws) × ((m ≤ T) × (m ≤ all-of-it first t))) (sym (same-work ws)) (Listed′.all-calls {first = first} {t = t} {T = T} ws)
