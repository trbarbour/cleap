{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA25J, what holds of the client, for every tree, first limit, store, number, credit and
-- list of events.
--
--   `walk-is`    the walk is CA11J's counted request for as many answers as transitions,
--                without the answers. If it ran out, the request made just the others;
--   `same-step`  so each event has the same outcome as with CA24A's client, which uses such
--                requests: what is seen, the charge, the credit left and the session;
--   `same-client`, `same-seen`   and so has every list of events;
--   `never-more`, `accounts`, `one-search`, `still-able`, `decides`   what CA24A proves of
--                its client therefore holds of this one;
--   `forgotten`  CA24B's walk is this one without the count.
module CA25J.Right where

open import Kics.Base
open import Kics.Bag using (sym; trans; cong; subst)
open import Kics.Runtime
open import Agda.Builtin.Nat using (_-_; _<_)
open import CA11C.Compressed using (at)
open import CA11F.Machine using (Item; item; onto)
open import CA11J.Rounds using (session; state-of)
open import CA11J.RoundsStores
open import CA11J.RoundsCounted using (ReplyIn; reply-in; more-counted-in)
open import CA14G.Machine using (Waiting; module Keep)
open import CA20I.Counting using (more-counted; ask-counted; _with-unspent_; counted-from; Stopped)
open import CA21A.Counting using (more-countedᶜ; from-list; ask-countedᶜ; _with-restᶜ_; counted-fromᶜ; Stoppedᶜ)
open import CA21B.Exact using (read)
open import CA21D.Checking using (smaller)
open import CA23D.Limited
open import CA23D.Within as W using (credit-of; number-of; standing-of)
open import CA24A.Declining
open import CA24A.Right as Guard using (after; Able)
open import CA24B.Checking using (stretch-in)
open import CA24B.Exact using (Stretched; reached; over; stretch-is)
open import CA25J.Frugal
import CA17D.Machine as C

private variable
  A S : Set

------------------------------------------------------------------------
-- The walk beside the counted request, for any session

-- What the walk gives, and the reply to the request.
data Matches (h : Keeping) {A : Set} (n : Nat) : Walked h A → ReplyIn h A → Set where
  there-too : {vs : List A} {x : SessionIn h A} → Matches h n (came x) (reply-in vs x n)
  over-too  : {vs : List A} {x : SessionIn h A} (m r : Nat) → m + suc r ≡ n → state-in h x ≡ exhausted → Matches h n (ran-out (suc r)) (reply-in vs x m)

private
  data Wentᶜ {A : Set} (n : Nat) : Walked compressed A → Stoppedᶜ A → Set where
    reachedᶜ : {g : Nat} {vs : List A} {ps : List (C.Item A)} {ws : List (C.Waiting A)} → Wentᶜ n (came (sessionᶜ ps ws)) (C.search′ g (C.state vs ps ws) with-restᶜ zero)
    overᶜ    : {g : Nat} {vs : List A} (m r : Nat) → m + suc r ≡ n → Wentᶜ n (ran-out (suc r)) (C.search′ g (C.state vs [] []) with-restᶜ suc r)

  data Wentˡ {A : Set} (n : Nat) : Walked list A → Stopped A → Set where
    reachedˡ : {g : Nat} {vs : List A} {ps : List (Item A)} {ws : List (Waiting A)} → Wentˡ n (came (session ps ws)) (Keep.search′ g (Keep.state vs ps ws) with-unspent zero)
    overˡ    : {g : Nat} {vs : List A} (m r : Nat) → m + suc r ≡ n → Wentˡ n (ran-out (suc r)) (Keep.search′ g (Keep.state vs [] []) with-unspent suc r)

  oneᶜ : {n : Nat} {a : Walked compressed A} {b : Stoppedᶜ A} → Wentᶜ n a b → Wentᶜ (suc n) a b
  oneᶜ reachedᶜ      = reachedᶜ
  oneᶜ (overᶜ m r e) = overᶜ (suc m) r (cong suc e)
  oneˡ : {n : Nat} {a : Walked list A} {b : Stopped A} → Wentˡ n a b → Wentˡ (suc n) a b
  oneˡ reachedˡ      = reachedˡ
  oneˡ (overˡ m r e) = overˡ (suc m) r (cong suc e)

  -- The answers that a request holds never decide what comes next, and k is enough for them all.
  asksᶜ : (k n : Nat) → n ≤ k → (vs : List A) (ps : List (C.Item A)) (ws : List (C.Waiting A)) → Wentᶜ n (walkᶜ n ps ws) (ask-countedᶜ k n (C.search′ zero (C.state vs ps ws)))
  asksᶜ-if : (d : Maybe Bool) (k n : Nat) → n ≤ k → (vs : List A) (ws : List (C.Waiting A)) (f : Nat) (τ : _) (i : ID) (l r : Tree A) (p : List (C.Item A))
           → Wentᶜ n (walkᶜ-on n (C.advanceC d [] ws f τ i l r p)) (ask-countedᶜ k n (C.search′ zero (C.advanceC d vs ws f τ i l r p)))
  asksᶜ zero    zero    q vs ps                              ws         = reachedᶜ
  asksᶜ (suc k) zero    q vs ps                              ws         = reachedᶜ
  asksᶜ (suc k) (suc n) q vs []                              []         = overᶜ zero n refl
  asksᶜ (suc k) (suc n) q vs []                              ws@(_ ∷ _) = oneᶜ (asksᶜ (suc k) n (≤-suc n k q) vs (C.opened zero ws []) [])
  asksᶜ (suc k) (suc n) q vs (C.item f τ (ret v) ∷ p)        ws         = oneᶜ (asksᶜ k n q (v ∷ vs) p ws)
  asksᶜ (suc k) (suc n) q vs (C.item f τ (choice i l r) ∷ p) ws         = oneᶜ (asksᶜ-if (at τ i) (suc k) n (≤-suc n k q) vs ws f τ i l r p)
  asksᶜ (suc k) (suc n) q vs (C.item f τ fail ∷ p)           ws         = oneᶜ (asksᶜ (suc k) n (≤-suc n k q) vs p ws)
  asksᶜ-if (just false) k n q vs ws f       τ i l r p = asksᶜ k n q vs _ ws
  asksᶜ-if (just true)  k n q vs ws f       τ i l r p = asksᶜ k n q vs _ ws
  asksᶜ-if nothing      k n q vs ws zero    τ i l r p = asksᶜ k n q vs p _
  asksᶜ-if nothing      k n q vs ws (suc f) τ i l r p = asksᶜ k n q vs _ ws

  asksˡ : (k n : Nat) → n ≤ k → (vs : List A) (ps : List (Item A)) (ws : List (Waiting A)) → Wentˡ n (walkˡ n ps ws) (ask-counted k n (Keep.search′ zero (Keep.state vs ps ws)))
  asksˡ-if : (d : Maybe Bool) (k n : Nat) → n ≤ k → (vs : List A) (ws : List (Waiting A)) (f : Nat) (δ : Decisions) (i : ID) (l r : Tree A) (p : List (Item A))
           → Wentˡ n (walkˡ-on n (Keep.advanceC d [] ws f δ i l r p)) (ask-counted k n (Keep.search′ zero (Keep.advanceC d vs ws f δ i l r p)))
  asksˡ zero    zero    q vs ps                            ws         = reachedˡ
  asksˡ (suc k) zero    q vs ps                            ws         = reachedˡ
  asksˡ (suc k) (suc n) q vs []                            []         = overˡ zero n refl
  asksˡ (suc k) (suc n) q vs []                            ws@(_ ∷ _) = oneˡ (asksˡ (suc k) n (≤-suc n k q) vs (Keep.opened zero ws []) [])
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

opaque
  unfolding more-countedᶜ more-counted from-list

  walk-is : (h : Keeping) (n : Nat) (x : SessionIn h A) → Matches h n (walk h n x) (more-counted-in h (whole n) x)
  walk-is {A = A} list n (session ps ws) = by (asksˡ n n (≤-refl n) [] ps ws)
    where
    by : {a : Walked list A} {b : Stopped A} → Wentˡ n a b → Matches list n a (from-list (counted-from n b))
    by reachedˡ                  = there-too
    by (overˡ {vs = vs} m r refl) = subst (λ u → Matches list {A} n (ran-out (suc r)) (reply-in (onto vs []) (session [] []) u)) (sym (without m (suc r))) (over-too m r refl refl)
  walk-is {A = A} compressed n (sessionᶜ ps ws) = by (asksᶜ n n (≤-refl n) [] ps ws)
    where
    by : {a : Walked compressed A} {b : Stoppedᶜ A} → Wentᶜ n a b → Matches compressed n a (counted-fromᶜ n b)
    by reachedᶜ                  = there-too
    by (overᶜ {vs = vs} m r refl) = subst (λ u → Matches compressed {A} n (ran-out (suc r)) (reply-in (onto vs []) (sessionᶜ [] []) u)) (sym (without m (suc r))) (over-too m r refl refl)

-- CA24B's walk says less: whether it came there.
uncounted : {h : Keeping} → Walked h A → Maybe (SessionIn h A)
uncounted (came x)    = just x
uncounted (ran-out _) = nothing

forgotten : (h : Keeping) (n : Nat) (x : SessionIn h A) → uncounted (walk h n x) ≡ stretch-in h n x
forgotten h n x = by (walk-is h n x) (stretch-is h n x)
  where
  too-many : (m r : Nat) → m + suc r ≡ m → ⊥
  too-many (suc m) r e = too-many m r (cong (λ { zero → zero ; (suc n) → n }) e)
  session-of : ReplyIn h _ → SessionIn h _
  session-of (reply-in _ x _) = x
  made : ReplyIn h _ → Nat
  made (reply-in _ _ m) = m
  -- Both speak of one reply, which has one count.
  by-both : {a : Walked h _} {b : Maybe (SessionIn h _)} {k : Nat} {c c′ : ReplyIn h _} → Matches h n a c → Stretched h n b k c′ → c ≡ c′ → uncounted a ≡ b
  by-both there-too            reached        e = cong (λ c → just (session-of c)) e
  by-both there-too            (over r f _)   e = ⊥-elim (too-many _ r (trans f (cong made e)))
  by-both (over-too m r f _)   reached        e = ⊥-elim (too-many m r (trans f (sym (cong made e))))
  by-both (over-too _ _ _ _)   (over _ _ _)   e = refl
  by : {a : Walked h _} {b : Maybe (SessionIn h _)} {k : Nat} → Matches h n a (more-counted-in h (whole n) x) → Stretched h n b k (more-counted-in h (whole n) x) → uncounted a ≡ b
  by p q = by-both p q refl

------------------------------------------------------------------------
-- One event

private
  smaller-least : (a b : Nat) → smaller a b ≤ b
  smaller-least a b with a < b in e
  ... | false = ≤-refl b
  ... | true  = below a b e
    where
    below : (a b : Nat) → (a < b) ≡ true → a ≤ b
    below zero    b       e = tt
    below (suc a) (suc b) e = below a b e

  granted-least : (w C R : Nat) → granted w C R ≤ R
  granted-least w C R = trans-≤ (granted w C R) (smaller C R) R (smaller-least w (smaller C R)) (smaller-least C R)
    where
    trans-≤ : (a b c : Nat) → a ≤ b → b ≤ c → a ≤ c
    trans-≤ zero    b       c       p q = tt
    trans-≤ (suc a) (suc b) (suc c) p q = trans-≤ a b c p q

  -- The end before the number, whatever is missing.
  ends-it : (h : Keeping) (m r c : Nat) (x : SessionIn h A) → state-in h x ≡ exhausted → refused ≡ settled h (((m + suc r) + c) - m) x
  ends-it h zero r c x e with state-in h x
  ends-it h zero r c x refl | .exhausted = refl
  ends-it h (suc m) r c x e = ends-it h m r c x e

  split : (n R : Nat) → n ≤ R → Σ Nat λ c → R ≡ n + c
  split zero    R       p = R , refl
  split (suc n) (suc R) p = let c , e = split n R p in c , cong suc e

  same-walked : (h : Keeping) (T C R n : Nat) → n ≤ R → {a : Walked h A} {b : ReplyIn h A} → Matches h n a b → walked h T C R n a ≡ worked h T C R b
  same-walked h T C R n p there-too = refl
  same-walked h T C R n p (over-too {x = x} m r refl e) with split n R p
  ... | c , refl = trans (cong (too-far T C) (without m (suc r))) (cong (λ z → told m (client T (C - m) z)) (ends-it h m r c x e))

module _ (build : S → Tree A) (first : Nat) (s : S) where

  private
    go    = guarded while-able build first s
    after-each = Guard.guarded-all while-able build first s

  same-step : (e : Event) (c : Client A) → frugal build first s e c ≡ step build first s e c
  same-step (work w)    (client T C (replaying h r x)) = same-walked h T C (suc r) n (granted-least w C (suc r)) (walk-is h n x)
    where n = granted w C (suc r)
  same-step (work w)    (client T C (ready h x))       = refl
  same-step (work w)    (client T C refused)           = refl
  same-step (page r)    c                              = refl
  same-step (move-to h) c                              = refl

  same-event : (e : Event) (c : Client A) → safely build first s e c ≡ go e c
  same-event e c with declines while-able e c
  ... | true  = refl
  ... | false = cong let-through (same-step e c)

  -- The client after some events.
  safely-all : List Event → Client A → Client A
  safely-all []       c = c
  safely-all (e ∷ es) c = safely-all es (after (safely build first s e c))

  charged-to : List Event → Client A → Nat
  charged-to []       c = 0
  charged-to (e ∷ es) c = Guard.charge (safely build first s e c) + charged-to es (after (safely build first s e c))

  -- The number, the credit, what is missing and the session.
  same-client : (es : List Event) (c : Client A) → safely-all es c ≡ after-each es c
  same-client []       c = refl
  same-client (e ∷ es) c = trans (same-client es (after (safely build first s e c))) (cong (λ m → after-each es (after m)) (same-event e c))

  -- Each answer, number, status, verdict and charge.
  same-seen : (es : List Event) (c : Client A) → watch build first s es c ≡ see-all while-able build first s es c
  same-seen []       c = refl
  same-seen (e ∷ es) c = trans (by (safely build first s e c)) (cong (see-then while-able build first s es) (same-event e c))
    where
    by : (m : Guarded A) → watch-then build first s es m ≡ see-then while-able build first s es m
    by (o charging n leaving c) = cong ((o , n) ∷_) (same-seen es c)

  same-charges : (es : List Event) (c : Client A) → charged-to es c ≡ Guard.charged-all while-able build first s es c
  same-charges []       c = refl
  same-charges (e ∷ es) c = trans (cong (λ n → Guard.charge (safely build first s e c) + n) (same-charges es (after (safely build first s e c))))
    (cong (λ m → Guard.charge m + Guard.charged-all while-able build first s es (after m)) (same-event e c))

  ----------------------------------------------------------------------
  -- So what CA24A proves holds here

  -- The credit is one for all sessions: what was charged, and what is left, is what was given.
  -- A move is an event like others here, so it gives nothing back.
  accounts : (es : List Event) (c : Client A) → W.Good build first s c → charged-to es c + credit-of (safely-all es c) ≡ credit-of c
  accounts es c f = trans (cong (_+ credit-of (safely-all es c)) (same-charges es c))
    (trans (cong (λ d → Guard.charged-all while-able build first s es c + credit-of d) (same-client es c)) (Guard.accounts while-able build first s es c f))

  never-more : (h : Keeping) (T C : Nat) (es : List Event) → charged-to es (begun build first s h T C) ≤ C
  never-more h T C es = subst (_≤ C) (sym (same-charges es (begun build first s h T C))) (Guard.never-more while-able build first s h T C es)

  -- All pages are those of one search on the list that began at the number and never stopped.
  one-search : (es : List Event) (c : Client A) → W.Good build first s c → Σ (List Event) λ accepted →
    Guard.pages-seen while-able build first s (watch build first s es c) ≡ read (W.served build first s accepted c) (number-of c) (W.left-after first (build s) (number-of c))
  one-search es c f = Guard.accepted while-able build first s es c , trans (cong (Guard.pages-seen while-able build first s) (same-seen es c)) (Guard.one-search while-able build first s es c f)

  -- A credit that covers what is missing always will.
  still-able : (es : List Event) (c : Client A) → Able c → Able (safely-all es c)
  still-able es c f = subst Able (sym (same-client es c)) (Guard.still-able build first s es c f)

  -- So after any events, calls for what is missing then come to a verdict on the number.
  decides : (h : Keeping) (T C : Nat) → T ≤ C → (es : List Event) → let c = safely-all es (begun build first s h T C) in
            (ws : List Nat) → Guard.missing (standing-of c) ≤ W.sum build first s ws → W.Decided build first s (standing-of (safely-all (W.works build first s ws) c))
  decides h T C p es ws q = subst (λ c → W.Decided build first s (standing-of c)) (sym (trans (same-client calls _) (cong (after-each calls) (same-client es _))))
    (Guard.decides build first s h T C p es ws (subst (λ c → Guard.missing (standing-of c) ≤ W.sum build first s ws) (same-client es _) q))
    where calls = W.works build first s ws
