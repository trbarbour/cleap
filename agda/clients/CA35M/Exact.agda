{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA35M, a recorded trace says what every request makes, for every tree and every session.
--
--   `stop-is`    a request makes the transitions that `stop` says, if the trace is as long as its quota;
--   `later-is`   and the search behind it has the rest of the trace;
--   `stops-are`  so also for a list of requests.
module CA35M.Exact where

open import Kics.Base
open import Kics.Bag using (sym; trans; cong; subst)
open import Kics.Runtime using (ret; fail; choice; decided; _≤_; ≤-refl; ≤-suc)
open import CA11F.Machine using (length)
open import CA14G.Machine using (Item; item; Waiting; module Keep)
open import CA14G.Demand using (asked; ask-is; used)
open import CA11J.Rounds
open import Agda.Builtin.Nat using (_-_)
open import CA19J.Runs using (≤-trans; ≤-both; used-by; quotas; stepped; stepped-+; more-is-stepped)
open import CA20I.Counting using (Reply; reply; uncounted; transitions; more-counted)
open import CA20I.Exact using (same-reply; same-count)
open import CA25M.Updates using (skip)
open import CA23D.Limited using (whole)
open import CA32M.Steps using (module Numbers)
open import CA33M.Lengths using (up-to)
open import CA35M.Traces
open Keep using (Search; search′; state; still; advance; advanceC; opened)

private variable
  A : Set

------------------------------------------------------------------------
-- The transitions of a request, by the clauses of the search

-- What each page makes, in the search itself
made : List Request → Session A → List Nat
made []       y = []
made (r ∷ rs) y = used-by r y ∷ made rs (snd (more r y))

private
  uses : (k q : Nat) → Search A → Nat
  uses zero    q       s                                          = 0
  uses (suc k) zero    s                                          = 0
  uses (suc k) (suc q) (search′ g (state vs [] []))               = 0
  uses (suc k) (suc q) (search′ g (state vs [] ws@(_ ∷ _)))       = suc (uses (suc k) q (search′ (by-one g) (state vs (opened g ws []) [])))
  uses (suc k) (suc q) (search′ g (state vs (item n δ t ∷ p) ws)) = suc (uses (still t k) q (search′ g (advance vs ws n δ t p)))

  uses-is : (k q : Nat) (s : Search A) → used (ask-is by-one k q s) ≡ uses k q s
  uses-is zero    q       s                            = refl
  uses-is (suc k) zero    s                            = refl
  uses-is (suc k) (suc q) (search′ g (state vs [] [])) = refl
  uses-is (suc k) (suc q) (search′ g (state vs [] ws@(_ ∷ _)))
    with ask-is by-one (suc k) q (search′ (by-one g) (state vs (opened g ws []) [])) | uses-is (suc k) q (search′ (by-one g) (state vs (opened g ws []) []))
  ... | asked u w a (inl _) | e = cong suc e
  ... | asked u w a (inr _) | e = cong suc e
  uses-is (suc k) (suc q) (search′ g (state vs (item n δ t ∷ p) ws))
    with ask-is by-one (still t k) q (search′ g (advance vs ws n δ t p)) | uses-is (still t k) q (search′ g (advance vs ws n δ t p))
  ... | asked u w a (inl _) | e = cong suc e
  ... | asked u w a (inr _) | e = cong suc e

  -- The answers that are held make no difference.
  held : (k q g : Nat) (vs us : List A) (ps : List (Item A)) (ws : List (Waiting A)) → uses k q (search′ g (state vs ps ws)) ≡ uses k q (search′ g (state us ps ws))
  held zero    q       g vs us ps       ws         = refl
  held (suc k) zero    g vs us ps       ws         = refl
  held (suc k) (suc q) g vs us []       []         = refl
  held (suc k) (suc q) g vs us []       ws@(_ ∷ _) = cong suc (held (suc k) q g vs us (opened g ws []) [])
  held (suc k) (suc q) g vs us (item n δ (ret v) ∷ p)        ws = cong suc (held k q g (v ∷ vs) (v ∷ us) p ws)
  held (suc k) (suc q) g vs us (item n δ fail ∷ p)           ws = cong suc (held (suc k) q g vs us p ws)
  held (suc k) (suc q) g vs us (item n δ (choice i l r) ∷ p) ws = cong suc (by (decided i δ) n)
    where
    by : (d : Maybe Bool) (n : Nat) → uses (suc k) q (search′ g (advanceC d vs ws n δ i l r p)) ≡ uses (suc k) q (search′ g (advanceC d us ws n δ i l r p))
    by (just false) n       = held (suc k) q g vs us _ _
    by (just true)  n       = held (suc k) q g vs us _ _
    by nothing      zero    = held (suc k) q g vs us _ _
    by nothing      (suc n) = held (suc k) q g vs us _ _

  after-one : Bool → Nat → Nat
  after-one true  k = k
  after-one false k = suc k

  -- One transition, if there is one, is the first of any request. This is about the reply to one transition.
  First : (s : Session A) → List A → Session A → Nat → Set
  First s vs s′ n = ((n ≡ 0) × ((r : Request) → used-by r s ≡ 0))
                  ⊎ ((n ≡ 1) × ((k q : Nat) → used-by (suc k answers-within suc q) s ≡ suc (used-by (after-one (some vs) k answers-within q) s′)))

  first-of : (s : Session A) → First s (fst (more (1 answers-within 1) s)) (snd (more (1 answers-within 1) s)) (used-by (1 answers-within 1) s)
  first-of {A} = by
    where
    opaque
      unfolding more
      by : (s : Session A) → First s (fst (more (1 answers-within 1) s)) (snd (more (1 answers-within 1) s)) (used-by (1 answers-within 1) s)
      by s = subst (λ n → First s (fst (more (1 answers-within 1) s)) (snd (more (1 answers-within 1) s)) n) (sym (uses-is 1 1 (resumed s))) (go s)
        where
        step : (s s′ : Session A) (k j q : Nat) → uses (suc k) (suc q) (resumed s) ≡ suc (uses j q (resumed s′)) → used-by (suc k answers-within suc q) s ≡ suc (used-by (j answers-within q) s′)
        step s s′ k j q e = trans (uses-is (suc k) (suc q) (resumed s)) (trans e (cong suc (sym (uses-is j q (resumed s′)))))
        go : (s : Session A) → First s (fst (more (1 answers-within 1) s)) (snd (more (1 answers-within 1) s)) (uses 1 1 (resumed s))
        go (session [] []) = inl (refl , none)
          where
          none : (r : Request) → used-by {A} r (session [] []) ≡ 0
          none (zero  answers-within q)     = refl
          none (suc k answers-within zero)  = refl
          none (suc k answers-within suc q) = refl
        go (session [] (w ∷ ws))                 = inr (refl , λ k q → step (session [] (w ∷ ws)) (session (opened 0 (w ∷ ws) []) []) k (suc k) q refl)
        go (session (item n δ (ret v) ∷ p) ws)   = inr (refl , λ k q → step (session (item n δ (ret v) ∷ p) ws) (session p ws) k k q (cong suc (held k q 0 (v ∷ []) [] p ws)))
        go (session (item n δ fail ∷ p) ws)      = inr (refl , λ k q → step (session (item n δ fail ∷ p) ws) (session p ws) k (suc k) q refl)
        go (session (item n δ (choice i l r) ∷ p) ws) = inr (refl , λ k q → step (session (item n δ (choice i l r) ∷ p) ws) (snd (paused next)) k (after-one (some (fst (paused next))) k) q
            (cong suc (trans (cong (uses (suc k) q) (snd none-yet)) (cong (λ b → uses (after-one b k) q (resumed (snd (paused next)))) (sym (fst none-yet))))))
          where
          next : Search A
          next = search′ 0 (advanceC (decided i δ) [] ws n δ i l r p)
          -- A choice gives no answer, whichever way it goes.
          apart : (d : Maybe Bool) (n : Nat) → let σ = search′ 0 (advanceC d [] ws n δ i l r p) in (some (fst (paused σ)) ≡ false) × (σ ≡ resumed (snd (paused σ)))
          apart (just false) n       = refl , refl
          apart (just true)  n       = refl , refl
          apart nothing      zero    = refl , refl
          apart nothing      (suc n) = refl , refl
          none-yet : (some (fst (paused next)) ≡ false) × (next ≡ resumed (snd (paused next)))
          none-yet = apart (decided i δ) n

  counted-one : (s : Session A) → more-counted (1 answers-within 1) s ≡ reply (fst (more (1 answers-within 1) s)) (snd (more (1 answers-within 1) s)) (used-by (1 answers-within 1) s)
  counted-one s = by (more-counted (1 answers-within 1) s) (same-reply (1 answers-within 1) s) (same-count (1 answers-within 1) s)
    where
    by : (a : Reply _) {b : List _ × Session _} {n : Nat} → uncounted a ≡ b → transitions a ≡ n → a ≡ reply (fst b) (snd b) n
    by (reply vs s n) refl refl = refl

------------------------------------------------------------------------
-- What is recorded

private
  -- The first transition is in the trace, and the rest of it is that of the search behind it.
  data Starts (s : Session A) (m : Nat) : Trace → Set where
    over : ((r : Request) → used-by r s ≡ 0) → Starts s m []
    goes : {b : Bool} → ((k q : Nat) → used-by (suc k answers-within suc q) s ≡ suc (used-by (after-one b k answers-within q) (snd (stepped 1 s)))) → Starts s m (b ∷ recorded m (snd (stepped 1 s)))

  starts : (m : Nat) (s : Session A) → Starts s m (recorded (suc m) s)
  starts m s = subst (λ a → Starts s m (recorded-on m a)) (sym (counted-one s)) (by _ refl (first-of s))
    where
    r = 1 answers-within 1
    by : (n : Nat) → used-by r s ≡ n → First s (fst (more r s)) (snd (more r s)) n → Starts s m (recorded-on m (reply (fst (more r s)) (snd (more r s)) n))
    by .0 e (inl (refl , z)) = over z
    by .1 e (inr (refl , f)) = subst (λ s′ → Starts s m (some (fst (more r s)) ∷ recorded m s′)) (sym behind)
        (goes λ k q → trans (f k q) (cong (λ s′ → suc (used-by (after-one (some (fst (more r s))) k answers-within q) s′)) behind))
      where
      behind : snd (more r s) ≡ snd (stepped 1 s)
      behind = trans (cong snd (more-is-stepped r s)) (cong (λ n → snd (stepped n s)) e)

stop-is : (r : Request) (m : Nat) (s : Session A) → Request.quota r ≤ m → used-by r s ≡ stop r (recorded m s)
stop-is (zero  answers-within q)     m       s p  = refl
stop-is (suc k answers-within zero)  m       s p  = refl
stop-is (suc k answers-within suc q) zero    s ()
stop-is (suc k answers-within suc q) (suc m) s p  = by (starts m s)
  where
  by : {bs : Trace} → Starts s m bs → used-by (suc k answers-within suc q) s ≡ stop-at (suc k) (suc q) bs
  by (over z)         = z (suc k answers-within suc q)
  by (goes {true} f)  = trans (f k q) (cong suc (stop-is (k answers-within q) m _ p))
  by (goes {false} f) = trans (f k q) (cong suc (stop-is (suc k answers-within q) m _ p))

stop-in : (k n : Nat) (bs : Trace) → (stop-at k n bs ≤ length bs) × (stop-at k n bs ≤ n)
stop-in zero    n       bs           = tt , tt
stop-in (suc k) zero    bs           = tt , tt
stop-in (suc k) (suc n) []           = tt , tt
stop-in (suc k) (suc n) (true ∷ bs)  = stop-in k n bs
stop-in (suc k) (suc n) (false ∷ bs) = stop-in (suc k) n bs

-- A page of as many transitions as another one made
in-full : (u : Nat) (bs : Trace) → u ≤ length bs → stop-at u u bs ≡ u
in-full = λ u bs p → go u u bs p (≤-refl u)
  where
  go : (k u : Nat) (bs : Trace) → u ≤ length bs → u ≤ k → stop-at k u bs ≡ u
  go zero    zero    bs           p q = refl
  go zero    (suc u) bs           p ()
  go (suc k) zero    bs           p q = refl
  go (suc k) (suc u) []           () q
  go (suc k) (suc u) (true ∷ bs)  p q = cong suc (go k u bs p q)
  go (suc k) (suc u) (false ∷ bs) p q = cong suc (go (suc k) u bs p (≤-suc u k q))

steps-are : (u m : Nat) (s : Session A) → u ≤ length (recorded m s) → recorded (m - u) (snd (stepped u s)) ≡ skip u (recorded m s)
steps-are zero    m       s p = refl
steps-are (suc u) zero    s ()
steps-are (suc u) (suc m) s = by (starts m s)
  where
  by : {bs : Trace} → Starts s m bs → suc u ≤ length bs → recorded (m - u) (snd (stepped (suc u) s)) ≡ skip (suc u) bs
  by (over z) ()
  by (goes f) p = trans (cong (λ a → recorded (m - u) (snd a)) (stepped-+ 1 u s)) (steps-are u m (snd (stepped 1 s)) p)

later-is : (r : Request) (m : Nat) (s : Session A) → Request.quota r ≤ m → recorded (m - used-by r s) (snd (more r s)) ≡ skip (used-by r s) (recorded m s)
later-is r@(k answers-within n) m s p = trans (cong (λ a → recorded (m - used-by r s) (snd a)) (more-is-stepped r s))
  (steps-are (used-by r s) m s (subst (_≤ length (recorded m s)) (sym (stop-is r m s p)) (fst (stop-in k n (recorded m s)))))

stops-are : (rs : List Request) (m : Nat) (s : Session A) → quotas rs ≤ m → made rs s ≡ stops (recorded m s) rs
stops-are []                             m s p = refl
stops-are (r@(k answers-within n) ∷ rs) m s p = trans (cong (u ∷_) (trans (stops-are rs (m - u) (snd (more r s)) few) (cong (λ bs → stops bs rs) (later-is r m s q))))
    (cong (λ u → u ∷ stops (skip u (recorded m s)) rs) (stop-is r m s q))
  where
  u = used-by r s
  q : n ≤ m
  q = ≤-trans n (n + quotas rs) m (up-to n (quotas rs)) p
  few : quotas rs ≤ m - u
  few = Numbers.rest-covered u (quotas rs) m (≤-trans (u + quotas rs) (n + quotas rs) m (≤-both u n (quotas rs) (quotas rs) (subst (_≤ n) (sym (stop-is r m s q)) (snd (stop-in k n (recorded m s)))) (≤-refl (quotas rs))) p)

------------------------------------------------------------------------
-- A page that stops early is a whole page of the length at which it stops.

as-whole : (r : Request) (s : Session A) → let u = used-by r s in (used-by (whole u) s ≡ u) × (more (whole u) s ≡ more r s)
as-whole r@(k answers-within n) s = same , trans (more-is-stepped (whole u) s) (trans (cong (λ n → stepped n s) same) (sym (more-is-stepped r s)))
  where
  u  = used-by r s
  bs = recorded n s
  is : u ≡ stop-at k n bs
  is = stop-is r n s (≤-refl n)
  same : used-by (whole u) s ≡ u
  same = trans (stop-is (whole u) n s (subst (_≤ n) (sym is) (snd (stop-in k n bs)))) (in-full u bs (subst (_≤ length bs) (sym is) (fst (stop-in k n bs))))

most-made : (r : Request) (s : Session A) → used-by r s ≤ Request.quota r
most-made r@(k answers-within n) s = subst (_≤ n) (sym (stop-is r n s (≤-refl n))) (snd (stop-in k n (recorded n s)))
