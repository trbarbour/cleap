{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA26I, what holds of the search for the k-th answer of a session, on either store:
--
--   `found`        `locate` returns the least quota within L that gives k answers, or
--                  `nothing`, and then L gives fewer;
--   `few-probes`   it makes at most 1 + n probes if L is at most 2^n;
--   `as-costs`     that quota is what one request reports as its transitions;
--   `probe-cost`, `work-found`, `work-absent`  the transitions of the probes;
--   `tallied`      the program counts just these, and `reopened` adds the replays;
--   `going-on`     the caller that goes on finds the same place;
--   `checkpoint`   after a history whose stored number is N, the number of the place is N + e.
module CA26I.Right where

open import Kics.Base
open import Kics.Bag using (sym; trans; cong; subst)
open import Kics.Runtime
open import Agda.Builtin.Nat using (_*_; _-_)
open import CA11F.Machine using (length)
open import CA11J.Rounds using (Request; _answers-within_; by-rounds; serve; more)
open import CA11J.RoundsStores using (Keeping; list; compressed; SessionIn; more-in; state-in; by-rounds-in; serve-in)
open import CA11J.RoundsStoresCertified using (Alike; serve-alike; opened-alike-in)
open import CA11J.RoundsCounted using (ReplyIn; reply-in; uncounted-in; transitions-in; more-counted-in; resume-at)
open import CA11J.RoundsCountedCertified using (number-of; same-numbers)
open import CA19J.Runs using (≤-trans; ≤-both; ≤-antisym; +-zero; spent; used-by; one-too-many)
open import CA20J.Checkpoint using (at-most-all; real)
open import CA21A.Exact using (same-reply-in)
open import CA21B.Exact using (spent-++)
open import CA23C.Trace using (Trace; ended; going; silent; yields; add; made; read; trace)
open import CA23C.Exact as Listed using ()
open import CA24C.Exact using (notes-alike; same-place)
open import CA24C.Observed using (notes; notes-if)
open import CA26I.Halving
open import CA26I.Probing
open import CA26I.Reading

private variable
  A R : Set

total : (Nat → Nat) → List Nat → Nat
total c []       = 0
total c (w ∷ ws) = c w + total c ws

module _ (h : Keeping) (k L : Nat) (x : SessionIn h A) where

  private
    f = gives h k x

  -- What `locate` returns, when it probes this session.
  result : Maybe Nat
  result = told f (locate k L)

  probes : List Nat
  probes = asked f (locate k L)

  found : Least k L f result
  found = locate-right f (none-at-first h k x) k L λ i j p _ → grows h k x i j p

  few-probes : (n : Nat) → L ≤ 2^ n → length probes ≤ suc n
  few-probes n p = locate-few f n k L p

  -- Whoever may see the cost of a request needs one.
  as-costs : (e : Nat) → result ≡ just e → costs h k x L ≡ e
  as-costs e r = ≤-antisym (costs h k x L) e (no-further h k x e L L (fst least) (≤-refl L) (fst (snd least))) (by (is-less (costs h k x L) e))
    where
    least : Least k L f (just e)
    least = subst (Least k L f) r found
    enough : k ≤ f L
    enough = ≤-trans k (f e) (f L) (fst (snd least)) (grows h k x e L (fst least))
    is-less : (a b : Nat) → (b ≤ a) ⊎ (suc a ≤ b)
    is-less a       zero    = inl tt
    is-less zero    (suc b) = inr tt
    is-less (suc a) (suc b) = is-less a b
    by : (e ≤ costs h k x L) ⊎ (suc (costs h k x L) ≤ e) → e ≤ costs h k x L
    by (inl p) = p
    by (inr p) = ⊥-elim (one-too-many (f L) (≤-trans (suc (f L)) k (f L) (subst (λ n → suc n ≤ k) (just-enough h k x L) (snd (snd least) (costs h k x L) p)) enough))

  ----------------------------------------------------------------------
  -- The transitions of the probes, all from this session

  private
    each : (c : Nat) → ((w : Nat) → costs h k x w ≤ c) → (ws : List Nat) → total (costs h k x) ws ≤ length ws * c
    each c p []       = tt
    each c p (w ∷ ws) = ≤-both (costs h k x w) c (total (costs h k x) ws) (length ws * c) (p w) (each c p ws)


  -- No probe goes past the place that is sought.
  probe-cost : (e : Nat) → result ≡ just e → (w : Nat) → costs h k x w ≤ e
  probe-cost e r w = no-further h k x e w (e + w) (past e w) (upto e w) (fst (snd (subst (Least k L f) r found)))
    where
    past : (a b : Nat) → a ≤ a + b
    past zero    b = tt
    past (suc a) b = past a b
    upto : (a b : Nat) → b ≤ a + b
    upto zero    b = ≤-refl b
    upto (suc a) b = ≤-suc b (a + b) (upto a b)

  work-found : (e : Nat) → result ≡ just e → total (costs h k x) probes ≤ length probes * e
  work-found e r = each e (probe-cost e r) probes

  work-absent : result ≡ nothing → (probes ≡ L ∷ []) × (total (costs h k x) probes ≤ L)
  work-absent r = one , subst (λ ws → total (costs h k x) ws ≤ L) (sym one) (subst (_≤ L) (sym (+-zero (costs h k x L))) (within-quota h k x L))
    where
    one = one-probe f k L (subst (Least k L f) r found)

------------------------------------------------------------------------
-- The program

private
  same-tally : {r : R} {p p′ m m′ : Nat} → p ≡ p′ → m ≡ m′ → tally r p m ≡ tally r p′ m′
  same-tally refl refl = refl

tallied : (h : Keeping) (k : Nat) (x : SessionIn h A) (c : Caller R) (p m : Nat)
        → probing h k x c p m ≡ tally (told (gives h k x) c) (p + length (asked (gives h k x) c)) (m + total (costs h k x) (asked (gives h k x) c))
tallied h k x (done r)   p m = same-tally (sym (+-zero p)) (sym (+-zero m))
tallied {R = R} h k x (look w c) p m = by (more-counted-in h (k answers-within w) x) (cong fst (same-reply-in h (k answers-within w) x)) refl
  where
  g = gives h k x
  v = costs h k x
  goal : Nat → Nat → Tally R
  goal n a = tally (told g (c n)) (p + suc (length (asked g (c n)))) (m + (a + total v (asked g (c n))))
  assoc : (a b c : Nat) → (a + b) + c ≡ a + (b + c)
  assoc zero    b c = refl
  assoc (suc a) b c = cong suc (assoc a b c)
  shift : (a b : Nat) → suc a + b ≡ a + suc b
  shift zero    b = refl
  shift (suc a) b = cong suc (shift a b)
  go : ReplyIn h _ → Tally R
  go (reply-in vs _ n) = probing h k x (c (length vs)) (suc p) (m + n)
  by : (r : ReplyIn h _) → fst (uncounted-in r) ≡ fst (more-in h (k answers-within w) x) → transitions-in r ≡ v w → go r ≡ goal (g w) (v w)
  by (reply-in vs y n) e d = trans (tallied h k x (c (length vs)) (suc p) (m + n))
    (trans (same-tally (shift p _) (assoc m n _)) (trans (cong (λ u → goal (length u) n) e) (cong (goal (g w)) d)))

-- If each probe begins with a stored number N again, it makes N transitions more.
reopened : (N : Nat) (c : Nat → Nat) (ws : List Nat) → total (λ w → N + c w) ws ≡ length ws * N + total c ws
reopened N c []       = refl
reopened N c (w ∷ ws) = trans (cong ((N + c w) +_) (reopened N c ws)) (exchange N (c w) (length ws * N) (total c ws))
  where
  assoc : (a b c : Nat) → (a + b) + c ≡ a + (b + c)
  assoc zero    b c = refl
  assoc (suc a) b c = cong suc (assoc a b c)
  turn : (a b : Nat) → a + b ≡ b + a
  turn a zero    = +-zero a
  turn a (suc b) = trans (shift a b) (cong suc (turn a b))
    where
    shift : (a b : Nat) → a + suc b ≡ suc (a + b)
    shift zero    b = refl
    shift (suc a) b = cong suc (shift a b)
  exchange : (a b c d : Nat) → (a + b) + (c + d) ≡ (a + c) + (b + d)
  exchange a b c d = trans (assoc a b (c + d)) (trans (cong (a +_) (trans (sym (assoc b c d)) (trans (cong (_+ d) (turn b c)) (assoc c b d)))) (sym (assoc a c (b + d))))

------------------------------------------------------------------------
-- The caller that goes on

private
  from-left : Nat → Maybe Nat → Maybe Nat
  from-left L (just l) = just (L - l)
  from-left L nothing  = nothing

  -- What is left is no more than there was, and the difference is the place.
  Leaves : (k l : Nat) → (Nat → Nat) → Maybe Nat → Set
  Leaves k l g (just r) = (r ≤ l) × Least k l g (just (l - r))
  Leaves k l g nothing  = Least k l g nothing

  one-later : (l r : Nat) → r ≤ l → suc l - r ≡ suc (l - r)
  one-later l       zero    p = refl
  one-later (suc l) (suc r) p = one-later l r p

  all-left : (l : Nat) → l - l ≡ 0
  all-left zero    = refl
  all-left (suc l) = all-left l

  after-silent : (k l : Nat) (t : Trace A) (m : Maybe Nat) → Leaves (suc k) l (gives-from (suc k) t) m → Leaves (suc k) (suc l) (gives-from (suc k) (silent t)) m
  after-silent k l t (just r) (p , (a , (b , c))) = ≤-suc r l p , subst (λ d → Least (suc k) (suc l) (gives-from (suc k) (silent t)) (just d)) (sym (one-later l r p))
    (a , (b , λ { zero s → tt ; (suc j) s → c j s }))
  after-silent k l t nothing  p = p

  after-answer : (k l : Nat) (v : A) (t : Trace A) (m : Maybe Nat) → Leaves k l (gives-from k t) m → Leaves (suc k) (suc l) (gives-from (suc k) (yields v t)) m
  after-answer k l v t (just r) (p , (a , (b , c))) = ≤-suc r l p , subst (λ d → Least (suc k) (suc l) (gives-from (suc k) (yields v t)) (just d)) (sym (one-later l r p))
    (a , (b , λ { zero s → tt ; (suc j) s → c j s }))
  after-answer k l v t nothing  p = p

  walks : (h : Keeping) (l k : Nat) (x : SessionIn h A) → Leaves k l (gives-from k (notes h l x)) (walk h l k x)
  walks h l       zero    x = ≤-refl l , subst (λ d → Least 0 l (gives-from 0 (notes h l x)) (just d)) (sym (all-left l)) (tt , (tt , λ j ()))
  walks h zero    (suc k) x = tt
  walks {A = A} h (suc l) (suc k) x = by (state-in h x)
    where
    on : (p : List A × SessionIn h A) → Leaves (suc k) (suc l) (gives-from (suc k) (add (fst p) (notes h l (snd p)))) (walk-on h l k p)
    on ([]    , y) = after-silent k l (notes h l y) (walk h l (suc k) y) (walks h l (suc k) y)
    on (v ∷ _ , y) = after-answer k l v (notes h l y) (walk h l k y) (walks h l k y)
    by : (st : Status) → Leaves (suc k) (suc l) (gives-from (suc k) (notes-if h st (suc l) x)) (walk-if h st l k x)
    by exhausted = tt
    by cut       = on (more-in h (1 answers-within 1) x)

module _ (h : Keeping) (k L : Nat) (x : SessionIn h A) where

  private
    f = gives h k x

    to-session : (r : Maybe Nat) → Least k L (gives-from k (notes h L x)) r → Least k L f r
    to-session (just e) (a , (b , c)) = a , (subst (k ≤_) (sym (gives-is h L k e x a)) b , λ j p → subst (λ n → suc n ≤ k) (sym (gives-is h L k j x (≤-trans j e L (before j e p) a))) (c j p))
      where
      before : (j e : Nat) → suc j ≤ e → j ≤ e
      before zero    e       p = tt
      before (suc j) (suc e) p = before j e p
    to-session nothing  p = subst (λ n → suc n ≤ k) (sym (gives-is h L k L x (≤-refl L))) p

    kept : keep-on h k L x ≡ from-left L (walk h L k x)
    kept with walk h L k x
    ... | just _  = refl
    ... | nothing = refl

    kept-least : (m : Maybe Nat) → Leaves k L (gives-from k (notes h L x)) m → Least k L f (from-left L m)
    kept-least (just r) (_ , p) = to-session (just (L - r)) p
    kept-least nothing  p       = to-session nothing p

  -- The same place. It makes one request for each transition, and none twice.
  going-on : keep-on h k L x ≡ result h k L x
  going-on = trans kept (one-result k L f (λ i j p _ → grows h k x i j p) _ _ (kept-least (walk h L k x) (walks h L k x)) (found h k L x))

------------------------------------------------------------------------
-- A stored number for the place

module _ (first : Nat) (t : Tree A) (h : Keeping) (rs : List Request) where

  private
    x₀ = by-rounds first t
    y  = snd (serve rs x₀)

  -- The session after a history of requests.
  reached : SessionIn h A
  reached = snd (serve-in h rs (by-rounds-in h first t))

  private
    beside : Alike h reached y
    beside = snd (serve-alike h rs _ _ (opened-alike-in h first t))

    used-is : (k L : Nat) → used-by (k answers-within L) y ≡ costs h k reached L
    used-is k L = sym (trans (costs-is h L k L reached (≤-refl L)) (trans (cong (λ n → made (read k L n)) (notes-alike h L reached y beside)) (cong made (Listed.read-is k L L y (≤-refl L)))))

    at-end : (r : Request) (rs : List Request) (x : SessionIn h A) → snd (serve-in h (rs ++ (r ∷ [])) x) ≡ snd (more-in h r (snd (serve-in h rs x)))
    at-end r []        x = refl
    at-end r (r′ ∷ rs) x = at-end r rs (snd (more-in h r′ x))

    opaque
      unfolding resume-at

      resume-is : (h : Keeping) (T : Nat) → resume-at h first t T ≡ snd (serve-in h ((T answers-within T) ∷ []) (by-rounds-in h first t))
      resume-is h T = trans (lefts (more-counted-in h (T answers-within T) (by-rounds-in h first t))) (cong snd (same-reply-in h (T answers-within T) (by-rounds-in h first t)))
        where
        lefts : (r : ReplyIn h A) → ReplyIn.left-in r ≡ snd (uncounted-in r)
        lefts (reply-in _ _ _) = refl

  -- If the history has the number N, and `locate` returns e, then N + e brings either store
  -- to where the k-th answer has just come: no caller can tell it from the session that is
  -- left by the request for k answers.
  checkpoint : (h′ : Keeping) (k L e : Nat) → result h k L reached ≡ just e
             → (q : Nat) → notes h′ q (resume-at h′ first t (number-of first t h rs + e)) ≡ notes h q (snd (more-in h (k answers-within L) reached))
  checkpoint h′ k L e found q =
    trans (cong (λ T → notes h′ q (resume-at h′ first t T)) number)
      (trans (cong (notes h′ q) (resume-is h′ M))
        (trans (same-place first t h′ h ((M answers-within M) ∷ []) history (real first t M (at-most-all first t history)) q)
          (cong (notes h q) (at-end r rs (by-rounds-in h first t)))))
    where
    r = k answers-within L
    history = rs ++ (r ∷ [])
    M = spent history x₀
    number : number-of first t h rs + e ≡ M
    number = trans (cong (_+ e) (same-numbers first t h rs)) (trans (cong (spent rs x₀ +_) (sym (trans (+-zero (used-by r y)) (trans (used-is k L) (as-costs h k L reached e found))))) (sym (spent-++ rs (r ∷ []) x₀)))
