{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA24A, what holds of the guarded client, for every tree, first limit, store and list
-- of events. N are the transitions of the whole search, T the present number, C the credit.
--
--   `as-accepted`, `seen-as`   it is CA23D's client on the events without the declined moves:
--                   the same client afterwards, and the same shown and charged. So
--   `accounts`, `never-more`   all charges and the credit left are the credit given, and
--   `one-search`    all pages are those of one search on the list;
--   `no-change`     a declined move costs nothing, and all that is seen later is what is seen
--                   without it, the next page first of all (`next-page`);
--   `when-declined`, `when-moved`   a ready session moves just if C is at least T;
--   `would-be-lost` a move declined there would never have come back, whatever followed;
--   `comes-back`    and one that isn't declined does, for just T;
--   `still-able`    by the rule `while-able`, a credit that covers what is missing always will.
--                   So the number is still reached or refused after any events (`decides`).
module CA24A.Right where

open import Kics.Base
open import Kics.Bag using (sym; trans; cong; subst)
open import Kics.Runtime
open import Agda.Builtin.Nat using (_-_; _<_)
open import CA11J.RoundsStores using (Keeping; SessionIn; by-rounds-in; state-in)
open import CA11J.Rounds
open import CA20J.Checkpoint using (all-of-it)
open import CA21A.Counting using (ReplyIn; reply-in; more-counted-in; transitions-in; left-in)
open import CA19J.Runs
open import CA21B.Exact using (read)
open import CA23D.Limited
open import CA23D.Within as W using (client-of; cost-of; shown-of; number-of; credit-of; standing-of)
open import CA24A.Declining

private variable
  A S : Set

------------------------------------------------------------------------
-- Numbers

private
  less : (a b : Nat) → (a < b) ≡ true → suc a ≤ b
  less zero    (suc b) e = tt
  less (suc a) (suc b) e = less a b e

  not-less : (a b : Nat) → (a < b) ≡ false → b ≤ a
  not-less a       zero    e = tt
  not-less (suc a) (suc b) e = not-less a b e

  is-less : (a b : Nat) → suc a ≤ b → (a < b) ≡ true
  is-less zero    (suc b) p = refl
  is-less (suc a) (suc b) p = is-less a b p

  isn't-less : (a b : Nat) → b ≤ a → (a < b) ≡ false
  isn't-less a       zero    p = refl
  isn't-less (suc a) (suc b) p = isn't-less a b p

  take-both : (n a b : Nat) → a ≤ b → a - n ≤ b - n
  take-both zero    a       b       p = p
  take-both (suc n) zero    b       p = tt
  take-both (suc n) (suc a) (suc b) p = take-both n a b p

  either : (a b : Nat) → (a ≤ b) ⊎ (suc b ≤ a)
  either zero    b       = inl tt
  either (suc a) zero    = inr tt
  either (suc a) (suc b) = either a b

  up-to : (a n : Nat) → a ≤ a + n
  up-to a n = subst (_≤ a + n) (+-zero a) (≤-both a a 0 n (≤-refl a) tt)

  not-both : {b : Bool} → b ≡ true → b ≡ false → ⊥
  not-both refl ()

------------------------------------------------------------------------
-- The parts of a guarded step

after : Guarded A → Client A
after (_ charging _ leaving c) = c

charge : Guarded A → Nat
charge (_ charging n leaving _) = n

-- What CA23D's client showed, without the declined moves.
let-in : Seen A × Nat → List (Shown A × Nat) → List (Shown A × Nat)
let-in (passed o , n)     os = (o , n) ∷ os
let-in (declined _ _ , _) os = os

without-declined : List (Seen A × Nat) → List (Shown A × Nat)
without-declined []       = []
without-declined (o ∷ os) = let-in o (without-declined os)

private
  after-through : (m : Step A) → after (let-through m) ≡ client-of m
  after-through (_ costing _ then _) = refl
  charge-through : (m : Step A) → charge (let-through m) ≡ cost-of m
  charge-through (_ costing _ then _) = refl
  after-unmoved : (c : Client A) → after (unmoved c) ≡ c
  after-unmoved (client _ _ _) = refl
  charge-unmoved : (c : Client A) → charge (unmoved c) ≡ 0
  charge-unmoved (client _ _ _) = refl

module _ (ρ : Rule) (build : S → Tree A) (first : Nat) (s : S) where

  private
    t    = build s
    N    = all-of-it first t
    go   = step build first s
    move = guarded ρ build first s

    next : Event → Client A → Client A
    next e c = client-of (go e c)

    Good : Client A → Set
    Good = W.Good build first s

  guarded-all : List Event → Client A → Client A
  guarded-all []       c = c
  guarded-all (e ∷ es) c = guarded-all es (after (move e c))

  charged-all : List Event → Client A → Nat
  charged-all []       c = 0
  charged-all (e ∷ es) c = charge (move e c) + charged-all es (after (move e c))

  -- The events without the declined moves.
  accepted    : List Event → Client A → List Event
  accepted-if : Bool → Event → List Event → Client A → List Event
  accepted []       c = []
  accepted (e ∷ es) c = accepted-if (declines ρ e c) e es c
  accepted-if true  e es c = accepted es c
  accepted-if false e es c = e ∷ accepted es (next e c)

  ----------------------------------------------------------------------
  -- It is CA23D's client on the accepted events

  as-accepted : (es : List Event) (c : Client A) → guarded-all es c ≡ W.after-all build first s (accepted es c) c
  as-accepted []       c = refl
  as-accepted (e ∷ es) c with declines ρ e c
  ... | true  = trans (cong (guarded-all es) (after-unmoved c)) (as-accepted es c)
  ... | false = trans (cong (guarded-all es) (after-through (go e c))) (as-accepted es (next e c))

  charged-as : (es : List Event) (c : Client A) → charged-all es c ≡ W.charged build first s (accepted es c) c
  charged-as []       c = refl
  charged-as (e ∷ es) c with declines ρ e c
  ... | true  = trans (cong (λ n → n + charged-all es (after (unmoved c))) (charge-unmoved c)) (trans (cong (charged-all es) (after-unmoved c)) (charged-as es c))
  ... | false = trans (cong (λ n → n + charged-all es (after (let-through (go e c)))) (charge-through (go e c)))
                  (cong (cost-of (go e c) +_) (trans (cong (charged-all es) (after-through (go e c))) (charged-as es (next e c))))

  private
    show-is : (es : List Event) (m : Step A) → show-then build first s es m ≡ (shown-of m , cost-of m) ∷ show-all build first s es (client-of m)
    show-is es (_ costing _ then _) = refl

    see-through : (es : List Event) (m : Step A) → see-then ρ build first s es (let-through m) ≡ (passed (shown-of m) , cost-of m) ∷ see-all ρ build first s es (client-of m)
    see-through es (_ costing _ then _) = refl

    see-unmoved : (es : List Event) (c : Client A) → see-then ρ build first s es (unmoved c) ≡ (declined (number-of c) (credit-of c) , 0) ∷ see-all ρ build first s es c
    see-unmoved es (client _ _ _) = refl

  seen-as : (es : List Event) (c : Client A) → without-declined (see-all ρ build first s es c) ≡ show-all build first s (accepted es c) c
  seen-as []       c = refl
  seen-as (e ∷ es) c with declines ρ e c
  ... | true  = trans (cong without-declined (see-unmoved es c)) (seen-as es c)
  ... | false = trans (cong without-declined (see-through es (go e c)))
                  (trans (cong ((shown-of (go e c) , cost-of (go e c)) ∷_) (seen-as es (next e c))) (sym (show-is (accepted es (next e c)) (go e c))))

  -- So all that CA23D proves of its client on any events holds here.
  good-after : (es : List Event) (c : Client A) → Good c → Good (guarded-all es c)
  good-after es c f = subst Good (sym (as-accepted es c)) (W.good-after build first s (accepted es c) c f)

  accounts : (es : List Event) (c : Client A) → Good c → charged-all es c + credit-of (guarded-all es c) ≡ credit-of c
  accounts es c f = trans (cong (_+ credit-of (guarded-all es c)) (charged-as es c))
    (trans (cong (λ d → W.charged build first s (accepted es c) c + credit-of d) (as-accepted es c)) (W.accounts build first s (accepted es c) c f))

  never-more : (h : Keeping) (T C : Nat) (es : List Event) → charged-all es (begun build first s h T C) ≤ C
  never-more h T C es = subst (_≤ C) (sym (charged-as es c)) (W.never-more build first s h T C (accepted es c))
    where c = begun build first s h T C

  never-refused : (h : Keeping) (T C : Nat) → T ≤ N → (es : List Event) → standing-of (guarded-all es (begun build first s h T C)) ≡ refused → ⊥
  never-refused h T C p es e = W.never-refused build first s h T C p (accepted es c) (trans (cong standing-of (sym (as-accepted es c))) e)
    where c = begun build first s h T C

  -- The pages that are seen.
  page-of : Seen A × Nat → List (List A × Nat) → List (List A × Nat)
  page-of (passed (answered vs T _) , _) ps = (vs , T) ∷ ps
  page-of _                              ps = ps

  pages-seen : List (Seen A × Nat) → List (List A × Nat)
  pages-seen []       = []
  pages-seen (o ∷ os) = page-of o (pages-seen os)

  private
    page-is : (o : Shown A) (n : Nat) (ps : List (List A × Nat)) → page-of (passed o , n) ps ≡ W.answered-of build first s o ps
    page-is (answered _ _ _)  n ps = refl
    page-is there             n ps = refl
    page-is (suspended _)     n ps = refl
    page-is (out-of-credit _) n ps = refl
    page-is no-such-number    n ps = refl

  pages-as : (es : List Event) (c : Client A) → pages-seen (see-all ρ build first s es c) ≡ W.pages build first s (accepted es c) c
  pages-as []       c = refl
  pages-as (e ∷ es) c with declines ρ e c
  ... | true  = trans (cong pages-seen (see-unmoved es c)) (pages-as es c)
  ... | false = trans (cong pages-seen (see-through es (go e c)))
                  (trans (page-is (shown-of (go e c)) (cost-of (go e c)) _) (cong (W.answered-of build first s (shown-of (go e c))) (pages-as es (next e c))))

  -- Those of one search on the list that began at the number and never stopped.
  one-search : (es : List Event) (c : Client A) → Good c
             → pages-seen (see-all ρ build first s es c) ≡ read (W.served build first s (accepted es c) c) (number-of c) (W.left-after first t (number-of c))
  one-search es c f = trans (pages-as es c) (W.one-search build first s (accepted es c) c f)

  ----------------------------------------------------------------------
  -- A declined move

  Declined : Event → Client A → Set
  Declined e c = declines ρ e c ≡ true

  stays : (e : Event) (c : Client A) → Declined e c → move e c ≡ (declined (number-of c) (credit-of c) charging 0 leaving c)
  stays e c@(client T C z) p = cong (λ b → guard ρ build first s b e c) p

  -- All that is seen later is what would be seen without it.
  no-change : (e : Event) (es : List Event) (c : Client A) → Declined e c
            → see-all ρ build first s (e ∷ es) c ≡ (declined (number-of c) (credit-of c) , 0) ∷ see-all ρ build first s es c
  no-change e es c p = cong (see-then ρ build first s es) (stays e c p)

  -- The next page itself: the answers, the number, the status, and the session behind them.
  next-page : (e : Event) (r : Request) (c : Client A) → Declined e c → move (page r) (after (move e c)) ≡ move (page r) c
  next-page e r c p = cong (λ m → move (page r) (after m)) (stays e c p)

  -- From a ready session, a move is declined just if the credit is below the number.
  when-declined : (h h′ : Keeping) (T C : Nat) (x : SessionIn h A) → suc C ≤ T → Declined (move-to h′) (client T C (ready h x))
  when-declined h h′ T C x p = cong (λ b → if-short b true) (is-less C T p)

  when-moved : (h h′ : Keeping) (T C : Nat) (x : SessionIn h A) → T ≤ C → move (move-to h′) (client T C (ready h x)) ≡ let-through (told 0 (begun build first s h′ T C))
  when-moved h h′ T C x p = cong (λ b → guard ρ build first s (if-short b true) (move-to h′) (client T C (ready h x))) (isn't-less C T p)

  -- Without the guard that move would have been the end: no page and no verdict ever again.
  would-be-lost : (h h′ : Keeping) (T C : Nat) (x : SessionIn h A) → Good (client T C (ready h x)) → Declined (move-to h′) (client T C (ready h x))
                → (es : List Event) → W.Replaying build first s (W.after-all build first s es (next (move-to h′) (client T C (ready h x))))
  would-be-lost h h′ T C x a p es = W.undecided build first s h′ T C short (≤-trans (suc C) T N short (W.within-all first t a)) es
    where
    by : (b : Bool) → b ≡ if-short b true
    by true  = refl
    by false = refl
    short : suc C ≤ T
    short = less C T (trans (by (C < T)) p)

  Ready : (T C : Nat) → Client A → Set
  Ready T C c = Σ Keeping λ h → Σ (SessionIn h A) λ x → c ≡ client T C (ready h x)

  private
    -- What a replay does with calls only.
    works-same : (ws : List Nat) (c : Client A) → guarded-all (W.works build first s ws) c ≡ W.after-all build first s (W.works build first s ws) c
    works-same []       c = refl
    works-same (w ∷ ws) c = trans (cong (guarded-all (W.works build first s ws)) (after-through (go (work w) c))) (works-same ws (next (work w) c))

  -- One that isn't declined comes back with calls for T, and pays just T.
  comes-back : (h h′ : Keeping) (T C : Nat) (x : SessionIn h A) → Good (client T C (ready h x)) → T ≤ C → (ws : List Nat) → T ≤ W.sum build first s ws
             → Ready T (C - T) (guarded-all (move-to h′ ∷ W.works build first s ws) (client T C (ready h x)))
  comes-back h h′ T C x a p ws q = subst (Ready T (C - T)) (sym (trans (cong (λ m → guarded-all (W.works build first s ws) (after m)) (when-moved h h′ T C x p)) (works-same ws (begun build first s h′ T C))))
    (from T (W.within-all first t a) p q)
    where
    at-zero : (ws : List Nat) → W.after-all build first s (W.works build first s ws) (begun build first s h′ 0 C) ≡ begun build first s h′ 0 C
    at-zero []       = refl
    at-zero (w ∷ ws) = at-zero ws
    from : (T : Nat) → T ≤ N → T ≤ C → T ≤ W.sum build first s ws → Ready T (C - T) (W.after-all build first s (W.works build first s ws) (begun build first s h′ T C))
    from zero    v c q = h′ , (by-rounds-in h′ first t , at-zero ws)
    from (suc r) v c q = W.comes-there build first s ws h′ (suc r) C r (by-rounds-in h′ first t) (W.good-begun build first s h′ (suc r) C) v c q

------------------------------------------------------------------------
-- The rule `while-able`

missing : Standing A → Nat
missing (replaying _ r _) = suc r
missing _                 = 0

-- The credit covers what is missing.
Able : Client A → Set
Able (client _ C z) = missing z ≤ C

private
  missing-settled : (h : Keeping) (q : Nat) (x : SessionIn h A) → missing (settled h q x) ≤ q
  missing-settled h zero    x = tt
  missing-settled h (suc q) x with state-in h x
  ... | exhausted = tt
  ... | cut       = ≤-refl q

  missing-begun : (h : Keeping) (T : Nat) (x : SessionIn h A) → missing (missing-from h T x) ≤ T
  missing-begun h zero    x = tt
  missing-begun h (suc r) x = ≤-refl r

module _ (build : S → Tree A) (first : Nat) (s : S) where

  private
    t    = build s
    N    = all-of-it first t
    move = guarded while-able build first s
    all  = guarded-all while-able build first s

    turned-able : {h : Keeping} (T C : Nat) (a : ReplyIn h A) → Able (client-of (turned h T C a))
    turned-able T C (reply-in _ _ _) = tt

    begun-able : (h : Keeping) (T C : Nat) → T ≤ C → Able (begun build first s h T C)
    begun-able h T C p = ≤-trans (missing (missing-from h T (by-rounds-in h first t))) T C (missing-begun h T (by-rounds-in h first t)) p

    move-able : (h h′ : Keeping) (T C r : Nat) (x : SessionIn h A) → suc r ≤ C → (b : Bool) → (C < T) ≡ b
              → Able (after (guard while-able build first s (if-short b (r < C)) (move-to h′) (client T C (replaying h r x))))
    move-able h h′ T C r x f false e = begun-able h′ T C (not-less C T e)
    move-able h h′ T C r x f true  e = subst (λ b → Able (after (guard while-able build first s b (move-to h′) (client T C (replaying h r x))))) (sym (is-less r C f)) f

    ready-able : (h h′ : Keeping) (T C : Nat) (x : SessionIn h A) → (b : Bool) → (C < T) ≡ b
               → Able (after (guard while-able build first s (if-short b true) (move-to h′) (client T C (ready h x))))
    ready-able h h′ T C x false e = begun-able h′ T C (not-less C T e)
    ready-able h h′ T C x true  e = tt

    refused-able : (h′ : Keeping) (T C : Nat) (b : Bool) → Able (after (guard while-able build first s (if-short b false) (move-to h′) (client T C refused)))
    refused-able h′ T C false = tt
    refused-able h′ T C true  = tt

  step-able : (e : Event) (c : Client A) → Able c → Able (after (move e c))
  step-able (work w) (client T C (replaying h r x)) f = subst Able (sym (trans (after-through (step build first s (work w) (client T C (replaying h r x)))) (W.after-work build first s h w T C r x)))
      (≤-trans (missing (settled h (suc r - u) (left-in a))) (suc r - u) (C - u) (missing-settled h (suc r - u) (left-in a)) (take-both u (suc r) C f))
    where
    a = more-counted-in h (whole (granted w C (suc r))) x
    u = transitions-in a
  step-able (work w)     (client T C (ready h x))       f = tt
  step-able (work w)     (client T C refused)           f = tt
  step-able (page r)     (client T C (replaying h _ x)) f = f
  step-able (page r)     (client T C (ready h x))       f = subst Able (sym (after-through (turned h T C (more-counted-in h r x)))) (turned-able T C (more-counted-in h r x))
  step-able (page r)     (client T C refused)           f = tt
  step-able (move-to h′) (client T C (replaying h r x)) f = move-able h h′ T C r x f (C < T) refl
  step-able (move-to h′) (client T C (ready h x))       f = ready-able h h′ T C x (C < T) refl
  step-able (move-to h′) (client T C refused)           f = refused-able h′ T C (C < T)

  still-able : (es : List Event) (c : Client A) → Able c → Able (all es c)
  still-able []       c f = f
  still-able (e ∷ es) c f = still-able es (after (move e c)) (step-able e c f)

  -- Whatever happened, calls for what is missing decide, and for a number of the search they
  -- come there.
  private
    works-of = W.works build first s
    sum      = W.sum build first s

    -- Enough calls, whatever is missing.
    from-any : (c : Client A) → W.Good build first s c → Able c → (ws : List Nat) → missing (standing-of c) ≤ sum ws
             → Σ (Standing A) λ z → (W.after-all build first s (works-of ws) c ≡ client (number-of c) (credit-of (W.after-all build first s (works-of ws) c)) z) × W.Decided build first s z
    from-any (client T C (ready h x)) a f ws q = ready h x , (trans (rest ws) (cong (λ c → client T (credit-of c) (ready h x)) (sym (rest ws))) , tt)
      where
      rest : (ws : List Nat) → W.after-all build first s (works-of ws) (client T C (ready h x)) ≡ client T C (ready h x)
      rest []       = refl
      rest (w ∷ ws) = rest ws
    from-any (client T C refused) a f ws q = refused , (trans (rest ws) (cong (λ c → client T (credit-of c) refused) (sym (rest ws))) , tt)
      where
      rest : (ws : List Nat) → W.after-all build first s (works-of ws) (client T C refused) ≡ client T C refused
      rest []       = refl
      rest (w ∷ ws) = rest ws
    from-any c@(client T C (replaying h r x)) g@(d , (a , (e , p))) f ws q = by (either T N)
      where
      Result = Σ (Standing A) λ z → (W.after-all build first s (works-of ws) c ≡ client T (credit-of (W.after-all build first s (works-of ws) c)) z) × W.Decided build first s z
      is : {C′ : Nat} {z : Standing A} → W.after-all build first s (works-of ws) c ≡ client T C′ z → W.after-all build first s (works-of ws) c ≡ client T (credit-of (W.after-all build first s (works-of ws) c)) z
      is {C′} {z} o = trans o (cong (λ c → client T (credit-of c) z) (sym o))
      by : (T ≤ N) ⊎ (suc N ≤ T) → Result
      by (inl v) = let h′ , (x′ , o) = W.comes-there build first s ws h T C r x g v f q in ready h′ x′ , (is o , tt)
      by (inr v) = on (remaining (suc d) N p)
        where
        on : (Σ Nat λ L → N ≡ suc d + L) → Result
        on (L , i) = refused , (is (W.finds-out build first s ws h T C r d L x a e n v (≤-trans (suc L) (suc r) C less-left f) (≤-trans (suc L) (suc r) (sum ws) less-left q)) , tt)
          where
          n : d + suc L ≡ N
          n = trans (+-suc d L) (sym i)
          off : (d : Nat) {a b : Nat} → d + a ≤ d + b → a ≤ b
          off zero    p = p
          off (suc d) p = off d p
          less-left : suc L ≤ suc r
          less-left = off d {suc L} {suc r} (subst (_≤ d + suc r) (sym n) (subst (N ≤_) (sym e) (≤-trans N (suc N) T (≤-suc N N (≤-refl N)) v)))

  -- From a credit that covers the number: after any events, calls for what is missing then
  -- come to a verdict. (The number may have grown by pages, so it is the one of that moment.)
  decides : (h : Keeping) (T C : Nat) → T ≤ C → (es : List Event) → let c = all es (begun build first s h T C) in
            (ws : List Nat) → missing (standing-of c) ≤ sum ws → W.Decided build first s (standing-of (all (works-of ws) c))
  decides h T C p es ws q =
    let z , (o , i) = from-any c (good-after while-able build first s es (begun build first s h T C) (W.good-begun build first s h T C)) (still-able es (begun build first s h T C) (begun-able h T C p)) ws q
    in subst (W.Decided build first s) (sym (trans (cong standing-of (same ws c)) (cong standing-of o))) i
    where
    c = all es (begun build first s h T C)
    same : (ws : List Nat) (c : Client A) → all (works-of ws) c ≡ W.after-all build first s (works-of ws) c
    same []       c = refl
    same (w ∷ ws) c = trans (cong (all (works-of ws)) (after-through (step build first s (work w) c))) (same ws (client-of (step build first s (work w) c)))
