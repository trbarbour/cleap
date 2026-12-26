{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA21D, what the check in parts says, and what it costs. It is CA20J's `resume`
-- cut into pieces. For every tree, first limit and number T:
--
--   `divided`     only the sum of the allowances matters, for the verdict and all it holds;
--   `finished`    with T transitions allowed, or as many as the whole search has, the answer
--                 is that of `resume`;
--   `unfinished`  with less than both it is pending, and never invalid;
--   `never-wrong` so whatever is answered at any time is the answer of `resume`;
--   `each-call`, `all-calls`  a call makes at most its allowance, and all calls together no
--                 more than T and no more than the whole search has.
module CA21D.Right where

open import Kics.Base
open import Kics.Bag using (sym; trans; cong; subst)
open import Kics.Runtime
open import Agda.Builtin.Nat using (_-_; _<_)
open import CA14G.Machine using (module Keep)
open import CA14G.Demand using (ticks)
open import CA11J.Rounds
open import CA19J.Runs using (+-zero; ≤-trans; one-too-many)
open import CA20J.Checkpoint
open import CA20J.Remaining using (Ends; status-of; ends)
open import CA21D.Checking
open Keep using (Search; search′; state; tick)

private variable
  A : Set

sum : List Nat → Nat
sum []       = 0
sum (w ∷ ws) = w + sum ws

private
  +-assoc : (a b c : Nat) → (a + b) + c ≡ a + (b + c)
  +-assoc zero    b c = refl
  +-assoc (suc a) b c = cong suc (+-assoc a b c)

  once : {B : Set} {a b : B} → just a ≡ just b → a ≡ b
  once {a = a} e = cong (λ { (just x) → x ; nothing → a }) e

  smaller-suc : (a b : Nat) → smaller (suc a) (suc b) ≡ suc (smaller a b)
  smaller-suc a b with a < b
  ... | true  = refl
  ... | false = refl

------------------------------------------------------------------------
-- The same, one transition after the other

module _ {first : Nat} {t : Tree A} {T : Nat} where

  -- At most w transitions, when R are missing.
  slowly : (w R : Nat) → Search A → Checked first t T
  slowly w       zero    s                                   = success (paused s)
  slowly w       (suc r) (search′ g (state vs [] []))        = invalid
  slowly zero    (suc r) s@(search′ g (state vs [] (_ ∷ _))) = pending (r left-from s)
  slowly zero    (suc r) s@(search′ g (state vs (_ ∷ _) _))  = pending (r left-from s)
  slowly (suc w) (suc r) s@(search′ g (state vs [] (_ ∷ _))) = slowly w r (tick by-one s)
  slowly (suc w) (suc r) s@(search′ g (state vs (_ ∷ _) _))  = slowly w r (tick by-one s)

  settle-is : (R : Nat) (s : Search A) → settle R s ≡ slowly 0 R s
  settle-is zero    s                                 = refl
  settle-is (suc r) (search′ g (state vs [] []))      = refl
  settle-is (suc r) (search′ g (state vs [] (_ ∷ _))) = refl
  settle-is (suc r) (search′ g (state vs (_ ∷ _) _))  = refl

  private
    part-is : (w R : Nat) (s : Search A) → part R (smaller w R) s ≡ slowly w R s
    part-is zero    zero    s = refl
    part-is (suc w) zero    s = refl
    part-is zero    (suc r) s = settle-is (suc r) s
    part-is (suc w) (suc r) s = trans (cong (λ n → part (suc r) n s) (smaller-suc w r)) (by s)
      where
      by : (s : Search A) → part (suc r) (suc (smaller w r)) s ≡ slowly (suc w) (suc r) s
      by (search′ g (state vs [] []))        = refl
      by s@(search′ g (state vs [] (_ ∷ _))) = part-is w r (tick by-one s)
      by s@(search′ g (state vs (_ ∷ _) _))  = part-is w r (tick by-one s)

  opaque
    unfolding continue

    -- What is settled stays, and what is pending goes on as if it hadn't stopped.
    continue-slowly : (w w′ R : Nat) (s : Search A) → continue w′ (slowly w R s) ≡ slowly (w + w′) R s
    continue-slowly w       w′ zero    s                                   = refl
    continue-slowly w       w′ (suc r) (search′ g (state vs [] []))        = refl
    continue-slowly zero    w′ (suc r) s@(search′ g (state vs [] (_ ∷ _))) = part-is w′ (suc r) s
    continue-slowly zero    w′ (suc r) s@(search′ g (state vs (_ ∷ _) _))  = part-is w′ (suc r) s
    continue-slowly (suc w) w′ (suc r) s@(search′ g (state vs [] (_ ∷ _))) = continue-slowly w w′ r (tick by-one s)
    continue-slowly (suc w) w′ (suc r) s@(search′ g (state vs (_ ∷ _) _))  = continue-slowly w w′ r (tick by-one s)

    -- From any pause at all, also one that a client made up.
    split : (w w′ : Nat) (v : Checked first t T) → continue w′ (continue w v) ≡ continue (w + w′) v
    split w w′ (success r)               = refl
    split w w′ invalid                   = refl
    split w w′ (pending (r left-from s)) = trans (cong (continue w′) (part-is w (suc r) s)) (trans (continue-slowly w w′ (suc r) s) (sym (part-is (w + w′) (suc r) s)))

  parts-slowly : (ws : List Nat) (w R : Nat) (s : Search A) → in-parts ws (slowly w R s) ≡ slowly (w + sum ws) R s
  parts-slowly []        w R s = cong (λ n → slowly n R s) (sym (+-zero w))
  parts-slowly (w′ ∷ ws) w R s = trans (cong (in-parts ws) (continue-slowly w w′ R s)) (trans (parts-slowly ws (w + w′) R s) (cong (λ n → slowly n R s) (+-assoc w w′ (sum ws))))

module _ (first : Nat) (t : Tree A) (T : Nat) where

  private
    s₀ = resumed (by-rounds first t)
    c  = having-spent {first = first} {t = t} T
    N  = all-of-it first t

  from-start : (ws : List Nat) → in-parts ws (start first t T) ≡ slowly (sum ws) T s₀
  from-start ws = trans (cong (in-parts ws) (settle-is T s₀)) (parts-slowly ws 0 T s₀)

  divided : (ws ws′ : List Nat) → sum ws ≡ sum ws′ → in-parts ws (start first t T) ≡ in-parts ws′ (start first t T)
  divided ws ws′ e = trans (from-start ws) (trans (cong (λ w → slowly w T s₀) e) (sym (from-start ws′)))

------------------------------------------------------------------------
-- What it says

  private
    -- Which of the three it is, when the search has n transitions left.
    data Said (w R n : Nat) (s : Search A) (v : Checked first t T) : Set where
      reached : R ≤ w → R ≤ n → v ≡ success (paused (ticks by-one R s)) → Said w R n s v
      too-far : suc n ≤ R → n ≤ w → v ≡ invalid → Said w R n s v
      stopped : (d : Nat) → R ≡ w + suc d → suc w ≤ n → v ≡ pending (d left-from ticks by-one w s) → Said w R n s v

    one-more-said : {w r n : Nat} {s : Search A} {v : Checked first t T} → Said w r n (tick by-one s) v → Said (suc w) (suc r) (suc n) s v
    one-more-said (reached p q i)   = reached p q i
    one-more-said (too-far p q i)   = too-far p q i
    one-more-said (stopped d k p i) = stopped d (cong suc k) p i

    said : (w R n : Nat) (s : Search A) → Ends n s → Said w R n s (slowly w R s)
    said w       zero    n       s                                   e        = reached tt tt refl
    said w       (suc r) zero    (search′ g (state vs [] []))        e        = too-far tt tt refl
    said w       (suc r) zero    (search′ g (state vs [] (_ ∷ _)))   ()
    said w       (suc r) zero    (search′ g (state vs (_ ∷ _) _))    ()
    said w       (suc r) (suc n) (search′ g (state vs [] []))        (() , _)
    said zero    (suc r) (suc n) (search′ g (state vs [] (_ ∷ _)))   e        = stopped r refl tt refl
    said zero    (suc r) (suc n) (search′ g (state vs (_ ∷ _) _))    e        = stopped r refl tt refl
    said (suc w) (suc r) (suc n) s@(search′ g (state vs [] (_ ∷ _))) (_ , e)  = one-more-said (said w r n (tick by-one s) e)
    said (suc w) (suc r) (suc n) s@(search′ g (state vs (_ ∷ _) _))  (_ , e)  = one-more-said (said w r n (tick by-one s) e)

    said-first : (ws : List Nat) → Said (sum ws) T N s₀ (in-parts ws (start first t T))
    said-first ws = subst (Said (sum ws) T N s₀) (sym (from-start ws)) (said (sum ws) T N s₀ (snd (ends s₀)))

    replayed-is : replay-all c ≡ paused (ticks by-one T s₀)
    replayed-is = to-the-last T T (by-rounds first t) (≤-refl T)

    more-than : (a d : Nat) → a + suc d ≤ a → ⊥
    more-than (suc a) d p = more-than a d p

  -- Nothing if it isn't settled, and then what `resume` would say.
  answered : Checked first t T → Maybe (Maybe (List A × Session A))
  answered (success r) = just (just r)
  answered invalid     = just nothing
  answered (pending _) = nothing

  finished : (ws : List Nat) → (T ≤ sum ws) ⊎ (N ≤ sum ws) → answered (in-parts ws (start first t T)) ≡ just (resume {first = first} {t = t} (having-spent T))
  finished ws enough with in-parts ws (start first t T) | said-first ws
  ... | _ | reached _ p refl = cong just (sym (trans (resumed-real first t T p) (cong just replayed-is)))
  ... | _ | too-far p _ refl = cong just (sym (fst (refused-other first t T p)))
  ... | _ | stopped d k p refl = ⊥-elim (by enough)
    where
    by : (T ≤ sum ws) ⊎ (N ≤ sum ws) → ⊥
    by (inl q) = more-than (sum ws) d (subst (_≤ sum ws) k q)
    by (inr q) = one-too-many (sum ws) (≤-trans (suc (sum ws)) N (sum ws) p q)

  -- What is held then is the search after just these transitions, and what is missing.
  unfinished : (ws : List Nat) → suc (sum ws) ≤ T → suc (sum ws) ≤ N → Σ Nat λ d → (T ≡ sum ws + suc d) × (in-parts ws (start first t T) ≡ pending (d left-from ticks by-one (sum ws) s₀))
  unfinished ws p q with in-parts ws (start first t T) | said-first ws
  ... | _ | reached r _ _ = ⊥-elim (one-too-many (sum ws) (≤-trans (suc (sum ws)) T (sum ws) p r))
  ... | _ | too-far _ r _ = ⊥-elim (one-too-many (sum ws) (≤-trans (suc (sum ws)) N (sum ws) q r))
  ... | _ | stopped d k _ e = d , (k , e)

  never-wrong : (ws : List Nat) (x : Maybe (List A × Session A)) → answered (in-parts ws (start first t T)) ≡ just x → x ≡ resume {first = first} {t = t} (having-spent T)
  never-wrong ws x e with in-parts ws (start first t T) | said-first ws | finished ws
  ... | _ | reached p _ refl   | f = once (trans (sym e) (f (inl p)))
  ... | _ | too-far _ p refl   | f = once (trans (sym e) (f (inr p)))
  ... | _ | stopped _ _ _ refl | f = ⊥-elim (none e)
    where
    none : {B : Set} {b : B} → nothing ≡ just b → ⊥
    none ()

------------------------------------------------------------------------
-- What it costs

-- The transitions of `walk`, counted along its own steps.
walked : Nat → Search A → Nat
walked zero    s                                   = zero
walked (suc n) (search′ g (state vs [] []))        = zero
walked (suc n) s@(search′ g (state vs [] (_ ∷ _))) = suc (walked n (tick by-one s))
walked (suc n) s@(search′ g (state vs (_ ∷ _) _))  = suc (walked n (tick by-one s))

module _ {first : Nat} {t : Tree A} {T : Nat} where

  made : Nat → Checked first t T → Nat
  made w (pending (r left-from s)) = walked (smaller w (suc r)) s
  made w _                         = zero

  made-in : List Nat → Checked first t T → Nat
  made-in []       v = zero
  made-in (w ∷ ws) v = made w v + made-in ws (continue w v)

  private
    walked-most : (n : Nat) (s : Search A) → walked n s ≤ n
    walked-most zero    s                                   = tt
    walked-most (suc n) (search′ g (state vs [] []))        = tt
    walked-most (suc n) s@(search′ g (state vs [] (_ ∷ _))) = walked-most n (tick by-one s)
    walked-most (suc n) s@(search′ g (state vs (_ ∷ _) _))  = walked-most n (tick by-one s)

    smaller-first : (a b : Nat) → smaller a b ≤ a
    smaller-first zero    zero    = tt
    smaller-first zero    (suc b) = tt
    smaller-first (suc a) zero    = tt
    smaller-first (suc a) (suc b) = subst (_≤ suc a) (sym (smaller-suc a b)) (smaller-first a b)

  each-call : (w : Nat) (v : Checked first t T) → made w v ≤ w
  each-call w (success _)               = tt
  each-call w invalid                   = tt
  each-call w (pending (r left-from s)) = ≤-trans (walked (smaller w (suc r)) s) (smaller w (suc r)) w (walked-most (smaller w (suc r)) s) (smaller-first w (suc r))

  private
    -- Of w transitions, when R are missing.
    paid : (w R : Nat) → Search A → Nat
    paid w       zero    s                                   = zero
    paid w       (suc r) (search′ g (state vs [] []))        = zero
    paid zero    (suc r) s                                   = zero
    paid (suc w) (suc r) s@(search′ g (state vs [] (_ ∷ _))) = suc (paid w r (tick by-one s))
    paid (suc w) (suc r) s@(search′ g (state vs (_ ∷ _) _))  = suc (paid w r (tick by-one s))

    walked-is : (w R : Nat) (s : Search A) → walked (smaller w R) s ≡ paid w R s
    walked-is zero    zero    s = refl
    walked-is (suc w) zero    s = refl
    walked-is zero    (suc r) (search′ g (state vs [] []))      = refl
    walked-is zero    (suc r) (search′ g (state vs [] (_ ∷ _))) = refl
    walked-is zero    (suc r) (search′ g (state vs (_ ∷ _) _))  = refl
    walked-is (suc w) (suc r) s = trans (cong (λ n → walked n s) (smaller-suc w r)) (by s)
      where
      by : (s : Search A) → walked (suc (smaller w r)) s ≡ paid (suc w) (suc r) s
      by (search′ g (state vs [] []))        = refl
      by s@(search′ g (state vs [] (_ ∷ _))) = cong suc (walked-is w r (tick by-one s))
      by s@(search′ g (state vs (_ ∷ _) _))  = cong suc (walked-is w r (tick by-one s))

    paid-on : (w w′ R : Nat) (s : Search A) → paid w R s + made w′ (slowly w R s) ≡ paid (w + w′) R s
    paid-on w       w′ zero    s                                   = refl
    paid-on w       w′ (suc r) (search′ g (state vs [] []))        = refl
    paid-on zero    w′ (suc r) s@(search′ g (state vs [] (_ ∷ _))) = walked-is w′ (suc r) s
    paid-on zero    w′ (suc r) s@(search′ g (state vs (_ ∷ _) _))  = walked-is w′ (suc r) s
    paid-on (suc w) w′ (suc r) s@(search′ g (state vs [] (_ ∷ _))) = cong suc (paid-on w w′ r (tick by-one s))
    paid-on (suc w) w′ (suc r) s@(search′ g (state vs (_ ∷ _) _))  = cong suc (paid-on w w′ r (tick by-one s))

    paid-in : (ws : List Nat) (w R : Nat) (s : Search A) → paid w R s + made-in ws (slowly w R s) ≡ paid (w + sum ws) R s
    paid-in []        w R s = trans (+-zero (paid w R s)) (cong (λ n → paid n R s) (sym (+-zero w)))
    paid-in (w′ ∷ ws) w R s = trans (sym (+-assoc (paid w R s) (made w′ (slowly w R s)) _))
      (trans (cong (λ v → (paid w R s + made w′ (slowly w R s)) + made-in ws v) (continue-slowly w w′ R s))
        (trans (cong (_+ made-in ws (slowly (w + w′) R s)) (paid-on w w′ R s)) (trans (paid-in ws (w + w′) R s) (cong (λ n → paid n R s) (+-assoc w w′ (sum ws))))))

    paid-nothing : (R : Nat) (s : Search A) → paid 0 R s ≡ 0
    paid-nothing zero    s                                 = refl
    paid-nothing (suc r) (search′ g (state vs [] []))      = refl
    paid-nothing (suc r) (search′ g (state vs [] (_ ∷ _))) = refl
    paid-nothing (suc r) (search′ g (state vs (_ ∷ _) _))  = refl

    paid-most : (w R n : Nat) (s : Search A) → Ends n s → (paid w R s ≤ w) × ((paid w R s ≤ R) × (paid w R s ≤ n))
    paid-most w       zero    n       s                                   e       = tt , (tt , tt)
    paid-most w       (suc r) n       (search′ g (state vs [] []))        e       = tt , (tt , tt)
    paid-most zero    (suc r) n       (search′ g (state vs [] (_ ∷ _)))   e       = tt , (tt , tt)
    paid-most zero    (suc r) n       (search′ g (state vs (_ ∷ _) _))    e       = tt , (tt , tt)
    paid-most (suc w) (suc r) zero    (search′ g (state vs [] (_ ∷ _)))   ()
    paid-most (suc w) (suc r) zero    (search′ g (state vs (_ ∷ _) _))    ()
    paid-most (suc w) (suc r) (suc n) s@(search′ g (state vs [] (_ ∷ _))) (_ , e) = paid-most w r n (tick by-one s) e
    paid-most (suc w) (suc r) (suc n) s@(search′ g (state vs (_ ∷ _) _))  (_ , e) = paid-most w r n (tick by-one s) e

    s₀ = resumed (by-rounds first t)

    all-paid : (ws : List Nat) → made-in ws (start first t T) ≡ paid (sum ws) T s₀
    all-paid ws = trans (cong (made-in ws) (settle-is T s₀))
      (trans (cong (_+ made-in ws (slowly 0 T s₀)) (sym (paid-nothing T s₀))) (paid-in ws 0 T s₀))

  -- No transition is made twice, however often the check stops, and none past the end.
  all-calls : (ws : List Nat) → (made-in ws (start first t T) ≤ sum ws) × ((made-in ws (start first t T) ≤ T) × (made-in ws (start first t T) ≤ all-of-it first t))
  all-calls ws = subst (λ m → (m ≤ sum ws) × ((m ≤ T) × (m ≤ all-of-it first t))) (sym (all-paid ws))
    (paid-most (sum ws) T (all-of-it first t) s₀ (snd (ends s₀)))

  -- And the cost is the same however the allowance is divided.
  same-cost : (ws ws′ : List Nat) → sum ws ≡ sum ws′ → made-in ws (start first t T) ≡ made-in ws′ (start first t T)
  same-cost ws ws′ e = trans (all-paid ws) (trans (cong (λ w → paid w T s₀) e) (sym (all-paid ws′)))
