{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA37S, fairness over many solves, in CA37D's rotation. CA37D proved it for a single probe. Here regions may be cut in between, as often as they like.
--   A region waits if it stays a region, isn't done and isn't asked. While it waits, each part of each other region gets at most one probe more than
-- what was paid for the one that waits. So with p paid for it and r regions in the end, there are at most r · (p + 1) probes (`soon-served`).
-- If credit and budget pay for more, it doesn't wait all the time: it is its turn before, or it is done or cut (`its-turn-comes`).
module CA37S.Fair where

open import Kics.Base
open import Agda.Builtin.Nat using (_<_)
open import Kics.Bag using (sym ; trans ; cong ; subst)
open import Kics.Runtime using (_≤_ ; ≤-refl)
open import CA10E.Budgets using (≤-trans)
open import CA13D.Arithmetic using (_≤ᵇ_ ; choose ; +-mono ; +-assoc ; +-comm ; +-zero)
open import CA13H.Language using (Var)
open import CA15C.Finite using (size)
open import CA29D.Forest using (Family ; at)
open import CA30E.Grow using (same)
open import CA30R.Ledger using (Ledger ; fresh ; low ; high ; look ; triple-solved)
open import CA30R.Spend using (pair ; triple)
open import CA31P.Hints using (Hints)
open import CA31R.Splits using (module Keeps)
open import CA31R.Tight using (Step)
open import CA32D.Many using (Choice)
open import CA32E.Ready using (with-zeros)
open import CA32P.Escape using (Order)
open import CA32R.Combined using (many-bounds)
open import CA33D.Classes using (is-zero)
open import CA33F.Tail using (Known ; known ; in-round ; ledger ; Asked ; plain ; wanted ; question ; worth)
open import CA34H.Cliques using (apart)
open import CA34K.Once using (Each)
open import CA35K.Record using (store)
open import CA35S.Probes using (probe)
open import CA36D.Regions using (regions)
open import CA36D.Split using (one-if ; times ; exactly-once ; its-region)
open import CA36S.Right using (Answer-to)
open import CA36S.Writes using (Still ; pair-still ; store-still)
open import CA37D.Accounts
open import CA37D.Client using (module Regional)
open import CA37D.Own using (same-self ; Single ; payer)
open import CA37D.Turns hiding (turn)
open import CA37L.Answers using (Even ; even-both ; even-pair ; even-triple ; even-fresh ; even-zeros)
open import CA37L.Paths using (linked ; Path ; here ; _over_ ; path-stays ; connected)
open import CA37S.Right using (module Alike)
open import CA37S.Stay using (only-one)

private variable
  A : Set
  n : Nat

------------------------------------------------------------------------
-- 1. Regions never join.

private
  differ : {b : Bool} → b ≡ true → b ≡ false → A
  differ {b = true}  _ ()
  differ {b = false} ()

-- Each region lies in one of those before.
in-one-before : {t u : Ledger n} → Still t u → Even u → (k : Region n) → k ∈ regions u → (x : Var n) → x ∈ k → Σ (Region n) λ g → (g ∈ regions t) × ((y : Var n) → y ∈ k → y ∈ g)
in-one-before {t = t} {u} S E k i x j = let g , l , m = its-region t x in g , l , λ y o → path-stays t g l m (before (connected u (even-both u E) k i x y j o))
  where
  was : (a b : Var _) → apart u a b ≡ false → apart t a b ≡ false
  was a b e = by (apart t a b) refl
    where
    by : (c : Bool) → apart t a b ≡ c → c ≡ false
    by false _ = refl
    by true  f = differ (S a b f) e
  before : {a b : Var _} → Path u a b → Path t a b
  before here                              = here
  before (_over_ {b = b} {c = c} p (linked e f)) = before p over linked (was b c e) (was c b f)

-- What an answer does. The client only asks for a pair whose number is open, so it wasn't known to be empty.
module _ {ns : Family Nat n} (t : Known n) (q : Asked n) (o : worth ns t q ≡ true) (u : Ledger n) where

  private
    stays-even : (t : Ledger n) (v : Nat) (os : List (Order n)) → Even t → Even (store t v os)
    stays-even t v []                 E = E
    stays-even t v ((a , b , c) ∷ os) E = stays-even (triple-solved t a b c v) v os (even-triple t a b c v E)

    not-empty : (l h : Nat) {c : Bool} → choose (l < h) c false ≡ true → is-zero h ≡ false
    not-empty l       (suc h) _ = refl
    not-empty zero    zero    ()
    not-empty (suc l) zero    ()

  still-even : Answer-to (question q) (ledger t) u → Even (ledger t) → Still (ledger t) u × Even u
  still-even a E = by q o a
    where
    triples : (a b c : Var n) → Answer-to (triple a b c) (ledger t) u → Still (ledger t) u × Even u
    triples a b c (v , os , refl , _) = store-still (ledger t) v os , stays-even (ledger t) v os E
    by : (q : Asked n) → worth ns t q ≡ true → Answer-to (question q) (ledger t) u → Still (ledger t) u × Even u
    by (plain (pair a b)) o (v , refl) = pair-still (ledger t) a b v open-one (trans (cong is-zero (E b a)) open-one) , even-pair (ledger t) a b v E
      where
      open-one = not-empty (low (look (ledger t) a b)) (high (look (ledger t) a b)) o
    by (plain (triple a b c)) _ x = triples a b c x
    by (wanted _ _ a b c)     _ x = triples a b c x

------------------------------------------------------------------------
-- 2. Payments for some of the members

private
  older : Region (suc n) → Region n
  older []          = []
  older (inl _ ∷ g) = older g
  older (inr a ∷ g) = a ∷ older g

  times-older : (a : Var n) (g : Region (suc n)) → times a (older g) ≡ times (inr a) g
  times-older a []          = refl
  times-older a (inl _ ∷ g) = times-older a g
  times-older a (inr b ∷ g) = cong (one-if (same a b) +_) (times-older a g)

  so-often : Nat → Nat → Nat
  so-often zero    x = 0
  so-often (suc k) x = x + so-often k x

  swapped : (a b c : Nat) → a + (b + c) ≡ b + (a + c)
  swapped a b c = trans (sym (+-assoc a b c)) (trans (cong (_+ c) (+-comm a b)) (+-assoc b a c))

  newest-apart : (c : Family Nat n) (x : Nat) (g : Region (suc n)) → paid-for (c , x) g ≡ so-often (times {suc n} (inl tt) g) x + paid-for c (older g)
  newest-apart c x []          = refl
  newest-apart c x (inl _ ∷ g) = trans (cong (x +_) (newest-apart c x g)) (sym (+-assoc x (so-often (times (inl tt) g) x) (paid-for c (older g))))
  newest-apart c x (inr a ∷ g) = trans (cong (at c a +_) (newest-apart c x g)) (swapped (at c a) (so-often (times (inl tt) g) x) (paid-for c (older g)))

  more-often : (k l x : Nat) → k ≤ l → so-often k x ≤ so-often l x
  more-often zero    l       x _ = tt
  more-often (suc k) (suc l) x h = +-mono x x (so-often k x) (so-often l x) (≤-refl x) (more-often k l x h)
  more-often (suc k) zero    x ()

paid-under : (c : Family Nat n) (k g : Region n) → ((a : Var n) → times a k ≤ times a g) → paid-for c k ≤ paid-for c g
paid-under {zero}  _       []      g _ = tt
paid-under {zero}  _       (() ∷ _)
paid-under {suc n} (c , x) k g h = subst (_≤ paid-for (c , x) g) (sym (newest-apart c x k)) (subst (so-often (times {suc n} (inl tt) k) x + paid-for c (older k) ≤_) (sym (newest-apart c x g))
  (+-mono (so-often (times (inl tt) k) x) (so-often (times (inl tt) g) x) (paid-for c (older k)) (paid-for c (older g)) (more-often (times (inl tt) k) (times (inl tt) g) x (h (inl tt)))
    (paid-under c (older k) (older g) λ a → subst (_≤ times a (older g)) (sym (times-older a k)) (subst (times (inr a) k ≤_) (sym (times-older a g)) (h (inr a))))))

private
  in-there : (a : Var n) (g : Region n) → a ∈ g → Σ Nat λ k → times a g ≡ suc k
  in-there a (b ∷ g) (inl e) = times a g , cong (λ c → one-if c + times a g) (trans (cong (same a) e) (same-self a))
  in-there a (b ∷ g) (inr i) = by (one-if (same a b)) (in-there a g i)
    where
    by : (j : Nat) → Σ Nat (λ k → times a g ≡ suc k) → Σ Nat λ k → j + times a g ≡ suc k
    by zero    r       = r
    by (suc j) (k , e) = j + times a g , refl

  out-there : (a : Var n) (g : Region n) {k : Nat} → times a g ≡ suc k → a ∈ g
  out-there a []      ()
  out-there a (b ∷ g) e = by (same a b) refl
    where
    same-eq : {n : Nat} (a b : Var n) → same a b ≡ true → a ≡ b
    same-eq {suc n} (inl _) (inl _) e = refl
    same-eq {suc n} (inl _) (inr _) ()
    same-eq {suc n} (inr _) (inl _) ()
    same-eq {suc n} (inr a) (inr b) e = cong inr (same-eq a b e)
    by : (c : Bool) → same a b ≡ c → a ∈ (b ∷ g)
    by true  f = inl (sym (same-eq a b f))
    by false f = inr (out-there a g (trans (sym (cong (λ c → one-if c + times a g) f)) e))

  -- A member of a region without repetitions is there as often as in any region that has it.
  once-each : (k g : Region n) → Single k → ((x : Var n) → x ∈ k → x ∈ g) → (a : Var n) → times a k ≤ times a g
  once-each k g S h a = by (times a k) refl (S a)
    where
    by : (i : Nat) → times a k ≡ i → (i ≡ 0) ⊎ (i ≡ 1) → i ≤ times a g
    by zero          _ _ = tt
    by (suc zero)    e _ = let j , f = in-there a g (h a (out-there a k e)) in subst (1 ≤_) (sym f) tt
    by (suc (suc _)) _ (inl ())
    by (suc (suc _)) _ (inr ())

------------------------------------------------------------------------
-- 3. A region that waits

-- So many times b
times-of : Nat → Nat → Nat
times-of zero    b = 0
times-of (suc r) b = b + times-of r b

module _ (which : {m : Nat} → Choice m) (last : Known n → List (Asked n)) {X : Set} (meet : X → X → X) (number : X → Nat) (xs : Family X n) (ns : Family Nat n) (steps : List Step) (period : Maybe Nat) where
  open Alike (λ x f → f x) (λ x f → refl) which in-rotation last meet number xs ns steps period
  open Regional which in-rotation last meet number xs ns steps period

  private
    its : State → Known n
    its s = ledger-of (client s)

    the-regions : State → List (Region n)
    the-regions s = regions (ledger (its s))

  -- For so many solves it is a region, isn't done, and p stays paid for it: it isn't asked.
  Waits : Region n → (p : Nat) → Nat → State → Set
  Waits h p zero    s = ⊤
  Waits h p (suc a) s = (h ∈ the-regions s) × ((Region-done which in-rotation ns (its s) h → ⊥) × ((paid-for (booked (place s)) h ≡ p) × Waits h p a (fst (spend 1 s))))

  -- What was paid since then, for each member
  record Since (p k : Nat) (s : State) : Set where
    constructor since
    field
      new-ones  : Family Nat n
      included  : (g : Region n) → paid-for new-ones g ≤ paid-for (booked (place s)) g
      no-more   : (g : Region n) → g ∈ the-regions s → paid-for new-ones g ≤ suc p
      are-all   : probed s ≡ k + all-paid new-ones
      both-same : Even (ledger (its s))
  open Since

  private
    each-of : {A : Set} {P : A → Set} (as : List A) → Each P as → {a : A} → a ∈ as → P a
    each-of (_ ∷ as) (p , _)  (inl refl) = p
    each-of (_ ∷ as) (_ , ps) (inr i)    = each-of as ps i

    below : (a b : Nat) → (a ≤ᵇ b) ≡ true → a ≤ b
    below zero    b       _ = tt
    below (suc a) (suc b) e = below a b e
    below (suc a) zero    ()

    suc-out : (a b : Nat) → a + suc b ≡ suc (a + b)
    suc-out zero    b = refl
    suc-out (suc a) b = cong suc (suc-out a b)

    -- After an answer the regions are parts of those before. So none has more than its whole had.
    refined : (p : Nat) (s new : State) (q : Asked n) → worth ns (its s) q ≡ true → Answer-to (question q) (ledger (its s)) (ledger (its new)) → Even (ledger (its s)) → (d : Family Nat n) →
              ((g : Region n) → g ∈ the-regions s → paid-for d g ≤ suc p) → (k : Region n) → k ∈ the-regions new → paid-for d k ≤ suc p
    refined p s new q o a E d h k i = by k i (single k i)
      where
      SE = still-even (its s) q o (ledger (its new)) a E
      single : (k : Region n) → k ∈ the-regions new → Single k
      single k i = each-of (the-regions new) (singles which in-rotation ns (its new)) i
      by : (k : Region n) → k ∈ the-regions new → Single k → paid-for d k ≤ suc p
      by []      _ _ = tt
      by (x ∷ k) i S = let g , j , l = in-one-before (fst SE) (snd SE) (x ∷ k) i x (inl refl) in
        ≤-trans (paid-for d (x ∷ k)) (paid-for d g) (suc p) (paid-under d (x ∷ k) g (once-each (x ∷ k) g S l)) (h g j)

    one-step : (p k : Nat) (h : Region n) (s : State) → h ∈ the-regions s → (Region-done which in-rotation ns (its s) h → ⊥) → paid-for (booked (place s)) h ≡ p → Since p k s → Since p k (fst (spend 1 s))
    one-step p k h s i no e (since d inc few all E) = by (spend 1 s) (one-solve s)
      where
      by : (r : State × Nat) → Solved s r → Since p k (fst r)
      by (new , _) (ended _ f _) = subst (Since p k) (sym f) (since d inc few all E)
      by (new , _) (paid-one q _ _ o a (by-client f g) _) =
        since d (λ g → subst (λ c → paid-for d g ≤ paid-for (booked c) g) (sym f) (inc g)) (refined p s new q o a E d few) (trans g all) (snd (still-even (its s) q o (ledger (its new)) a E))
      by (new , _) (paid-one q _ _ o a (by-probe o′ f g) _) =
        since (book (payer q) d) inc′ (refined p s new q o a E (book (payer q) d) few′) (trans g (trans (cong suc all) (trans (sym (suc-out k (all-paid d))) (cong (k +_) (sym (one-more (payer q) d))))))
          (snd (still-even (its s) q o (ledger (its new)) a E))
        where
        S = whose-turn which in-rotation ns (its s) (place s) q o′ (place new) f

        inc′ : (g : Region n) → paid-for (book (payer q) d) g ≤ paid-for (booked (place new)) g
        inc′ g = subst (_≤ paid-for (booked (place new)) g) (sym (paid-more (payer q) d g)) (subst (λ c → times (payer q) g + paid-for d g ≤ paid-for c g) (sym (is-booked S))
          (subst (times (payer q) g + paid-for d g ≤_) (sym (paid-more (payer q) (booked (place s)) g)) (+-mono (times (payer q) g) (times (payer q) g) (paid-for d g) (paid-for (booked (place s)) g) (≤-refl (times (payer q) g)) (inc g))))

        -- The one that asks had paid no more than the one that waits.
        no-more-than : paid-for (booked (place s)) (who S) ≤ p
        no-more-than = on (each-of (the-regions s) (others S) i)
          where
          on : Region-done which in-rotation ns (its s) h ⊎ ((paid-for (booked (place s)) (who S) ≤ᵇ paid-for (booked (place s)) h) ≡ true) → paid-for (booked (place s)) (who S) ≤ p
          on (inl c) = ⊥-elim (no c)
          on (inr l) = subst (paid-for (booked (place s)) (who S) ≤_) e (below (paid-for (booked (place s)) (who S)) (paid-for (booked (place s)) h) l)

        few′ : (g : Region n) → g ∈ the-regions s → paid-for (book (payer q) d) g ≤ suc p
        few′ g j = on (times (payer q) g) refl
          where
          on : (c : Nat) → times (payer q) g ≡ c → paid-for (book (payer q) d) g ≤ suc p
          on zero    z = subst (_≤ suc p) (sym (trans (paid-more (payer q) d g) (cong (_+ paid-for d g) z))) (few g j)
          on (suc c) z = subst (λ g → paid-for (book (payer q) d) g ≤ suc p) (sym (only-one (payer q) (the-regions s) (who S) g (exactly-once (ledger (its s)) (payer q)) (there S) j (in-there (payer q) (who S) (pays S)) (c , z)))
            (≤-trans (paid-for (book (payer q) d) (who S)) (paid-for (booked (place new)) (who S)) (suc p) (inc′ (who S))
              (subst (_≤ suc p) (sym (the-payer which in-rotation ns (its s) S)) no-more-than))

    many-steps : (p k a : Nat) (h : Region n) (s : State) → Waits h p a s → Since p k s → Since p k (fst (spend a s))
    many-steps p k zero    h s _                  S = S
    many-steps p k (suc a) h s (i , no , e , w) S = by (one-solve s)
      where
      then = one-step p k h s i no e S
      by : Solved s (spend 1 s) → Since p k (fst (spend (suc a) s))
      by (paid-one _ _ _ _ _ _ g) = subst (Since p k) (sym (cong fst (g a))) (many-steps p k a h (fst (spend 1 s)) w then)
      by (ended _ _ g)            = subst (Since p k) (sym (cong fst (g a))) S

    sum-few : (d : Family Nat n) (b : Nat) (gs : List (Region n)) → ((g : Region n) → g ∈ gs → paid-for d g ≤ b) → paid-by-all d gs ≤ times-of (size gs) b
    sum-few d b []       h = tt
    sum-few d b (g ∷ gs) h = +-mono (paid-for d g) b (paid-by-all d gs) _ (h g (inl refl)) (sum-few d b gs λ k i → h k (inr i))

  -- While this region waits, there are at most so many probes: one more than p for each region that there is in the end, whatever was cut.
  soon-served : (h : Region n) (p a : Nat) (s : State) → Even (ledger (its s)) → Waits h p a s → probed (fst (spend a s)) ≤ probed s + times-of (size (the-regions (fst (spend a s)))) (suc p)
  soon-served h p a s E w = by (many-steps p (probed s) a h s w (since (booked (opening-turns {n})) nothing-yet (λ g _ → subst (_≤ suc p) (sym (zero-for g)) tt) (sym (trans (cong (probed s +_) (none-yet n)) (+-zero (probed s)))) E))
    where
    zeros : {n : Nat} (a : Var n) → at (booked (opening-turns {n})) a ≡ 0
    zeros {suc n} (inl _) = refl
    zeros {suc n} (inr a) = zeros a
    zero-for : (g : Region n) → paid-for (booked (opening-turns {n})) g ≡ 0
    zero-for []      = refl
    zero-for (a ∷ g) = trans (cong (_+ paid-for (booked (opening-turns {n})) g) (zeros a)) (zero-for g)
    nothing-yet : (g : Region n) → paid-for (booked (opening-turns {n})) g ≤ paid-for (booked (place s)) g
    nothing-yet g = subst (_≤ paid-for (booked (place s)) g) (sym (zero-for g)) tt
    end = fst (spend a s)
    by : Since p (probed s) end → probed end ≤ probed s + times-of (size (the-regions end)) (suc p)
    by (since d _ few all _) = subst (_≤ probed s + times-of (size (the-regions end)) (suc p)) (sym all) (+-mono (probed s) (probed s) (all-paid d) _ (≤-refl (probed s))
      (subst (_≤ times-of (size (the-regions end)) (suc p)) (nothing-lost (ledger (its end)) d) (sum-few d (suc p) (the-regions end) few)))

  -- It starts with a ledger of that kind, and keeps it.
  even-after : (zs : Hints n) (b k : Nat) → Even (ledger (its (fst (spend k (opening zs b)))))
  even-after zs b k = many k (opening zs b) (Keeps.next-keeps (worth ns) (λ t → many-bounds which ns (ledger t)) (in-round which 0 ns) last period (λ t _ → Even (ledger t)) (λ _ _ e → e) steps first
                                              (many-bounds which ns (ledger first)) (even-zeros zs (fresh ns) (even-fresh ns)))
    where
    first : Known n
    first = known (with-zeros zs (fresh ns)) 0 0
    many : (a : Nat) (s : State) → Even (ledger (its s)) → Even (ledger (its (fst (spend a s))))
    many zero    s E = E
    many (suc a) s E = by (one-solve s)
      where
      by : Solved s (spend 1 s) → Even (ledger (its (fst (spend (suc a) s))))
      by (paid-one q _ _ o x _ g) = subst (λ w → Even (ledger (its w))) (sym (cong fst (g a))) (many a (fst (spend 1 s)) (snd (still-even (its s) q o (ledger (its (fst (spend 1 s)))) x E)))
      by (ended _ _ g)            = subst (λ w → Even (ledger (its w))) (sym (cong fst (g a))) E

  -- For this client, after k solves. The assumption about credit and budget is that they pay for a probe with each of a further solves, and that a is above the limit.
  its-turn-comes : (zs : Hints n) (b k : Nat) (h : Region n) (p a : Nat) → let s = fst (spend k (opening zs b)) ; end = fst (spend a s) in
                   probed end ≡ probed s + a → suc (times-of (size (the-regions end)) (suc p)) ≤ a → Waits h p a s → ⊥
  its-turn-comes zs b k h p a all more w = too-many a r more (cancelled (probed s) (subst (_≤ probed s + r) all (soon-served h p a s (even-after zs b k) w)))
    where
    s = fst (spend k (opening zs b))
    r = times-of (size (the-regions (fst (spend a s)))) (suc p)
    cancelled : (k : Nat) {a b : Nat} → k + a ≤ k + b → a ≤ b
    cancelled zero    l = l
    cancelled (suc k) l = cancelled k l
    too-many : (a b : Nat) → suc b ≤ a → a ≤ b → ⊥
    too-many (suc a) (suc b) l m = too-many a b l m
    too-many (suc a) zero    l ()
    too-many zero    b       ()
