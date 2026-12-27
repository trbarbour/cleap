{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA27T, real searches that need the probes. L is k-1 + m. For each place c < m there is
-- a search that gives its first k-1 answers at once, then one more after c silent
-- transitions, and none after that. For c = m the k-th answer doesn't come. Each is a place of a
-- real search (CA26J), all with one stored number, and on either store.
--
-- One transition without an answer follows L. So the status of a page says nothing that the
-- number of answers doesn't, and the bounds hold for a caller that sees both and the answers:
--
--   `needed-probes`   a caller that is right on all of them makes d probes on one, with
--                     m + 1 ≤ 2^d. And m + 1 is L - k + 2;
--   `needed-absent-first`  if it makes one probe at most where there is none, then it makes
--                     1 + d on another, with m ≤ 2^d. And m is L - k + 1;
--   `as-asker`        CA26I's callers, and so those of CA27T.Balanced, are among these.
module CA27T.Family where

open import Kics.Base
open import Kics.Bag using (sym; trans; cong; subst)
open import Kics.Runtime
open import CA11F.Machine using (length)
open import CA11J.Rounds using (Request; _answers-within_)
open import CA11J.RoundsStores using (Keeping; SessionIn)
open import CA19J.Runs using (≤-trans; +-suc; +-zero)
open import CA23C.Trace using (Shown; shows; up-to)
open import CA25K.Probing using (look)
open import CA25K.Reading using (look-is; shown-of)
open import CA26I.Halving using (Least; 2^)
open import CA26I.Probing as Counting using (Caller; told; asked)
open import CA26I.Reading using (gives; grows)
open import CA26J.Reached using (at-place; at-place-is; limit; place-of)
open import CA26J.Words using (Word; as-notes; page; page-up-to)
open import CA27T.Needed

private variable
  A R : Set

------------------------------------------------------------------------
-- The words

silences : Nat → Word A
silences zero    = []
silences (suc n) = nothing ∷ silences n

module _ {A : Set} (v : A) where

  -- c silent transitions and then v, or v never, in m + 1 transitions.
  then-one : (m c : Nat) → Word A
  then-one zero    c       = nothing ∷ []
  then-one (suc m) zero    = just v ∷ silences (suc m)
  then-one (suc m) (suc c) = nothing ∷ then-one m c

  at-once : Nat → Word A → Word A
  at-once zero    w = w
  at-once (suc n) w = just v ∷ at-once n w

  word : (k-1 m c : Nat) → Word A
  word k-1 m c = at-once k-1 (then-one m c)

  private
    silences-long : (n : Nat) → length (silences {A} n) ≡ n
    silences-long zero    = refl
    silences-long (suc n) = cong suc (silences-long n)

    then-one-long : (m c : Nat) → length (then-one m c) ≡ suc m
    then-one-long zero    c       = refl
    then-one-long (suc m) zero    = cong suc (silences-long (suc m))
    then-one-long (suc m) (suc c) = cong suc (then-one-long m c)

  word-long : (k-1 m c : Nat) → length (word k-1 m c) ≡ suc (k-1 + m)
  word-long zero      m c = then-one-long m c
  word-long (suc k-1) m c = cong suc (word-long k-1 m c)

  ----------------------------------------------------------------------
  -- One request to each of them

  private
    -- The status when n transitions are left and w may be made.
    over : (n w : Nat) → Status
    over zero    w       = exhausted
    over (suc n) zero    = cut
    over (suc n) (suc w) = over n w

    -- After the last answer that is wanted the search isn't over.
    final : (j m w : Nat) → Status
    final zero    m w = cut
    final (suc j) m w = over (suc m) w

    page-of : (j w : Nat) → Word A → Shown A
    page-of j w u = page j w (as-notes u)

    silent-page : (j n w : Nat) → page-of (suc j) w (silences n) ≡ ([] , over n w)
    silent-page j zero    zero    = refl
    silent-page j zero    (suc w) = refl
    silent-page j (suc n) zero    = refl
    silent-page j (suc n) (suc w) = silent-page j n w

    onto : Shown A → Shown A
    onto s = (v ∷ fst s) , snd s

    hit : (j w m c : Nat) → suc c ≤ m → suc c ≤ w → page-of (suc j) w (then-one m c) ≡ ((v ∷ []) , final j m w)
    hit zero    (suc w) (suc m) zero    l n = refl
    hit (suc j) (suc w) (suc m) zero    l n = cong onto (silent-page j (suc m) w)
    hit zero    (suc w) (suc m) (suc c) l n = hit zero w m c l n
    hit (suc j) (suc w) (suc m) (suc c) l n = hit (suc j) w m c l n

    miss : (j w m c : Nat) → c ≤ m → (w ≤ c) ⊎ (m ≤ c) → page-of (suc j) w (then-one m c) ≡ ([] , over (suc m) w)
    miss j w       zero    c       l n       = silent-page j 1 w
    miss j zero    (suc m) zero    l n       = refl
    miss j (suc w) (suc m) zero    l (inl ())
    miss j (suc w) (suc m) zero    l (inr ())
    miss j zero    (suc m) (suc c) l n       = refl
    miss j (suc w) (suc m) (suc c) l n       = miss j w m c l n

    unasked : (w m c : Nat) → page-of 0 w (then-one m c) ≡ ([] , cut)
    unasked w zero    c       = refl
    unasked w (suc m) zero    = refl
    unasked w (suc m) (suc c) = refl

    smaller : Nat → Nat → Nat
    smaller zero    m       = zero
    smaller (suc w) zero    = zero
    smaller (suc w) (suc m) = suc (smaller w m)

    below-smaller : (w m c : Nat) → suc c ≤ smaller w m → (suc c ≤ m) × (suc c ≤ w)
    below-smaller (suc w) (suc m) zero    l = tt , tt
    below-smaller (suc w) (suc m) (suc c) l = below-smaller w m c l

    from-smaller : (w m c : Nat) → smaller w m ≤ c → (w ≤ c) ⊎ (m ≤ c)
    from-smaller zero    m       c       l = inl tt
    from-smaller (suc w) zero    c       l = inr tt
    from-smaller (suc w) (suc m) (suc c) l = from-smaller w m c l

    always : {m : Nat} {f : Nat → Shown A} (a : Shown A) → ((c : Nat) → f c ≡ a) → Split m f
    always a e = split 0 a a (λ c _ ()) λ c _ _ → e c

    -- After the first k-1 answers.
    splits-page : (k-1 m j w : Nat) → Split m λ c → page-of j w (word k-1 m c)
    splits-page zero      m zero    w       = always ([] , cut) (unasked w m)
    splits-page zero      m (suc j) w       = split (smaller w m) ((v ∷ []) , final j m w) ([] , over (suc m) w)
      (λ c _ l → hit j w m c (fst (below-smaller w m c l)) (snd (below-smaller w m c l))) (λ c l n → miss j w m c l (from-smaller w m c n))
    splits-page (suc k-1) m zero    w       = always ([] , cut) λ c → refl
    splits-page (suc k-1) m (suc j) zero    = always ([] , cut) λ c → refl
    splits-page (suc k-1) m (suc j) (suc w) = under (splits-page k-1 m j w)
      where
      under : {f : Nat → Shown A} → Split m f → Split m λ c → onto (f c)
      under (split p a b e n) = split p (onto a) (onto b) (λ c l s → cong onto (e c l s)) λ c l s → cong onto (n c l s)

    -- The number of answers for k wanted, at k-1 + w transitions.
    count-after : (k-1 w : Nat) (u : Word A) → length (fst (page-of (suc k-1) (k-1 + w) (at-once k-1 u))) ≡ k-1 + length (fst (page-of 1 w u))
    count-after zero      w u = refl
    count-after (suc k-1) w u = cong suc (count-after k-1 w u)

  ----------------------------------------------------------------------
  -- The sessions, all with the same first limit and the same stored number

  module _ (h : Keeping) (k-1 m : Nat) where

    candidate : Nat → SessionIn h A
    candidate c = at-place h (word k-1 m c)

    same-limit : (c : Nat) → limit (word k-1 m c) ≡ suc (k-1 + m)
    same-limit = word-long k-1 m
    same-number : (c : Nat) → place-of (word k-1 m c) ≡ suc (suc (k-1 + m))
    same-number c = cong suc (word-long k-1 m c)

    see : Nat → Request → Shown A
    see c r = look h r (candidate c)

    private
      look-page : (c j w : Nat) → see c (j answers-within w) ≡ page-of j w (word k-1 m c)
      look-page c j w = trans (look-is h w j w (candidate c) (≤-refl w)) (trans (cong (page j w) (at-place-is h (word k-1 m c) w)) (page-up-to j w (as-notes (word k-1 m c))))

    -- Each request splits them.
    splits : (r : Request) → Split m λ c → see c r
    splits (j answers-within w) = by (splits-page k-1 m j w)
      where
      by : Split m (λ c → page-of j w (word k-1 m c)) → Split m λ c → see c (j answers-within w)
      by (split p a b e n) = split p a b (λ c l s → trans (look-page c j w) (e c l s)) λ c l s → trans (look-page c j w) (n c l s)

    private
      k = suc k-1
      L = k-1 + m

      count : (c w : Nat) → gives h k (candidate c) (k-1 + w) ≡ k-1 + length (fst (page-of 1 w (then-one m c)))
      count c w = trans (cong (λ s → length (fst s)) (look-page c k (k-1 + w))) (count-after k-1 w (then-one m c))

      -- Within k-1 + (c + 1) transitions the c-th has k answers, and a later one hasn't.
      enough : (c : Nat) → suc c ≤ m → gives h k (candidate c) (k-1 + suc c) ≡ k
      enough c l = trans (count c (suc c)) (trans (cong (λ s → k-1 + length (fst s)) (hit 0 (suc c) m c l (≤-refl c))) (trans (+-suc k-1 0) (cong suc (+-zero k-1))))
      too-few : (c c′ : Nat) → suc c ≤ c′ → c′ ≤ m → gives h k (candidate c′) (k-1 + suc c) ≡ k-1
      too-few c c′ s l = trans (count c′ (suc c)) (trans (cong (λ s → k-1 + length (fst s)) (miss 0 (suc c) m c′ l (inl s))) (+-zero k-1))

      never : (n : Nat) → suc n ≤ n → ⊥
      never (suc n) l = never n l

      plus-≤ : (a : Nat) {b c : Nat} → b ≤ c → a + b ≤ a + c
      plus-≤ zero    l = l
      plus-≤ (suc a) l = plus-≤ a l

      -- No result is right for two of them.
      not-both : (c c′ : Nat) → suc c ≤ c′ → c′ ≤ m → (r : Maybe Nat) → Least k L (gives h k (candidate c)) r → Least k L (gives h k (candidate c′)) r → ⊥
      not-both c c′ s l nothing p _ = never k-1 (≤-trans (suc k-1) (gives h k (candidate c) q) k-1 (subst (k ≤_) (sym (enough c (≤-trans (suc c) c′ m s l))) (≤-refl k))
          (≤-trans (gives h k (candidate c) q) (gives h k (candidate c) L) k-1 (grows h k (candidate c) q L (plus-≤ k-1 (≤-trans (suc c) c′ m s l))) p))
        where q = k-1 + suc c
      not-both c c′ s l (just e) (_ , (_ , first)) (_ , (p , _)) = by (below-or e q)
        where
        q = k-1 + suc c
        by : (e ≤ q) ⊎ (suc q ≤ e) → ⊥
        by (inl t) = never k-1 (≤-trans k (gives h k (candidate c′) e) k-1 p (subst (gives h k (candidate c′) e ≤_) (too-few c c′ s l) (grows h k (candidate c′) e q t)))
        by (inr t) = never k (subst (λ n → suc n ≤ k) (enough c (≤-trans (suc c) c′ m s l)) (first q t))

    -- Right on all these searches: it returns the least quota within L that gives k answers.
    Right-on : Asker (Shown A) (Maybe Nat) → Set
    Right-on P = (c : Nat) → c ≤ m → Least k L (gives h k (candidate c)) (returns (see c) P)

    -- Two of them never get the same result.
    apart : (P : Asker (Shown A) (Maybe Nat)) → Right-on P → (c c′ : Nat) → c ≤ m → c′ ≤ m → returns (see c) P ≡ returns (see c′) P → c ≡ c′
    apart P right c c′ l l′ e = by (below-or c c′) (below-or c′ c)
      where
      same : (a b : Nat) → a ≤ b → b ≤ a → a ≡ b
      same zero    zero    _ _ = refl
      same (suc a) (suc b) p q = cong suc (same a b p q)
      by : (c ≤ c′) ⊎ (suc c′ ≤ c) → (c′ ≤ c) ⊎ (suc c ≤ c′) → c ≡ c′
      by (inl p) (inl q) = same c c′ p q
      by (inr p) _       = ⊥-elim (not-both c′ c p l (returns (see c) P) (subst (Least k L _) (sym e) (right c′ l′)) (right c l))
      by _       (inr q) = ⊥-elim (not-both c c′ q l′ (returns (see c) P) (right c l) (subst (Least k L _) (sym e) (right c′ l′)))

    needed-probes : (P : Asker (Shown A) (Maybe Nat)) → Right-on P → Σ Nat λ c → (c ≤ m) × (suc m ≤ 2^ (length (requests (see c) P)))
    needed-probes P right = by (needed m see splits P 0 m (≤-refl m) λ c c′ i i′ → apart P right c c′ (snd i) (snd i′))
      where
      by : _ → _
      by (c , ((_ , l) , q)) = c , (l , q)

  -- One probe at most where there is none.
  module _ (h : Keeping) (k-1 m : Nat) where

    private
      m′ = suc m
      s = see h k-1 m′

    needed-absent-first : (P : Asker (Shown A) (Maybe Nat)) → Right-on h k-1 m′ P → length (requests (s m′) P) ≤ 1
                        → Σ Nat λ c → (suc c ≤ m′) × Σ Nat λ d → (length (requests (s c) P) ≡ suc d) × (m′ ≤ 2^ d)
    needed-absent-first (done r) right few = ⊥-elim (other (apart h k-1 m′ (done r) right 0 m′ tt (≤-refl m) refl))
      where
      other : 0 ≡ suc m → ⊥
      other ()
    needed-absent-first (ask r next) right few = by (splits h k-1 m′ r)
      where
      -- What the search without a k-th answer leads to is over.
      Over : Asker (Shown A) (Maybe Nat) → Set
      Over Q = Σ (Maybe Nat) λ t → Q ≡ done t
      is-over : (Q : Asker (Shown A) (Maybe Nat)) → suc (length (requests (s m′) Q)) ≤ 1 → Over Q
      is-over (done t)   l = t , refl
      is-over (ask _ _) ()
      at-end : Over (next (s m′ r))
      at-end = is-over (next (s m′ r)) few

      -- So no other search has the same first reply.
      new-reply : (c : Nat) → suc c ≤ m′ → s c r ≡ s m′ r → ⊥
      new-reply c l e = never′ c (subst (suc c ≤_) (sym (apart h k-1 m′ (ask r next) right c m′ (≤-trans c (suc c) m′ (≤-suc c c (≤-refl c)) l) (≤-refl m) same)) l)
        where
        never′ : (n : Nat) → suc n ≤ n → ⊥
        never′ (suc n) l = never′ n l
        same : returns (s c) (next (s c r)) ≡ returns (s m′) (next (s m′ r))
        same = trans (cong (λ o → returns (s c) (next o)) e) (trans (cong (returns (s c)) (snd at-end)) (sym (cong (returns (s m′)) (snd at-end))))

      by : Split m′ (λ c → s c r) → Σ Nat λ c → (suc c ≤ m′) × Σ Nat λ d → (suc (length (requests (s c) (next (s c r)))) ≡ suc d) × (m′ ≤ 2^ d)
      by (split p a b is-a is-b) = to (needed m′ s (splits h k-1 m′) (next a) 0 m (≤-suc m m (≤-refl m)) λ c c′ i i′ e →
          apart h k-1 m′ (ask r next) right c c′ (inside c (snd i)) (inside c′ (snd i′))
            (trans (cong (λ o → returns (s c) (next o)) (first c (snd i))) (trans e (sym (cong (λ o → returns (s c′) (next o)) (first c′ (snd i′)))))))
        where
        inside : (c : Nat) → c ≤ m → c ≤ m′
        inside c l = ≤-suc c m l
        first : (c : Nat) → c ≤ m → s c r ≡ a
        first c l = go (below-or p c)
          where
          go : (p ≤ c) ⊎ (suc c ≤ p) → s c r ≡ a
          go (inl q) = ⊥-elim (new-reply c l (trans (is-b c (inside c l) q) (sym (is-b m′ (≤-refl m) (≤-trans p c m′ q (inside c l))))))
          go (inr q) = is-a c (inside c l) q
        to : (Σ Nat λ c → ((0 ≤ c) × (c ≤ m)) × (suc m ≤ 2^ (length (requests (s c) (next a))))) → _
        to (c , ((_ , l) , q)) = c , (l , (length (requests (s c) (next (s c r))) , (refl , subst (λ o → suc m ≤ 2^ (length (requests (s c) (next o)))) (sym (first c l)) q)))

------------------------------------------------------------------------
-- CA26I's callers are among these: they see how many answers came, and drop the rest

as-asker : (k : Nat) → Caller R → Asker (Shown A) R
as-asker k (Counting.done r)   = done r
as-asker k (Counting.look w c) = ask (k answers-within w) λ s → as-asker k (c (length (fst s)))

module _ (h : Keeping) (k : Nat) (x : SessionIn h A) where

  same-return : (c : Caller R) → returns (λ r → look h r x) (as-asker k c) ≡ told (gives h k x) c
  same-return (Counting.done r)   = refl
  same-return (Counting.look w c) = same-return (c (gives h k x w))

  same-requests : (c : Caller R) → length (requests (λ r → look h r x) (as-asker k c)) ≡ length (asked (gives h k x) c)
  same-requests (Counting.done r)   = refl
  same-requests (Counting.look w c) = cong suc (same-requests (c (gives h k x w)))
