{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA37M, what `reached` and `is-left` say, still without searches.
--
--   `Run`       from some places to others along a trace, one of `moves` for each entry;
--   `reached-if`, `only-reached`   `reached` has just the places to which a run leads;
--   `within`    no run to the end is shorter than `at-least`;
--   `closing`   and from there on there is one of each length, without an answer;
--   `left-if`, `only-left`         `is-left` finds just the ends for which one of the places is right;
--   `quieter`   to see no answer excludes no end that an answer leaves;
--   `few`       after n transitions there are at most 2 x 3^(n - 1) places to look at.
module CA37M.Runs where

open import Kics.Base
open import Kics.Bag using (sym ; trans ; cong ; subst)
open import Kics.Runtime using (_≤_ ; ≤-refl ; ≤-suc)
open import Agda.Builtin.Nat using (_<_ ; _==_ ; _*_)
open import CA11F.Machine using (length)
open import CA19J.Runs using (≤-trans ; ≤-both ; +-zero ; +-suc)
open import CA33M.Lengths using (is-below ; isn't-below)
open import CA35M.Last using (silent)
open import CA35M.Traces using (Trace)
open import CA37M.Places

Run : Places → Trace → Places → Set
Run P []       Q = P ≡ Q
Run P (b ∷ bs) Q = Σ Places λ P′ → (P′ ∈ moves P b) × Run P′ bs Q

run-++ : (bs cs : Trace) {P Q R : Places} → Run P bs Q → Run Q cs R → Run P (bs ++ cs) R
run-++ []       cs refl          s = s
run-++ (b ∷ bs) cs (P′ , (m , r)) s = P′ , (m , run-++ bs cs r s)

------------------------------------------------------------------------
-- Each once is as good as all

private
  same-number : (m n : Nat) → (m == n) ≡ true → m ≡ n
  same-number zero    zero    e = refl
  same-number (suc m) (suc n) e = cong suc (same-number m n e)
  same-number zero    (suc n) ()
  same-number (suc m) zero    ()

  both : (a b : Bool) → (a && b) ≡ true → (a ≡ true) × (b ≡ true)
  both true true e = refl , refl
  both true false ()
  both false b ()

  lists-same : (ms ns : List Nat) → same-list ms ns ≡ true → ms ≡ ns
  lists-same []       []       e = refl
  lists-same []       (_ ∷ _)  ()
  lists-same (_ ∷ _)  []       ()
  lists-same (m ∷ ms) (n ∷ ns) e = by (both (m == n) (same-list ms ns) e)
    where
    by : _ → m ∷ ms ≡ n ∷ ns
    by (p , q) = trans (cong (_∷ ms) (same-number m n p)) (cong (n ∷_) (lists-same ms ns q))

  places-same : (P Q : Places) → same P Q ≡ true → Q ≡ P
  places-same (places ms v) (places ns w) e = by (both (v == w) (same-list ms ns) e)
    where
    by : _ → places ns w ≡ places ms v
    by (p , q) = trans (cong (places ns) (sym (same-number v w p))) (cong (λ ns → places ns v) (sym (lists-same ms ns q)))

  is-in-so : (P : Places) (Qs : List Places) → is-in P Qs ≡ true → P ∈ Qs
  is-in-so P []       ()
  is-in-so P (Q ∷ Qs) e with same P Q in i
  ... | true  = inl (places-same P Q i)
  ... | false = inr (is-in-so P Qs e)

  added : (P : Places) (Qs : List Places) (R : Places) → R ∈ (P ∷ Qs) → R ∈ add P Qs
  added P Qs R m with is-in P Qs in i
  added P Qs R m       | false = m
  added P Qs R (inr m) | true  = m
  added P Qs R (inl e) | true  = subst (_∈ Qs) e (is-in-so P Qs i)

  only-added : (P : Places) (Qs : List Places) (R : Places) → R ∈ add P Qs → R ∈ (P ∷ Qs)
  only-added P Qs R m with is-in P Qs
  ... | false = m
  ... | true  = inr m

  all-added : (Ps Qs : List Places) (R : Places) → (R ∈ Ps) ⊎ (R ∈ Qs) → R ∈ add-all Ps Qs
  all-added []       Qs R (inl ())
  all-added []       Qs R (inr m)       = m
  all-added (P ∷ Ps) Qs R (inl (inl e)) = added P (add-all Ps Qs) R (inl e)
  all-added (P ∷ Ps) Qs R (inl (inr m)) = added P (add-all Ps Qs) R (inr (all-added Ps Qs R (inl m)))
  all-added (P ∷ Ps) Qs R (inr m)       = added P (add-all Ps Qs) R (inr (all-added Ps Qs R (inr m)))

  only-all-added : (Ps Qs : List Places) (R : Places) → R ∈ add-all Ps Qs → (R ∈ Ps) ⊎ (R ∈ Qs)
  only-all-added []       Qs R m = inr m
  only-all-added (P ∷ Ps) Qs R m = by (only-added P (add-all Ps Qs) R m)
    where
    on : (R ∈ Ps) ⊎ (R ∈ Qs) → (R ∈ (P ∷ Ps)) ⊎ (R ∈ Qs)
    on (inl m) = inl (inr m)
    on (inr m) = inr m
    by : R ∈ (P ∷ add-all Ps Qs) → (R ∈ (P ∷ Ps)) ⊎ (R ∈ Qs)
    by (inl e) = inl (inl e)
    by (inr m) = on (only-all-added Ps Qs R m)

  each-if : (b : Bool) (Ps : List Places) (P R : Places) → P ∈ Ps → R ∈ moves P b → R ∈ from-each b Ps
  each-if b (Q ∷ Ps) P R (inl refl) m = all-added (moves Q b) (from-each b Ps) R (inl m)
  each-if b (Q ∷ Ps) P R (inr i)    m = all-added (moves Q b) (from-each b Ps) R (inr (each-if b Ps P R i m))

  only-each : (b : Bool) (Ps : List Places) (R : Places) → R ∈ from-each b Ps → Σ Places λ P → (P ∈ Ps) × (R ∈ moves P b)
  only-each b (P ∷ Ps) R m = by (only-all-added (moves P b) (from-each b Ps) R m)
    where
    on : (Σ Places λ Q → (Q ∈ Ps) × (R ∈ moves Q b)) → Σ Places λ Q → (Q ∈ (P ∷ Ps)) × (R ∈ moves Q b)
    on (Q , (i , m)) = Q , (inr i , m)
    by : (R ∈ moves P b) ⊎ (R ∈ from-each b Ps) → Σ Places λ Q → (Q ∈ (P ∷ Ps)) × (R ∈ moves Q b)
    by (inl m) = P , (inl refl , m)
    by (inr m) = on (only-each b Ps R m)

explored-if : (bs : Trace) (Ps : List Places) (P Q : Places) → P ∈ Ps → Run P bs Q → Q ∈ explore Ps bs
explored-if []       Ps P .P i refl           = i
explored-if (b ∷ bs) Ps P Q  i (P′ , (m , r)) = explored-if bs (from-each b Ps) P′ Q (each-if b Ps P P′ i m) r

only-explored : (bs : Trace) (Ps : List Places) (Q : Places) → Q ∈ explore Ps bs → Σ Places λ P → (P ∈ Ps) × Run P bs Q
only-explored []       Ps Q m = Q , (m , refl)
only-explored (b ∷ bs) Ps Q m = by (only-explored bs (from-each b Ps) Q m)
  where
  on : (P′ : Places) → Run P′ bs Q → (Σ Places λ P → (P ∈ Ps) × (P′ ∈ moves P b)) → Σ Places λ P → (P ∈ Ps) × Run P (b ∷ bs) Q
  on P′ r (P , (i , m)) = P , (i , (P′ , (m , r)))
  by : (Σ Places λ P → (P ∈ from-each b Ps) × Run P bs Q) → Σ Places λ P → (P ∈ Ps) × Run P (b ∷ bs) Q
  by (P′ , (i , r)) = on P′ r (only-each b Ps P′ i)

reached-if : (first : Nat) (b : Bool) (bs : Trace) (P Q : Places) → P ∈ first-moves first b → Run P bs Q → Q ∈ reached first b bs
reached-if first b bs P Q = explored-if bs (first-moves first b) P Q

only-reached : (first : Nat) (b : Bool) (bs : Trace) (Q : Places) → Q ∈ reached first b bs → Σ Places λ P → (P ∈ first-moves first b) × Run P bs Q
only-reached first b bs = only-explored bs (first-moves first b)

------------------------------------------------------------------------
-- The end

-- From places that need at least k the end can be r transitions away: at once, or not before the k-th.
Closes : (k r : Nat) → Set
Closes zero    zero    = ⊤
Closes zero    (suc r) = ⊥
Closes (suc k) zero    = ⊥
Closes (suc k) (suc r) = k ≤ r

private
  opening-length : (w : Nat) (ns : List Nat) → length (opening w ns) ≡ (w + w) + length ns
  opening-length zero    ns = refl
  opening-length (suc w) ns = trans (opening-length w (0 ∷ 0 ∷ ns)) (trans (+-suc (w + w) (suc (length ns))) (cong suc (trans (+-suc (w + w) (length ns)) (cong (_+ length ns) (sym (+-suc w w))))))

  -- One new round
  opened-needs : (w : Nat) → at-least (places [] (suc w)) ≡ suc (at-least (places (opening w (0 ∷ 0 ∷ [])) zero))
  opened-needs w = cong suc (sym (trans (opening-length (suc w) []) (+-zero (suc w + suc w))))

  one-less : (n : Nat) (ns : List Nat) (w : Nat) → at-least (places (n ∷ ns) w) ≡ suc (at-least (places ns w))
  one-less n ns zero    = refl
  one-less n ns (suc w) = refl

  -- One more that waits needs two more, or three if none waited before.
  waits-needs : (ns : List Nat) (w : Nat) → at-least (places ns w) ≤ at-least (places ns (suc w))
  waits-needs ns zero    = subst (_≤ length ns + 3) (+-zero (length ns)) (on (length ns))
    where
    on : (n : Nat) → n + 0 ≤ n + 3
    on zero    = tt
    on (suc n) = on n
  waits-needs ns (suc w) = on (length ns)
    where
    on : (n : Nat) → n + suc (suc w + suc w) ≤ n + suc (suc (suc w) + suc (suc w))
    on (suc n) = on n
    on zero    = more w
      where
      more : (v : Nat) → v + suc w ≤ suc (v + suc (suc w))
      more zero    = ≤-suc w (suc w) (≤-suc w w (≤-refl w))
      more (suc v) = more v

needs-one : (P Q : Places) (b : Bool) → Q ∈ moves P b → (1 ≤ at-least P) × (at-least P ≤ suc (at-least Q))
needs-one (places [] zero)          Q b     ()
needs-one (places [] (suc w))       Q true  ()
needs-one (places [] (suc w))       Q false (inl refl) = tt , subst (_≤ suc (at-least Q)) (sym (opened-needs w)) (≤-refl (suc (at-least Q)))
needs-one (places [] (suc w))       Q false (inr ())
needs-one (places (n ∷ ns) w)       Q true  (inl refl) = subst (1 ≤_) (sym (one-less n ns w)) tt , subst (_≤ suc (at-least Q)) (sym (one-less n ns w)) (≤-refl (at-least Q))
needs-one (places (n ∷ ns) w)       Q true  (inr ())
needs-one (places (zero ∷ ns) w)    Q false (inl refl) = subst (1 ≤_) (sym (one-less 0 ns w)) tt , subst (_≤ suc (at-least Q)) (sym (one-less 0 ns w)) (≤-refl (at-least Q))
needs-one (places (zero ∷ ns) w)    Q false (inr (inl refl)) = subst (1 ≤_) (sym (one-less 0 ns w)) tt , ≤-suc (at-least Q) (at-least Q) (≤-refl (at-least Q))
needs-one (places (zero ∷ ns) w)    Q false (inr (inr (inl refl))) = subst (1 ≤_) (sym (one-less 0 ns w)) tt , subst (_≤ suc (at-least Q)) (sym (one-less 0 ns w)) (waits-needs ns w)
needs-one (places (zero ∷ ns) w)    Q false (inr (inr (inr ())))
needs-one (places (suc n ∷ ns) w)   Q false (inl refl) = subst (1 ≤_) (sym (one-less (suc n) ns w)) tt , subst (_≤ suc (at-least Q)) (sym (one-less (suc n) ns w)) (≤-refl (at-least Q))
needs-one (places (suc n ∷ ns) w)   Q false (inr (inl refl)) = subst (1 ≤_) (sym (one-less (suc n) ns w)) tt , ≤-suc (at-least Q) (at-least Q) (≤-refl (at-least Q))
needs-one (places (suc n ∷ ns) w)   Q false (inr (inr (inl refl))) = subst (1 ≤_) (sym (one-less (suc n) ns w)) tt ,
  subst (_≤ suc (at-least Q)) (sym (one-less (suc n) ns w)) (subst (at-least (places ns w) ≤_) (sym (trans (one-less n (n ∷ ns) w) (cong suc (one-less n ns w))))
    (≤-suc (at-least (places ns w)) (suc (at-least (places ns w))) (≤-suc (at-least (places ns w)) (at-least (places ns w)) (≤-refl (at-least (places ns w))))))
needs-one (places (suc n ∷ ns) w)   Q false (inr (inr (inr ())))

closes-more : (k l r : Nat) → 1 ≤ k → k ≤ suc l → Closes l r → Closes k (suc r)
closes-more (suc k) zero    zero    p q c = q
closes-more (suc k) (suc l) (suc r) p q c = ≤-trans k (suc l) (suc r) q c
closes-more (suc k) zero    (suc r) p q ()
closes-more (suc k) (suc l) zero    p q ()

within : (bs : Trace) (P : Places) → Run P bs none-left → Closes (at-least P) (length bs)
within []       .none-left refl           = tt
within (b ∷ bs) P          (Q , (m , r)) = closes-more (at-least P) (at-least Q) (length bs) (fst (needs-one P Q b m)) (snd (needs-one P Q b m)) (within bs Q r)

private
  equal-or-less : (k r : Nat) → k ≤ r → (k ≡ r) ⊎ (suc k ≤ r)
  equal-or-less zero    zero    p = inl refl
  equal-or-less zero    (suc r) p = inr tt
  equal-or-less (suc k) (suc r) p = by (equal-or-less k r p)
    where
    by : (k ≡ r) ⊎ (suc k ≤ r) → (suc k ≡ suc r) ⊎ (suc (suc k) ≤ suc r)
    by (inl e) = inl (cong suc e)
    by (inr q) = inr q

  closes-self : (k r : Nat) → k ≡ r → Closes k r
  closes-self zero    .zero    refl = tt
  closes-self (suc k) .(suc k) refl = ≤-refl k

  failure : (n : Nat) (ns : List Nat) (w : Nat) → places ns w ∈ moves (places (n ∷ ns) w) false
  failure zero    ns w = inl refl
  failure (suc n) ns w = inl refl

  delay : (n : Nat) (ns : List Nat) (w : Nat) → places (n ∷ ns) w ∈ moves (places (n ∷ ns) w) false
  delay zero    ns w = inr (inl refl)
  delay (suc n) ns w = inr (inl refl)

closing : (r : Nat) (P : Places) → Closes (at-least P) r → Run P (silent r) none-left
closing zero    (places [] zero)     c = refl
closing (suc r) (places [] zero)     ()
closing zero    (places [] (suc w))  ()
closing (suc r) (places [] (suc w))  c = places (opening w (0 ∷ 0 ∷ [])) zero , (inl refl , closing r (places (opening w (0 ∷ 0 ∷ [])) zero) (by (at-least (places (opening w (0 ∷ 0 ∷ [])) zero)) r needs c))
  where
  -- Something is left there, since two of them are for the last one that waited.
  needs : at-least (places (opening w (0 ∷ 0 ∷ [])) zero) ≡ suc (w + suc w)
  needs = trans (opening-length (suc w) []) (+-zero (suc w + suc w))
  by : (k r : Nat) → k ≡ suc (w + suc w) → suc (w + suc w) ≤ r → Closes k r
  by .(suc (w + suc w)) (suc r) refl p = p
  by .(suc (w + suc w)) zero    refl ()
closing zero    (places (n ∷ ns) w)  c = ⊥-elim (subst (λ k → Closes k 0) (one-less n ns w) c)
closing (suc r) (places (n ∷ ns) w)  c = by (equal-or-less (at-least (places ns w)) r (subst (λ k → Closes k (suc r)) (one-less n ns w) c))
  where
  by : _ → Run (places (n ∷ ns) w) (silent (suc r)) none-left
  by (inl e) = places ns w , (failure n ns w , closing r (places ns w) (closes-self (at-least (places ns w)) r e))
  by (inr p) = places (n ∷ ns) w , (delay n ns w , closing r (places (n ∷ ns) w) (subst (λ k → Closes k r) (sym (one-less n ns w)) (still r p)))
    where
    still : (r : Nat) → suc (at-least (places ns w)) ≤ r → Closes (suc (at-least (places ns w))) r
    still (suc r) p = p

------------------------------------------------------------------------
-- `summed`

private
  below-is : (a b : Nat) → suc a ≤ b → (a < b) ≡ true
  below-is zero    (suc b) p = refl
  below-is (suc a) (suc b) p = below-is a b p

  smaller-one : (k m r : Nat) → (k ≤ r) ⊎ (m ≤ r) → (if k < m then k else m) ≤ r
  smaller-one k m r p with k < m in i
  smaller-one k m r (inl p) | true  = p
  smaller-one k m r (inl p) | false = ≤-trans m k r (isn't-below k m i) p
  smaller-one k m r (inr p) | true  = ≤-trans k m r (≤-trans k (suc k) m (≤-suc k k (≤-refl k)) (is-below k m i)) p
  smaller-one k m r (inr p) | false = p

  one-of : (k m r : Nat) → (if k < m then k else m) ≤ r → (k ≤ r) ⊎ (m ≤ r)
  one-of k m r p with k < m
  ... | true  = inl p
  ... | false = inr p

  one-if : (k r : Nat) (E : Ends-left) → Closes k r ⊎ (is-left E r ≡ true) → is-left (with-one k E) r ≡ true
  one-if zero    zero    E                 p        = refl
  one-if (suc k) zero    (ends h m)        (inl ())
  one-if (suc k) zero    (ends h nothing)  (inr e) = e
  one-if (suc k) zero    (ends h (just m)) (inr e) = e
  one-if zero    (suc r) E                 (inl ())
  one-if zero    (suc r) (ends h nothing)  (inr e) = e
  one-if zero    (suc r) (ends h (just m)) (inr e) = e
  one-if (suc k) (suc r) (ends h nothing)  (inl c) = below-is k (suc r) c
  one-if (suc k) (suc r) (ends h nothing)  (inr ())
  one-if (suc k) (suc r) (ends h (just m)) (inl c) = below-is (if suc k < m then suc k else m) (suc (suc r)) (smaller-one (suc k) m (suc r) (inl c))
  one-if (suc k) (suc r) (ends h (just m)) (inr e) = below-is (if suc k < m then suc k else m) (suc (suc r)) (smaller-one (suc k) m (suc r) (inr (is-below m (suc (suc r)) e)))

  only-one : (k r : Nat) (E : Ends-left) → is-left (with-one k E) r ≡ true → Closes k r ⊎ (is-left E r ≡ true)
  only-one zero    zero    E                 e = inl tt
  only-one (suc k) zero    (ends h nothing)  e = inr e
  only-one (suc k) zero    (ends h (just m)) e = inr e
  only-one zero    (suc r) (ends h nothing)  e = inr e
  only-one zero    (suc r) (ends h (just m)) e = inr e
  only-one (suc k) (suc r) (ends h nothing)  e = inl (is-below k (suc r) e)
  only-one (suc k) (suc r) (ends h (just m)) e = by (one-of (suc k) m (suc r) (is-below (if suc k < m then suc k else m) (suc (suc r)) e))
    where
    by : (k ≤ r) ⊎ (m ≤ suc r) → (k ≤ r) ⊎ ((m < suc (suc r)) ≡ true)
    by (inl p) = inl p
    by (inr p) = inr (below-is m (suc (suc r)) p)

left-if : (r : Nat) (Ps : List Places) (P : Places) → P ∈ Ps → Closes (at-least P) r → is-left (summed Ps) r ≡ true
left-if r (Q ∷ Ps) P (inl refl) c = one-if (at-least Q) r (summed Ps) (inl c)
left-if r (Q ∷ Ps) P (inr i)    c = one-if (at-least Q) r (summed Ps) (inr (left-if r Ps P i c))

only-left : (r : Nat) (Ps : List Places) → is-left (summed Ps) r ≡ true → Σ Places λ P → (P ∈ Ps) × Closes (at-least P) r
only-left zero    []       ()
only-left (suc r) []       ()
only-left r       (P ∷ Ps) e = by (only-one (at-least P) r (summed Ps) e)
  where
  on : _ → Σ Places λ Q → (Q ∈ (P ∷ Ps)) × Closes (at-least Q) r
  on (Q , (i , c)) = Q , (inr i , c)
  by : _ → Σ Places λ Q → (Q ∈ (P ∷ Ps)) × Closes (at-least Q) r
  by (inl c) = P , (inl refl , c)
  by (inr e) = on (only-left r Ps e)

------------------------------------------------------------------------
-- An answer that wasn't seen

-- The same entries, or no answer in place of one
Hides : Trace → Trace → Set
Hides []          []           = ⊤
Hides (b ∷ bs)    (true ∷ cs)  = (b ≡ true) × Hides bs cs
Hides (b ∷ bs)    (false ∷ cs) = Hides bs cs
Hides []          (_ ∷ _)      = ⊥
Hides (_ ∷ _)     []           = ⊥

quiet-move : (P Q : Places) (b : Bool) → Q ∈ moves P b → Q ∈ moves P false
quiet-move P                       Q false m          = m
quiet-move (places [] zero)        Q true  ()
quiet-move (places [] (suc w))     Q true  ()
quiet-move (places (zero ∷ ns) w)  Q true  (inl e)    = inl e
quiet-move (places (suc n ∷ ns) w) Q true  (inl e)    = inl e
quiet-move (places (zero ∷ ns) w)  Q true  (inr ())
quiet-move (places (suc n ∷ ns) w) Q true  (inr ())

quiet-first : (first : Nat) (Q : Places) (b : Bool) → Q ∈ first-moves first b → Q ∈ first-moves first false
quiet-first first   Q false m       = m
quiet-first zero    Q true  (inl e) = inl e
quiet-first (suc n) Q true  (inl e) = inl e
quiet-first zero    Q true  (inr ())
quiet-first (suc n) Q true  (inr ())

quieter : (bs cs : Trace) (P Q : Places) → Hides bs cs → Run P bs Q → Run P cs Q
quieter []       []           P Q h       r              = r
quieter (b ∷ bs) (true ∷ cs)  P Q (e , h) (P′ , (m , r)) = P′ , (subst (λ b → P′ ∈ moves P b) e m , quieter bs cs P′ Q h r)
quieter (b ∷ bs) (false ∷ cs) P Q h       (P′ , (m , r)) = P′ , (quiet-move P P′ b m , quieter bs cs P′ Q h r)
quieter []       (_ ∷ _)      P Q ()      r
quieter (_ ∷ _)  []           P Q ()      r

------------------------------------------------------------------------
-- How many places there can be

-- Two after the first transition, and three for each of them after every other one
at-most : Nat → Nat
at-most zero    = 2
at-most (suc n) = at-most n * 3

private
  add-few : (P : Places) (Qs : List Places) → length (add P Qs) ≤ suc (length Qs)
  add-few P Qs with is-in P Qs
  ... | true  = ≤-suc (length Qs) (length Qs) (≤-refl (length Qs))
  ... | false = ≤-refl (length Qs)

  add-all-few : (Ps Qs : List Places) → length (add-all Ps Qs) ≤ length Ps + length Qs
  add-all-few []       Qs = ≤-refl (length Qs)
  add-all-few (P ∷ Ps) Qs = ≤-trans (length (add P (add-all Ps Qs))) (suc (length (add-all Ps Qs))) (suc (length Ps + length Qs)) (add-few P (add-all Ps Qs)) (add-all-few Ps Qs)

  three : (P : Places) (b : Bool) → length (moves P b) ≤ 3
  three (places [] zero)           b     = tt
  three (places [] (suc w))        true  = tt
  three (places [] (suc w))        false = tt
  three (places (n ∷ ns) w)        true  = tt
  three (places (zero ∷ ns) w)     false = tt
  three (places (suc n ∷ ns) w)    false = tt

  each-few : (b : Bool) (Ps : List Places) → length (from-each b Ps) ≤ length Ps * 3
  each-few b []       = tt
  each-few b (P ∷ Ps) = ≤-trans (length (add-all (moves P b) (from-each b Ps))) (length (moves P b) + length (from-each b Ps)) (3 + length Ps * 3)
    (add-all-few (moves P b) (from-each b Ps)) (≤-both (length (moves P b)) 3 (length (from-each b Ps)) (length Ps * 3) (three P b) (each-few b Ps))

  times : (m n : Nat) → m ≤ n → m * 3 ≤ n * 3
  times zero    n       p = tt
  times (suc m) (suc n) p = times m n p

  explore-few : (bs : Trace) (Ps : List Places) (n : Nat) → length Ps ≤ at-most n → length (explore Ps bs) ≤ at-most (length bs + n)
  explore-few []       Ps n p = p
  explore-few (b ∷ bs) Ps n p = subst (λ k → length (explore (from-each b Ps) bs) ≤ at-most k) (+-suc (length bs) n)
    (explore-few bs (from-each b Ps) (suc n) (≤-trans (length (from-each b Ps)) (length Ps * 3) (at-most n * 3) (each-few b Ps) (times (length Ps) (at-most n) p)))

few : (first : Nat) (b : Bool) (bs : Trace) → length (reached first b bs) ≤ at-most (length bs)
few first b bs = subst (λ n → length (reached first b bs) ≤ at-most n) (+-zero (length bs)) (explore-few bs (first-moves first b) 0 (two first b))
  where
  two : (first : Nat) (b : Bool) → length (first-moves first b) ≤ 2
  two first   true  = tt
  two zero    false = tt
  two (suc n) false = tt
