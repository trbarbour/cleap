{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA38M, the reason for the bound, still without searches: a run that leaves three or more transitions
-- to do can be changed in one place so that it leaves fewer, along the same trace.
--
-- The change is made at a transition without an answer, as late as possible. A choice that waited, or one that
-- was made before, becomes a failure, and a choice that was opened becomes one that was made before. What is
-- behind it then only takes one subtree after the other. So at most three transitions are saved, and if four or
-- more were left there is still one.
module CA38M.Shorter where

open import Kics.Base
open import Kics.Bag using (sym ; trans ; cong ; subst)
open import Kics.Runtime using (_≤_ ; ≤-refl ; ≤-suc)
open import CA11F.Machine using (length)
open import CA19J.Runs using (≤-trans ; +-zero ; +-suc)
open import CA35M.Traces using (Trace)
open import CA37M.Places
open import CA37M.Runs

-- What is left with d subtrees in this round and w that wait
needed : (d w : Nat) → Nat
needed d zero    = d
needed d (suc w) = d + suc (suc w + suc w)

at-least-is : (ns : List Nat) (w : Nat) → at-least (places ns w) ≡ needed (length ns) w
at-least-is ns zero    = refl
at-least-is ns (suc w) = refl

-- Nothing is left but one choice that waits. That is three transitions: the new round, and its two sides.
one-waits : Places
one-waits = places [] 1

-- j is less than what Q leaves, and it isn't nothing, unless Q is that place.
Shorter : Places → Nat → Set
Shorter Q j = (suc j ≤ at-least Q) × ((Q ≡ one-waits) ⊎ (1 ≤ j))

-- A run along the same trace that leaves less than Q does
Better : Places → Trace → Places → Set
Better P bs Q = Σ Places λ Q′ → Run P bs Q′ × Shorter Q (at-least Q′)

-- Q has d subtrees in this round, and w wait.
Has : Places → (d w : Nat) → Set
Has (places ns v) d w = (length ns ≡ d) × (v ≡ w)

private
  -- Each transition takes one subtree, with an answer or without.
  takes : (b : Bool) (n : Nat) (ns : List Nat) (w : Nat) → places ns w ∈ moves (places (n ∷ ns) w) b
  takes true  n       ns w = inl refl
  takes false zero    ns w = inl refl
  takes false (suc n) ns w = inl refl

  stays : (n : Nat) (ns : List Nat) (w : Nat) → places (n ∷ ns) w ∈ moves (places (n ∷ ns) w) false
  stays zero    ns w = inr (inl refl)
  stays (suc n) ns w = inr (inl refl)

  all-take : (bs : Trace) (ns : List Nat) (w d : Nat) → length ns ≡ length bs + d → Σ Places λ Q → Run (places ns w) bs Q × (at-least Q ≡ needed d w)
  all-take []       ns       w d e = places ns w , (refl , trans (at-least-is ns w) (cong (λ k → needed k w) e))
  all-take (b ∷ bs) []       w d ()
  all-take (b ∷ bs) (n ∷ ns) w d e = on (all-take bs ns w d (cong pred e))
    where
    pred : Nat → Nat
    pred zero    = zero
    pred (suc n) = n
    on : _ → _
    on (Q , (r , i)) = Q , ((places ns w , (takes b n ns w , r)) , i)

  ------------------------------------------------------------------------
  -- Numbers

  ≤-plus : (a b : Nat) → a ≤ b + a
  ≤-plus a zero    = ≤-refl a
  ≤-plus a (suc b) = ≤-suc a (b + a) (≤-plus a b)

  plus-≤ : (d : Nat) {a b : Nat} → a ≤ b → d + a ≤ d + b
  plus-≤ zero    p = p
  plus-≤ (suc d) p = plus-≤ d p

  from-second : (d : Nat) {a : Nat} → 1 ≤ a → 1 ≤ d + a
  from-second zero    p = p
  from-second (suc d) p = tt

  has-needs : (Q : Places) (d w : Nat) → Has Q d w → at-least Q ≡ needed d w
  has-needs (places ns v) d w (e , i) = trans (at-least-is ns v) (trans (cong (λ d → needed d v) e) (cong (needed d) i))

  is-one : (Q : Places) → Has Q 0 1 → Q ≡ one-waits
  is-one (places [] v)      (e , i) = cong (places []) i
  is-one (places (_ ∷ _) v) (() , i)

  -- One that waits less. That saves two, or three if none waits then.
  fewer-wait : (Q : Places) (d w : Nat) → Has Q d (suc w) → Shorter Q (needed d w)
  fewer-wait Q d w h = subst (suc (needed d w) ≤_) (sym (has-needs Q d (suc w) h)) (less d w) , rest d w h
    where
    less : (d w : Nat) → suc (needed d w) ≤ needed d (suc w)
    less d zero    = subst (λ k → suc k ≤ d + 3) (+-zero d) (subst (_≤ d + 3) (+-suc d 0) (plus-≤ d {1} {3} tt))
    less d (suc w) = subst (_≤ d + suc (suc (suc w) + suc (suc w))) (+-suc d (suc (suc w + suc w)))
      (plus-≤ d {suc (suc (suc w + suc w))} {suc (suc (suc w) + suc (suc w))} (subst (w + suc w ≤_) (sym (+-suc w (suc w))) (≤-suc (w + suc w) (w + suc w) (≤-refl (w + suc w)))))
    rest : (d w : Nat) → Has Q d (suc w) → (Q ≡ one-waits) ⊎ (1 ≤ needed d w)
    rest zero    zero    h = inl (is-one Q h)
    rest (suc d) zero    h = inr tt
    rest d       (suc w) h = inr (from-second d tt)

  -- One subtree less
  one-fewer : (Q : Places) (d w : Nat) → Has Q (suc d) w → 3 ≤ at-least Q → Shorter Q (needed d w)
  one-fewer Q d w h p = subst (suc (needed d w) ≤_) (sym (has-needs Q (suc d) w h)) (less d w) , inr (rest d w (subst (3 ≤_) (has-needs Q (suc d) w h) p))
    where
    less : (d w : Nat) → suc (needed d w) ≤ needed (suc d) w
    less d zero    = ≤-refl d
    less d (suc w) = ≤-refl (d + suc (suc w + suc w))
    rest : (d w : Nat) → 3 ≤ needed (suc d) w → 1 ≤ needed d w
    rest zero    zero    ()
    rest (suc d) zero    p = tt
    rest d       (suc w) p = from-second d tt

------------------------------------------------------------------------
-- What can be changed

-- For a run from these places to Q: it can be changed itself. Or each of its transitions takes one
-- subtree of this round. Or it could be changed if one less had waited before.
data Change (ns : List Nat) (w : Nat) (bs : Trace) (Q : Places) : Set where
  here   : Better (places ns w) bs Q → Change ns w bs Q
  takes-only : (d : Nat) → length ns ≡ length bs + d → Has Q d w → Change ns w bs Q
  before : (v : Nat) → w ≡ suc v → Better (places ns v) bs Q → Change ns w bs Q

private
  first : (P : Places) (b : Bool) {P′ : Places} (bs : Trace) (Q : Places) → P′ ∈ moves P b → Better P′ bs Q → Better P (b ∷ bs) Q
  first P b {P′} bs k m (Q , (r , s)) = Q , ((P′ , (m , r)) , s)

  -- All take one, and the better ones leave what is said.
  by-taking : (bs : Trace) (ns : List Nat) (w d : Nat) (Q : Places) → length ns ≡ length bs + d → Shorter Q (needed d w) → Better (places ns w) bs Q
  by-taking bs ns w d k e s = on (all-take bs ns w d e)
    where
    on : _ → Better (places ns w) bs k
    on (Q , (r , i)) = Q , (r , subst (Shorter k) (sym i) s)

  opening-length : (w : Nat) (ns : List Nat) → length (opening w ns) ≡ (w + w) + length ns
  opening-length zero    ns = refl
  opening-length (suc w) ns = trans (opening-length w (0 ∷ 0 ∷ ns)) (trans (+-suc (w + w) (suc (length ns))) (cong suc (trans (+-suc (w + w) (length ns)) (cong (_+ length ns) (sym (+-suc w w))))))

  opened-length : (w : Nat) → length (opening w (0 ∷ 0 ∷ [])) ≡ suc w + suc w
  opened-length w = trans (opening-length (suc w) []) (+-zero (suc w + suc w))

change : (bs : Trace) (ns : List Nat) (w : Nat) (Q : Places) → Run (places ns w) bs Q → 3 ≤ at-least Q → Change ns w bs Q
change []           ns            w       .(places ns w) refl           p = takes-only (length ns) refl (refl , refl)
change (b ∷ bs)     []            zero    Q (P , (() , r))              p
change (true ∷ bs)  []            (suc w) Q (P , (() , r))              p
change (false ∷ bs) []            (suc w) Q (P , (inr () , r))          p
change (false ∷ bs) []            (suc w) Q (P , (inl refl , r))        p = by (change bs (opening w (0 ∷ 0 ∷ [])) zero Q r p)
  where
  -- Two less at the beginning of the new round
  two-less : (w d : Nat) → suc w + suc w ≡ length bs + d → Has Q d 0 → Change [] (suc w) (false ∷ bs) Q
  two-less w zero i j = ⊥-elim (subst (3 ≤_) (has-needs Q _ _ j) p)
  two-less w (suc zero) i j = ⊥-elim (subst (3 ≤_) (has-needs Q _ _ j) p)
  two-less zero (suc (suc d)) i j = ⊥-elim (too-many (length bs) d (subst (3 ≤_) (has-needs Q _ _ j) p) i)
    where
    too-many : (l d : Nat) → 1 ≤ d → 2 ≡ l + suc (suc d) → ⊥
    too-many l d q e = subst (3 ≤_) (sym e) (≤-trans 3 (suc (suc d)) (l + suc (suc d)) q (≤-plus (suc (suc d)) l))
  two-less (suc w) (suc (suc d)) i j = before (suc w) refl (first (places [] (suc w)) false bs Q (inl refl) (by-taking bs (opening w (0 ∷ 0 ∷ [])) zero d Q (trans (opened-length w) fewer) (subst (suc d ≤_) (sym (has-needs Q (suc (suc d)) 0 j)) (≤-suc (suc d) (suc d) (≤-refl (suc d))) , inr (subst (3 ≤_) (has-needs Q (suc (suc d)) 0 j) p))))
    where
    fewer : suc w + suc w ≡ length bs + d
    fewer = cong (λ { (suc (suc n)) → n ; n → n }) (trans (cong suc (sym (+-suc (suc w) (suc w)))) (trans i (trans (+-suc (length bs) (suc d)) (cong suc (+-suc (length bs) d)))))
  by : Change (opening w (0 ∷ 0 ∷ [])) zero bs Q → Change [] (suc w) (false ∷ bs) Q
  by (here c)           = here (first (places [] (suc w)) false bs Q (inl refl) c)
  by (takes-only d i j) = two-less w d (trans (sym (opened-length w)) i) j
  by (before v () c)
change (true ∷ bs)  (n ∷ ns)      w       Q (P , (inr () , r))          p
change (true ∷ bs)  (n ∷ ns)      w       Q (P , (inl refl , r))        p = taken-one true n ns w (change bs ns w Q r p)
  where
  taken-one : (b : Bool) (n : Nat) (ns : List Nat) (w : Nat) → Change ns w bs Q → Change (n ∷ ns) w (b ∷ bs) Q
  taken-one b n ns w (here c)           = here (first (places (n ∷ ns) w) b bs Q (takes b n ns w) c)
  taken-one b n ns w (takes-only d i j) = takes-only d (cong suc i) j
  taken-one b n ns w (before v e c)     = before v e (first (places (n ∷ ns) v) b bs Q (takes b n ns v) c)
change (false ∷ bs) (n ∷ ns)      w       Q (P , (m , r))               p = by n m
  where
  taken-one : (n : Nat) → Change ns w bs Q → Change (n ∷ ns) w (false ∷ bs) Q
  taken-one n (here c)           = here (first (places (n ∷ ns) w) false bs Q (takes false n ns w) c)
  taken-one n (takes-only d i j) = takes-only d (cong suc i) j
  taken-one n (before v e c)     = before v e (first (places (n ∷ ns) v) false bs Q (takes false n ns v) c)

  -- All subtrees are taken, and so two or more wait.
  none-there : (w : Nat) {ms : List Nat} (n : Nat) → ((v : Nat) → places ms v ∈ moves (places (n ∷ ns) v) false) → length ms ≡ length bs + 0 → Has Q 0 w → Change (n ∷ ns) w (false ∷ bs) Q
  none-there zero          n m i j = ⊥-elim (subst (3 ≤_) (has-needs Q _ _ j) p)
  none-there (suc v) {ms} n m i j = before v refl (first (places (n ∷ ns) v) false bs Q (m v) (by-taking bs ms v 0 Q i (fewer-wait Q 0 v j)))

  suc-is : (a d : Nat) {l : Nat} → suc l ≡ a + suc d → l ≡ a + d
  suc-is a d e = cong (λ { (suc n) → n ; zero → zero }) (trans e (+-suc a d))

  stayed : (n : Nat) → Change (n ∷ ns) w bs Q → Change (n ∷ ns) w (false ∷ bs) Q
  stayed n (here c)                 = here (first (places (n ∷ ns) w) false bs Q (stays n ns w) c)
  stayed n (before v e c)           = before v e (first (places (n ∷ ns) v) false bs Q (stays n ns v) c)
  stayed n (takes-only zero i j)    = none-there w n (stays n ns) i j
  stayed n (takes-only (suc d) i j) = here (first (places (n ∷ ns) w) false bs Q (takes false n ns w) (by-taking bs ns w d Q (suc-is (length bs) d i) (one-fewer Q d w j p)))

  waited : Change ns (suc w) bs Q → Change (zero ∷ ns) w (false ∷ bs) Q
  waited (here c)                = here (first (places (zero ∷ ns) w) false bs Q (inr (inr (inl refl))) c)
  waited (before v e c)          = here (first (places (zero ∷ ns) w) false bs Q (takes false zero ns w) (subst (λ v → Better (places ns v) bs Q) (sym (cong (λ { zero → zero ; (suc n) → n }) e)) c))
  waited (takes-only d i j)      = here (first (places (zero ∷ ns) w) false bs Q (takes false zero ns w) (by-taking bs ns w d Q i (fewer-wait Q d w j)))

  opened : (n : Nat) → Change (n ∷ n ∷ ns) w bs Q → Change (suc n ∷ ns) w (false ∷ bs) Q
  opened n (here c)                 = here (first (places (suc n ∷ ns) w) false bs Q (inr (inr (inl refl))) c)
  opened n (before v e c)           = before v e (first (places (suc n ∷ ns) v) false bs Q (inr (inr (inl refl))) c)
  opened n (takes-only zero i j)    = none-there w (suc n) (λ v → inr (inr (inl refl))) i j
  opened n (takes-only (suc d) i j) = here (first (places (suc n ∷ ns) w) false bs Q (stays (suc n) ns w) (by-taking bs (suc n ∷ ns) w d Q (suc-is (length bs) d i) (one-fewer Q d w j p)))

  by : (n : Nat) → P ∈ moves (places (n ∷ ns) w) false → Change (n ∷ ns) w (false ∷ bs) Q
  by zero    (inl refl)             = taken-one zero (change bs ns w Q r p)
  by zero    (inr (inl refl))       = stayed zero (change bs (zero ∷ ns) w Q r p)
  by zero    (inr (inr (inl refl))) = waited (change bs ns (suc w) Q r p)
  by zero    (inr (inr (inr ())))
  by (suc n) (inl refl)             = taken-one (suc n) (change bs ns w Q r p)
  by (suc n) (inr (inl refl))       = stayed (suc n) (change bs (suc n ∷ ns) w Q r p)
  by (suc n) (inr (inr (inl refl))) = opened n (change bs (n ∷ n ∷ ns) w Q r p)
  by (suc n) (inr (inr (inr ())))

------------------------------------------------------------------------
-- For one choice that waits at the very beginning

-- Q leaves that choice and the subtrees of this round that weren't taken. Without the choice fewer are left.
without-it : (bs : Trace) (d : Nat) (Q : Places) → 0 ≡ length bs + d → Has Q d 1 → Better none-left bs Q
without-it bs d Q e h = by-taking bs [] 0 d Q e (fewer-wait Q d 0 h)

-- Where each transition takes one, no more is left than there was.
no-more : (bs : Trace) (n d : Nat) (Q : Places) → n ≡ length bs + d → Has Q d 0 → at-least Q ≤ n
no-more bs n d Q e h = subst (_≤ n) (sym (has-needs Q d 0 h)) (subst (d ≤_) (sym e) (≤-plus d (length bs)))
