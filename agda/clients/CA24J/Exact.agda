{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA24J, the theorems. A block is recognised exactly if every fitting row passes its
-- guards, and that is exactly if all its remaining assignments win. The final number lies
-- between the bounds at every fuel. More fuel never widens them, and an exhausted search
-- closes them. The request covers the plan.
module CA24J.Exact where

open import Kics.Base
open import Kics.Bag using (each ; sym ; trans ; cong ; subst)
open import Kics.Runtime using (ID ; Decisions ; decided ; search ; status ; Status ; exhausted ; cut ; Exhausted ; _≤_ ; ≤-refl ; choice)
open import CA14C.Program
open import CA18D.Word using (need ; Consistent)
open import CA19B.Told using (solved)
open import CA19B.Plan using (Plan ; Route ; block ; split ; tree)
open import CA20C.Assign using (Named)
open import CA20C.Partition using (Covers ; CoversC)
open import CA20D.Account
open import CA20D.InPlace using (each-++ ; in-two-parts ; pay-on ; runtime ; told-++)
open import CA22I.Bounds using (two^ ; some ; feasible) renaming (interval to by-ends)
open import CA22I.Exact using (final)
open import CA24J.Count
open import CA24J.Rows

private variable
  A : Set

------------------------------------------------------------------------
-- 1. The recogniser

private
  true≢false : {P : Set} → true ≡ false → P
  true≢false ()

  not-same : (a b : Bool) → same-bit a (flip b) ≡ flip (same-bit a b)
  not-same false false = refl
  not-same false true  = refl
  not-same true  false = refl
  not-same true  true  = refl

  flip-twice : (b : Bool) → flip (flip b) ≡ b
  flip-twice false = refl
  flip-twice true  = refl

  alone : (b : Bool) → (b && true) ≡ b
  alone true  = refl
  alone false = refl

-- `opposite` is the negation, on every row.
is-opposite : (n : Nat) (σ : Bits n) (g : Atom n) → check n σ (opposite g) ≡ flip (check n σ g)
is-opposite n σ (s ≐ t) = not-same (value n σ s) (value n σ t)
is-opposite n σ (s ≠ t) = trans (sym (flip-twice _)) (cong flip (sym (not-same (value n σ s) (value n σ t))))

module _ (n : Nat) (δ : Decisions) (ks : Keys n) where

  -- Every row that fits the decisions and the repeated keys passes.
  All-pass : Guards n → Set
  All-pass gs = (σ : Bits n) → Consistent n δ ks σ → satisfies n gs σ ≡ true

  private
    no-member : {X : Set} (xs : List X) → some xs ≡ false → (x : X) → x ∈ xs → ⊥
    no-member []      e x ()
    no-member (_ ∷ _) e x m = true≢false e

    never-fails : (g : Atom n) → can-fail n δ ks g ≡ false → (σ : Bits n) → Consistent n δ ks σ → check n σ g ≡ true
    never-fails g e σ c = go (check n σ g) refl
      where
      go : (b : Bool) → check n σ g ≡ b → check n σ g ≡ true
      go true  u = u
      go false u = ⊥-elim (no-member (solved n δ ks (opposite g ∷ [])) e σ
        (in-solved n δ ks (opposite g ∷ []) σ c (trans (alone _) (trans (is-opposite n σ g) (cong flip u)))))

    cant-fail : (g : Atom n) → ((σ : Bits n) → Consistent n δ ks σ → check n σ g ≡ true) → can-fail n δ ks g ≡ false
    cant-fail g h = go (solved n δ ks (opposite g ∷ [])) λ σ m → of-solved n δ ks (opposite g ∷ []) σ m
      where
      go : (xs : List (Bits n)) → ((σ : Bits n) → σ ∈ xs → Consistent n δ ks σ × (satisfies n (opposite g ∷ []) σ ≡ true)) → some xs ≡ false
      go []      k = refl
      go (σ ∷ _) k = let c , e = k σ (inl refl) in
        true≢false (trans (sym e) (trans (alone _) (trans (is-opposite n σ g) (cong flip (h σ c)))))

    both-true : (a b : Bool) → (a && b) ≡ true → (a ≡ true) × (b ≡ true)
    both-true true  b e = refl , e
    both-true false b ()

  free-sound : (gs : Guards n) → free n δ ks gs ≡ true → All-pass gs
  free-sound []       e σ c = refl
  free-sound (g ∷ gs) e σ c = go (can-fail n δ ks g) refl e
    where
    go : (b : Bool) → can-fail n δ ks g ≡ b → unless b (free n δ ks gs) ≡ true → satisfies n (g ∷ gs) σ ≡ true
    go true  u ()
    go false u e = trans (cong (_&& satisfies n gs σ) (never-fails g u σ c)) (free-sound gs e σ c)

  free-complete : (gs : Guards n) → All-pass gs → free n δ ks gs ≡ true
  free-complete []       h = refl
  free-complete (g ∷ gs) h = trans (cong (λ b → unless b (free n δ ks gs)) (cant-fail g λ σ c → fst (both-true _ _ (h σ c)))) (free-complete gs λ σ c → snd (both-true _ _ (h σ c)))

  -- And CA22I's question: no row that fits passes.
  none-passes : (gs : Guards n) → feasible n ks gs δ ≡ false → (σ : Bits n) → Consistent n δ ks σ → satisfies n gs σ ≡ false
  none-passes gs e σ c = go (satisfies n gs σ) refl
    where
    go : (b : Bool) → satisfies n gs σ ≡ b → satisfies n gs σ ≡ false
    go false u = u
    go true  u = ⊥-elim (no-member (solved n δ ks gs) e σ (in-solved n δ ks gs σ c u))

------------------------------------------------------------------------
-- 2. A stopped block

Contains : Bounds → Nat → Set
Contains b k = (least b ≤ k) × (k ≤ most b)

-- `b` lies inside `c`.
Inside : Bounds → Bounds → Set
Inside b c = (least c ≤ least b) × (most b ≤ most c)

module _ (m : Nat) (ws : Keys m) where

  private
    stand : Decisions → Nat
    stand = stands m ws

    goal : Decisions → Plan A → Nat
    goal δ p = final m ws δ (tree p)

  -- The main theorem: a recognised block counts all of its assignments, and nothing else does
  -- if the request names its open keys.
  free-wins : (δ : Decisions) (n : Nat) (ks : Keys n) (gs : Guards n) (g : Bits n → A) → free n δ ks gs ≡ true → final m ws δ (tree (block n ks gs g)) ≡ stand δ
  free-wins δ n ks gs g e = all-win m ws δ n ks gs g (free-sound n δ ks gs e)

  wins-free : (δ : Decisions) (n : Nat) (ks : Keys n) (gs : Guards n) (g : Bits n → A) → Requests m ws δ n ks → final m ws δ (tree (block n ks gs g)) ≡ stand δ → free n δ ks gs ≡ true
  wins-free δ n ks gs g q e = free-complete n δ ks gs (if-all-win m ws δ n ks q gs g e)

  judged-right : (δ : Decisions) (n : Nat) (ks : Keys n) (gs : Guards n) (g : Bits n → A) → Contains (judged (verdict n δ ks gs) (stand δ)) (goal δ (block n ks gs g))
  judged-right δ n ks gs g = go (free n δ ks gs) (feasible n ks gs δ) refl refl
    where
    k = goal δ (block n ks gs g)
    go : (a b : Bool) → free n δ ks gs ≡ a → feasible n ks gs δ ≡ b → Contains (judged (judge a b) (stand δ)) k
    go true  b     u v = let e = free-wins δ n ks gs g u in ≤-same (sym e) , ≤-same e
    go false true  u v = tt , final-≤ m ws δ (tree (block n ks gs g))
    go false false u v = tt , ≤-same (none-wins m ws δ n ks gs g (none-passes n δ ks gs v))

------------------------------------------------------------------------
-- 3. The bounds along the plan

  -- The interval from any position
  from-here : Nat → Decisions → Route → Plan A → Bounds
  from-here f δ π p = exactly (finished m ws f δ p) ⊕ still-open m ws (waiting (account f δ π p))

  private
    two : {a a′ b b′ : Nat} → a ≡ a′ → b ≡ b′ → (a to b) ≡ (a′ to b′)
    two refl refl = refl

    contains-at : {b b′ : Bounds} {k k′ : Nat} → b ≡ b′ → k ≡ k′ → Contains b′ k′ → Contains b k
    contains-at refl refl h = h

    inside-at : {b b′ c c′ : Bounds} → b ≡ b′ → c ≡ c′ → Inside b′ c′ → Inside b c
    inside-at refl refl h = h

    inside-self : (b : Bounds) → Inside b b
    inside-self (a to b) = ≤-refl a , ≤-refl b

    contains-⊕ : (b c : Bounds) (j k : Nat) → Contains b j → Contains c k → Contains (b ⊕ c) (j + k)
    contains-⊕ (a to b) (c to d) j k (p , q) (p′ , q′) = ≤-plus a j c k p p′ , ≤-plus j b k d q q′

    inside-⊕ : (b b′ c c′ : Bounds) → Inside b c → Inside b′ c′ → Inside (b ⊕ b′) (c ⊕ c′)
    inside-⊕ (a to b) (a′ to b′) (c to d) (c′ to d′) (p , q) (p′ , q′) = ≤-plus c a c′ a′ p p′ , ≤-plus b d b′ d′ q q′

    swap : (a b c d : Nat) → (a + b) + (c + d) ≡ (a + c) + (b + d)
    swap a b c d = trans (+-assoc a b _) (trans (cong (a +_) (trans (sym (+-assoc b c d)) (trans (cong (_+ d) (+-comm b c)) (+-assoc c b d)))) (sym (+-assoc a c _)))

    open-++ : (hs js : List (Held A)) → still-open m ws (hs ++ js) ≡ still-open m ws hs ⊕ still-open m ws js
    open-++ []       js = refl
    open-++ (h ∷ hs) js = trans (cong (of-held m ws h ⊕_) (open-++ hs js)) (two (sym (+-assoc (least (of-held m ws h)) _ _)) (sym (+-assoc (most (of-held m ws h)) _ _)))

    -- Two sides, each with its finished and its waiting part
    sides : (f : Nat) (δ : Decisions) (π : Route) (i : ID) (p q : Plan A)
          → let l = ((i , false) ∷ δ) ; r = ((i , true) ∷ δ) in
            exactly (finished m ws f l p + finished m ws f r q) ⊕ still-open m ws (waiting (account f l (π ▹ (i , false)) p ++ account f r (π ▹ (i , true)) q))
          ≡ from-here f l (π ▹ (i , false)) p ⊕ from-here f r (π ▹ (i , true)) q
    sides f δ π i p q = trans (cong (exactly (finished m ws f _ p + finished m ws f _ q) ⊕_) (trans (cong (still-open m ws) (each-++ (account f _ _ p) _ waiting-in)) (open-++ (waiting (account f _ _ p)) _)))
      (two (swap (finished m ws f _ p) _ _ _) (swap (finished m ws f _ p) _ _ _))

    -- The bounds of a block, for what it still owes
    at-block : Maybe Nat → Nat → Decisions → (n : Nat) → Keys n → Guards n → Bounds
    at-block nothing  k δ n ks gs = exactly k
    at-block (just _) k δ n ks gs = judged (verdict n δ ks gs) (stand δ)

    block-is : (o : Maybe Nat) (k : Nat) (δ : Decisions) (π : Route) (n : Nat) (ks : Keys n) (gs : Guards n) (g : Bits n → A)
             → exactly (if-paid o k) ⊕ still-open m ws (waiting (settle o δ π n ks gs g)) ≡ at-block o k δ n ks gs
    block-is nothing  k δ π n ks gs g = two (+-zero k) (+-zero k)
    block-is (just _) k δ π n ks gs g = two (+-zero _) (+-zero _)

    done-block : (f : Nat) (δ : Decisions) (n : Nat) (ks : Keys n) (gs : Guards n) (g : Bits n → A) → Covers m ws δ (tree (block n ks gs g)) → left-to-pay (need n δ ks) f ≡ nothing
               → fst (by-ends m ws f δ (program n ks gs g)) ≡ goal δ (block n ks gs g)
    done-block f δ n ks gs g c e = sym (reached m ws f δ (program n ks gs g) c (subst (λ o → Exhausted (status o)) (sym (runtime (block n ks gs g) f δ [])) (subst (λ o → Exhausted (status (told-by (settle o δ [] n ks gs g)))) (sym e) tt)))

    at-paid : (f : Nat) (δ : Decisions) (π : Route) (n : Nat) (ks : Keys n) (gs : Guards n) (g : Bits n → A) → Covers m ws δ (tree (block n ks gs g))
            → from-here f δ π (block n ks gs g) ≡ at-block (left-to-pay (need n δ ks) f) (goal δ (block n ks gs g)) δ n ks gs
    at-paid f δ π n ks gs g c = trans (block-is (left-to-pay (need n δ ks) f) _ δ π n ks gs g) (go (left-to-pay (need n δ ks) f) refl)
      where
      go : (o : Maybe Nat) → left-to-pay (need n δ ks) f ≡ o → at-block o (fst (by-ends m ws f δ (program n ks gs g))) δ n ks gs ≡ at-block o (goal δ (block n ks gs g)) δ n ks gs
      go nothing  e = cong exactly (done-block f δ n ks gs g c e)
      go (just _) e = refl

    block-contains : (o : Maybe Nat) (δ : Decisions) (n : Nat) (ks : Keys n) (gs : Guards n) (g : Bits n → A) → Contains (at-block o (goal δ (block n ks gs g)) δ n ks gs) (goal δ (block n ks gs g))
    block-contains nothing  δ n ks gs g = ≤-refl (goal δ (block n ks gs g)) , ≤-refl (goal δ (block n ks gs g))
    block-contains (just _) δ n ks gs g = judged-right δ n ks gs g

------------------------------------------------------------------------
-- 4. Soundness

  contains : (f : Nat) (δ : Decisions) (π : Route) (p : Plan A) → Covers m ws δ (tree p) → Contains (from-here f δ π p) (goal δ p)
  contains f δ π (block n ks gs g) c = contains-at (at-paid f δ π n ks gs g c) refl (block-contains (left-to-pay (need n δ ks) f) δ n ks gs g)
  contains {A} f δ π (split i p q) c = go (decided i δ) refl f c
    where
    at : Maybe Bool → Nat → Bounds
    at o f = exactly (finishedC m ws o f δ i p q) ⊕ still-open m ws (waiting (accountC o f δ π i p q))
    go : (o : Maybe Bool) → decided i δ ≡ o → (f : Nat) → CoversC o m ws δ i (tree p) (tree q) → Contains (at o f) (goal δ (split i p q))
    go (just false) u f       c           = contains-at {b = at (just false) f} refl (final-left m ws δ i (tree p) (tree q) u c) (contains f δ _ p c)
    go (just true)  u f       c           = contains-at {b = at (just true) f} refl (final-right m ws δ i (tree p) (tree q) u c) (contains f δ _ q c)
    go nothing      u zero    c           = tt , ≤-trans (goal δ (split i p q)) (stand δ) _ (final-≤ m ws δ (tree (split i p q))) (≤-same (sym (+-zero (stand δ))))
    go nothing      u (suc f) (n , a , b) = contains-at (sides f δ π i p q) (final-open m ws δ i (tree p) (tree q) u n a b)
      (contains-⊕ (from-here f _ _ p) (from-here f _ _ q) _ _ (contains f _ _ p a) (contains f _ _ q b))

  -- No more than the assignments that agree with the decisions
  private
    judged-≤ : (v : Verdict) (w : Nat) → most (judged v w) ≤ w
    judged-≤ every-row w = ≤-refl w
    judged-≤ no-row    w = tt
    judged-≤ unknown   w = ≤-refl w

  capped : (f : Nat) (δ : Decisions) (π : Route) (p : Plan A) → Covers m ws δ (tree p) → most (from-here f δ π p) ≤ stand δ
  capped f δ π (block n ks gs g) c = subst (λ b → most b ≤ stand δ) (sym (at-paid f δ π n ks gs g c)) (go (left-to-pay (need n δ ks) f))
    where
    go : (o : Maybe Nat) → most (at-block o (goal δ (block n ks gs g)) δ n ks gs) ≤ stand δ
    go nothing  = final-≤ m ws δ (tree (block n ks gs g))
    go (just _) = judged-≤ (verdict n δ ks gs) (stand δ)
  capped f δ π (split i p q) c = go (decided i δ) refl f c
    where
    go : (o : Maybe Bool) → decided i δ ≡ o → (f : Nat) → CoversC o m ws δ i (tree p) (tree q) → most (exactly (finishedC m ws o f δ i p q) ⊕ still-open m ws (waiting (accountC o f δ π i p q))) ≤ stand δ
    go (just false) u f       c           = capped f δ _ p c
    go (just true)  u f       c           = capped f δ _ q c
    go nothing      u zero    c           = ≤-same (+-zero (stand δ))
    go nothing      u (suc f) (n , a , b) = subst (λ b → most b ≤ stand δ) (sym (sides f δ π i p q))
      (≤-trans (most (from-here f _ (π ▹ (i , false)) p) + most (from-here f _ (π ▹ (i , true)) q)) (stand ((i , false) ∷ δ) + stand ((i , true) ∷ δ)) _
        (≤-plus (most (from-here f _ (π ▹ (i , false)) p)) (stand ((i , false) ∷ δ)) (most (from-here f _ (π ▹ (i , true)) q)) (stand ((i , true) ∷ δ)) (capped f _ _ p a) (capped f _ _ q b))
        (≤-same (halves m ws δ i u n)))

------------------------------------------------------------------------
-- 5. Refinement: more fuel never widens the bounds.

  narrows : (f g : Nat) (δ : Decisions) (π : Route) (p : Plan A) → Covers m ws δ (tree p) → Inside (from-here (f + g) δ π p) (from-here f δ π p)
  narrows f g δ π (block n ks gs h) c = inside-at (trans (at-paid (f + g) δ π n ks gs h c) (cong (λ o → at-block o k δ n ks gs) (sym (in-two-parts (need n δ ks) f g)))) (at-paid f δ π n ks gs h c) (go (left-to-pay (need n δ ks) f))
    where
    k = goal δ (block n ks gs h)
    later : (r : Nat) (o : Maybe Nat) → Inside (at-block o k δ n ks gs) (at-block (just r) k δ n ks gs)
    later r nothing  = judged-right δ n ks gs h
    later r (just _) = inside-self (judged (verdict n δ ks gs) (stand δ))
    go : (o : Maybe Nat) → Inside (at-block (pay-on o g) k δ n ks gs) (at-block o k δ n ks gs)
    go nothing  = inside-self (exactly k)
    go (just r) = later r (left-to-pay (suc r) g)
  narrows f g δ π (split i p q) c = go (decided i δ) refl f c
    where
    at : Maybe Bool → Nat → Bounds
    at o f = exactly (finishedC m ws o f δ i p q) ⊕ still-open m ws (waiting (accountC o f δ π i p q))
    go : (o : Maybe Bool) → decided i δ ≡ o → (f : Nat) → CoversC o m ws δ i (tree p) (tree q) → Inside (at o (f + g)) (at o f)
    go (just false) u f       c           = narrows f g δ _ p c
    go (just true)  u f       c           = narrows f g δ _ q c
    go nothing      u zero    c           = tt , ≤-trans (most (at nothing g)) (stand δ) _ (subst (λ o → most (at o g) ≤ stand δ) u (capped g δ π (split i p q) (subst (λ o → CoversC o m ws δ i (tree p) (tree q)) (sym u) c))) (≤-same (sym (+-zero (stand δ))))
    go nothing      u (suc f) (n , a , b) = inside-at (sides (f + g) δ π i p q) (sides f δ π i p q)
      (inside-⊕ (from-here (f + g) _ (π ▹ (i , false)) p) (from-here (f + g) _ (π ▹ (i , true)) q) (from-here f _ (π ▹ (i , false)) p) (from-here f _ (π ▹ (i , true)) q) (narrows f g _ _ p a) (narrows f g _ _ q b))

------------------------------------------------------------------------
-- 6. For a run

module _ {A : Set} (m : Nat) (ws : Keys m) (δ : Decisions) (p : Plan A) (c : Covers m ws δ (tree p)) where

  sound : (f : Nat) → Contains (interval m ws f δ p) (final m ws δ (tree p))
  sound f = contains m ws f δ [] p c

  refines : (f g : Nat) → Inside (interval m ws (f + g) δ p) (interval m ws f δ p)
  refines f g = narrows m ws f g δ [] p c

  -- If the two bounds are one number, it is the final one, even at a cut.
  known : (f : Nat) → least (interval m ws f δ p) ≡ most (interval m ws f δ p) → least (interval m ws f δ p) ≡ final m ws δ (tree p)
  known f e = let a , b = sound f in ≤-both _ _ a (≤-trans (final m ws δ (tree p)) _ _ b (≤-same (sym e)))

  -- They are if nothing waits, or if each waiting item is a block with a verdict.
  Settled : Held A → Set
  Settled h = least (of-held m ws h) ≡ most (of-held m ws h)

  AllSettled : List (Held A) → Set
  AllSettled []       = ⊤
  AllSettled (h ∷ hs) = Settled h × AllSettled hs

  closed : (f : Nat) → AllSettled (waiting (account f δ [] p)) → least (interval m ws f δ p) ≡ final m ws δ (tree p)
  closed f s = known f (cong (finished m ws f δ p +_) (go (waiting (account f δ [] p)) s))
    where
    go : (hs : List (Held A)) → AllSettled hs → least (still-open m ws hs) ≡ most (still-open m ws hs)
    go []       s       = refl
    go (h ∷ hs) (s , t) = plus s (go hs t)

  -- An exhausted search has nothing that waits.
  exhausted-closed : (f : Nat) → Exhausted (status (search f δ (tree p))) → least (interval m ws f δ p) ≡ final m ws δ (tree p)
  exhausted-closed f x = closed f (go (account f δ [] p) (subst (λ o → Exhausted (status o)) (runtime p f δ []) x))
    where
    go : (is : Account A) → Exhausted (status (told-by is)) → AllSettled (waiting is)
    go []            x = tt
    go (have _ ∷ is) x = go is x
    go (wait _ ∷ is) ()

-- Without the questions each waiting item gets 0 and all of its assignments. The bounds lie inside.
unasked : (m : Nat) → Keys m → List (Held A) → Bounds
unasked m ws []       = exactly 0
unasked m ws (h ∷ hs) = (0 to stands m ws (decisions h)) ⊕ unasked m ws hs

sharper : (m : Nat) (ws : Keys m) (hs : List (Held A)) → Inside (still-open m ws hs) (unasked m ws hs)
sharper m ws []       = tt , tt
sharper m ws (h ∷ hs) = let a , b = sharper m ws hs ; d , e = one-item (decisions h) (work h) in
  ≤-plus 0 (least (of-held m ws h)) (least (unasked m ws hs)) (least (still-open m ws hs)) d a , ≤-plus (most (of-held m ws h)) (stands m ws (decisions h)) _ _ e b
  where
  by : (v : Verdict) (w : Nat) → Inside (judged v w) (0 to w)
  by every-row w = tt , ≤-refl w
  by no-row    w = tt , tt
  by unknown   w = tt , ≤-refl w
  one-item : (δ : Decisions) (u : Work _) → Inside (of-work m ws δ u) (0 to stands m ws δ)
  one-item δ (unsplit i p q)    = by unknown (stands m ws δ)
  one-item δ (part n ks gs g _) = by (verdict n δ ks gs) (stands m ws δ)
