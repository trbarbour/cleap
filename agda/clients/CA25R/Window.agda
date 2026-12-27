{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA25R, the facts about numbers alone. `c` sends the numbers below `B` to numbers below
-- `B`, no two to the same one. A window is `len` numbers from `off` on, as far as they are
-- below `B`. If the window's own members all go into it, then nothing else does, because its
-- places are used up. And if they also rise, none of them moves.
module CA25R.Window where

open import Kics.Base
open import Agda.Builtin.Nat using (_-_ ; _<_)
open import Kics.Bag using (sym ; trans ; cong ; subst)
open import CA14C.Program using (flip)
open import CA14C.Project using (size)
open import CA21G.Position using (only-if)
open import CA23E.Numbers using (+-suc ; +-zero ; over ; below-add ; not-below ; or-else)
open import CA23H.Exact using (one-by-one)
open import CA24Q.Refine using (inside)
open import CA25R.Decide

private
  true≢false : true ≡ false → ⊥
  true≢false ()

  both : (a b : Bool) → (a && b) ≡ true → (a ≡ true) × (b ≡ true)
  both true b e = refl , e

  joined : {a b : Bool} → a ≡ true → b ≡ true → (a && b) ≡ true
  joined refl refl = refl

  flipped : (a : Bool) → flip a ≡ true → a ≡ false
  flipped false e = refl

  self : (k : Nat) → (k < suc k) ≡ true
  self zero    = refl
  self (suc k) = self k

  -- Below `suc n` and not `n` itself
  or-last : (k n : Nat) → (k < suc n) ≡ true → ((k < n) ≡ true) ⊎ (k ≡ n)
  or-last zero    zero    e = inr refl
  or-last zero    (suc n) e = inl refl
  or-last (suc k) (suc n) e with or-last k n e
  ... | inl p = inl p
  ... | inr p = inr (cong suc p)

  below-suc : (k n : Nat) → (k < n) ≡ true → (k < suc n) ≡ true
  below-suc zero    n       e = refl
  below-suc (suc k) (suc n) e = below-suc k n e

  same? : (a b : Nat) → (a ≡ b) ⊎ (a ≡ b → ⊥)
  same? zero    zero    = inl refl
  same? zero    (suc b) = inr λ ()
  same? (suc a) zero    = inr λ ()
  same? (suc a) (suc b) with same? a b
  ... | inl p = inl (cong suc p)
  ... | inr n = inr λ q → n (cong (_- 1) q)

------------------------------------------------------------------------
-- 1. No two of `n` numbers go to the same one of `n` places, so each place is taken.

all-taken : (n : Nat) (g : Nat → Nat) → ((x : Nat) → (x < n) ≡ true → (g x < n) ≡ true)
          → ((x y : Nat) → (x < n) ≡ true → (y < n) ≡ true → g x ≡ g y → x ≡ y)
          → (y : Nat) → (y < n) ≡ true → Σ Nat λ x → ((x < n) ≡ true) × (g x ≡ y)
all-taken zero    g into once y ()
all-taken (suc n) g into once y b = go (same? (g n) y)
  where
  v = g n
  -- Without the last number: what went to the last place takes the place that this one had.
  by : {u : Nat} → (u ≡ n) ⊎ (u ≡ n → ⊥) → Nat
  by     (inl _) = v
  by {u} (inr _) = u
  h : Nat → Nat
  h x = by (same? (g x) n)
  apart : (x : Nat) → (x < n) ≡ true → g x ≡ v → ⊥
  apart x e q = true≢false (trans (sym e) (trans (cong (_< n) (once x n (below-suc x n e) (self n) q)) (irr n)))
    where
    irr : (n : Nat) → (n < n) ≡ false
    irr zero    = refl
    irr (suc n) = irr n
  less : (u : Nat) → (u < suc n) ≡ true → (u ≡ n → ⊥) → (u < n) ≡ true
  less u e d with or-last u n e
  ... | inl p = p
  ... | inr p = ⊥-elim (d p)
  h-into : (x : Nat) → (x < n) ≡ true → (h x < n) ≡ true
  h-into x e with same? (g x) n
  ... | inl p = less v (into n (self n)) λ q → apart x e (trans p (sym q))
  ... | inr d = less (g x) (into x (below-suc x n e)) d
  h-once : (x y : Nat) → (x < n) ≡ true → (y < n) ≡ true → h x ≡ h y → x ≡ y
  h-once x y a b q with same? (g x) n | same? (g y) n
  ... | inl p | inl p′ = once x y (below-suc x n a) (below-suc y n b) (trans p (sym p′))
  ... | inl p | inr d  = ⊥-elim (apart y b (sym q))
  ... | inr d | inl p  = ⊥-elim (apart x a q)
  ... | inr d | inr d′ = once x y (below-suc x n a) (below-suc y n b) q
  from-h : (z : Nat) → (Σ Nat λ x → ((x < n) ≡ true) × (h x ≡ z)) → (z ≡ v → ⊥) → Σ Nat λ x → ((x < suc n) ≡ true) × (g x ≡ z)
  from-h z (x , e , q) d with same? (g x) n
  ... | inl p = ⊥-elim (d (sym q))
  ... | inr _ = x , below-suc x n e , q
  to-last : (Σ Nat λ x → ((x < n) ≡ true) × (h x ≡ v)) → Σ Nat λ x → ((x < suc n) ≡ true) × (g x ≡ n)
  to-last (x , e , q) with same? (g x) n
  ... | inl p = x , below-suc x n e , p
  ... | inr _ = ⊥-elim (apart x e q)
  go : (v ≡ y) ⊎ (v ≡ y → ⊥) → Σ Nat λ x → ((x < suc n) ≡ true) × (g x ≡ y)
  go (inl p) = n , self n , p
  go (inr d) with or-last y n b
  ... | inl e    = from-h y (all-taken n h h-into h-once y e) λ q → d (sym q)
  ... | inr refl = to-last (all-taken n h h-into h-once v (less v (into n (self n)) d))

------------------------------------------------------------------------
-- 2. The window as a list

module _ (B : Nat) (c : Nat → Nat) where

  -- Where its members go
  images : (off len : Nat) → List Nat
  images = one-by-one (λ k → only-if (k < B) (c k))

  On : (off len k : Nat) → Set
  On off len k = ((k < B) ≡ true) × (inside off len k ≡ true)

  private
    inside-at : (off len x : Nat) → inside off len (off + x) ≡ (x < len)
    inside-at off len x = trans (cong (λ b → flip b && ((off + x) < (off + len))) (not-below off x)) (below-add off len x)

    after : (o x : Nat) → (o < B) ≡ false → ((o + x) < B) ≡ false
    after o x = go o B
      where
      go : (o B : Nat) → (o < B) ≡ false → ((o + x) < B) ≡ false
      go o       zero    e = none (o + x)
        where
        none : (k : Nat) → (k < 0) ≡ false
        none zero    = refl
        none (suc k) = refl
      go (suc o) (suc B) e = go o B e

  -- A member of the window is `off + x`.
  member : (off len k : Nat) → On off len k → Σ Nat λ x → (off + x ≡ k) × ((x < len) ≡ true)
  member off len k (b , i) = k - off , p , trans (sym (inside-at off len (k - off))) (trans (cong (inside off len) p) i)
    where p = over off k (flipped (k < off) (fst (both (flip (k < off)) _ i)))

  is-member : (off len x : Nat) → ((off + x) < B) ≡ true → (x < len) ≡ true → On off len (off + x)
  is-member off len x b e = b , trans (inside-at off len x) e

  -- How many there are
  members : (off len x : Nat) → (x < size (images off len)) ≡ ((x < len) && ((off + x) < B))
  members off zero      zero    = refl
  members off zero      (suc x) = refl
  members off (suc len) x with off < B in e
  members off (suc len) zero    | true  = trans (sym e) (cong (_< B) (sym (+-zero off)))
  members off (suc len) (suc x) | true  = trans (members (suc off) len x) (cong (λ y → (x < len) && (y < B)) (sym (+-suc off x)))
  members off (suc len) x       | false = trans (none x) (sym (no (x < suc len) (after off x e)))
    where
    none : (k : Nat) → (k < 0) ≡ false
    none zero    = refl
    none (suc k) = refl
    no : (a : Bool) {b : Bool} → b ≡ false → (a && b) ≡ false
    no true  p = p
    no false p = refl

  -- No member leaves the window `lo`, `n`, or the first one that does is named.
  leaver-none : (lo n off len : Nat) → leaver lo n off (images off len) ≡ nothing
              → (x : Nat) → (x < len) ≡ true → ((off + x) < B) ≡ true → inside lo n (c (off + x)) ≡ true
  leaver-none lo n off zero      h x ()
  leaver-none lo n off (suc len) h x a b with off < B in e
  ... | false = ⊥-elim (true≢false (trans (sym b) (after off x e)))
  ... | true  = let i , r = first (inside lo n (c off)) refl h in go i r x a b
    where
    just≢nothing : {p : Nat × Nat} → just p ≡ nothing → ⊥
    just≢nothing ()
    first : (q : Bool) → inside lo n (c off) ≡ q → leaver-in q lo n off (c off) (images (suc off) len) ≡ nothing → (inside lo n (c off) ≡ true) × (leaver lo n (suc off) (images (suc off) len) ≡ nothing)
    first true  i r = i , r
    first false i r = ⊥-elim (just≢nothing r)
    go : inside lo n (c off) ≡ true → leaver lo n (suc off) (images (suc off) len) ≡ nothing → (x : Nat) → (x < suc len) ≡ true → ((off + x) < B) ≡ true → inside lo n (c (off + x)) ≡ true
    go i r zero    a b = trans (cong (λ k → inside lo n (c k)) (+-zero off)) i
    go i r (suc x) a b = trans (cong (λ k → inside lo n (c k)) (+-suc off x)) (leaver-none lo n (suc off) len r x a (trans (cong (_< B) (sym (+-suc off x))) b))

  leaver-all : (lo n off len : Nat) → ((x : Nat) → (x < len) ≡ true → ((off + x) < B) ≡ true → inside lo n (c (off + x)) ≡ true)
             → leaver lo n off (images off len) ≡ nothing
  leaver-all lo n off zero      h = refl
  leaver-all lo n off (suc len) h with off < B in e
  ... | false = refl
  ... | true  = trans (cong (λ b → leaver-in b lo n off (c off) (images (suc off) len)) (trans (cong (λ k → inside lo n (c k)) (sym (+-zero off))) (h 0 refl (trans (cong (_< B) (+-zero off)) e))))
                      (leaver-all lo n (suc off) len λ x a b → trans (cong (λ k → inside lo n (c k)) (sym (+-suc off x))) (h (suc x) a (trans (cong (_< B) (+-suc off x)) b)))

  leaver-some : (lo n off len k j : Nat) → leaver lo n off (images off len) ≡ just (k , j)
              → On off len k × ((c k ≡ j) × (inside lo n j ≡ false))
  leaver-some lo n off zero      k j ()
  leaver-some lo n off (suc len) k j h with off < B in e
  leaver-some lo n off (suc len) k j () | false
  ... | true  with inside lo n (c off) in i
  ...   | false = subst (λ p → On off (suc len) (fst p) × ((c (fst p) ≡ snd p) × (inside lo n (snd p) ≡ false))) (the h) (first , refl , i)
    where
    the : {p q : Nat × Nat} → just p ≡ just q → p ≡ q
    the {p} r = cong (λ { (just x) → x ; nothing → p }) r
    first : On off (suc len) off
    first = subst (On off (suc len)) (+-zero off) (is-member off (suc len) 0 (trans (cong (_< B) (+-zero off)) e) refl)
  ...   | true  = let o , r = leaver-some lo n (suc off) len k j h ; x , p , a = member (suc off) len k o in
    subst (On off (suc len)) (trans (+-suc off x) p) (is-member off (suc len) (suc x) (trans (cong (_< B) (trans (+-suc off x) p)) (fst o)) a) , r

  ----------------------------------------------------------------------
  -- 3. Nothing else comes in.

  module _ (below : (k : Nat) → (k < B) ≡ true → (c k < B) ≡ true)
           (once : (k k′ : Nat) → (k < B) ≡ true → (k′ < B) ≡ true → c k ≡ c k′ → k ≡ k′) where

    Kept : (off len : Nat) → Set
    Kept off len = (k : Nat) → (k < B) ≡ true → inside off len (c k) ≡ inside off len k

    Stays : (off len : Nat) → Set
    Stays off len = (k : Nat) → On off len k → inside off len (c k) ≡ true

    -- Each place of the window is taken by one of its members.
    filled : (off len : Nat) → Stays off len → (j : Nat) → On off len j → Σ Nat λ k → On off len k × (c k ≡ j)
    filled off len h j o = let y , p , a = member off len j o ; x , e , q = all-taken n g into only y (to-n y a (trans (cong (_< B) p) (fst o))) ; u = from-n x e in
      off + x , u , trans (sym (at x e)) (trans (cong (off +_) q) p)
      where
      n = size (images off len)
      g : Nat → Nat
      g x = c (off + x) - off
      to-n : (x : Nat) → (x < len) ≡ true → ((off + x) < B) ≡ true → (x < n) ≡ true
      to-n x a b = trans (members off len x) (joined a b)
      from-n : (x : Nat) → (x < n) ≡ true → On off len (off + x)
      from-n x e = let a , b = both (x < len) _ (trans (sym (members off len x)) e) in is-member off len x b a
      lands : (x : Nat) → (x < n) ≡ true → On off len (c (off + x))
      lands x e = below _ (fst (from-n x e)) , h _ (from-n x e)
      at : (x : Nat) → (x < n) ≡ true → off + g x ≡ c (off + x)
      at x e = over off (c (off + x)) (flipped _ (fst (both (flip (c (off + x) < off)) _ (snd (lands x e)))))
      into : (x : Nat) → (x < n) ≡ true → (g x < n) ≡ true
      into x e = let y , p , a = member off len _ (lands x e) in to-n (g x) (trans (sym (inside-at off len (g x))) (trans (cong (inside off len) (at x e)) (snd (lands x e))))
        (trans (cong (_< B) (at x e)) (fst (lands x e)))
      only : (x y : Nat) → (x < n) ≡ true → (y < n) ≡ true → g x ≡ g y → x ≡ y
      only x y a b q = cancel off (once _ _ (fst (from-n x a)) (fst (from-n y b)) (trans (sym (at x a)) (trans (cong (off +_) q) (at y b))))
        where
        cancel : (o : Nat) → o + x ≡ o + y → x ≡ y
        cancel zero    q = q
        cancel (suc o) q = cancel o (cong (_- 1) q)

    -- Exactly then the window is kept, number by number.
    stays-kept : (off len : Nat) → Stays off len → Kept off len
    stays-kept off len h k b with inside off len k in i
    ... | true  = h k (b , i)
    ... | false with inside off len (c k) in i′
    ...   | false = refl
    ...   | true  = let k′ , o , q = filled off len h (c k) (below k b , i′) in
      ⊥-elim (true≢false (trans (sym (snd o)) (trans (cong (inside off len) (once k′ k (fst o) b q)) i)))

    kept-stays : (off len : Nat) → Kept off len → Stays off len
    kept-stays off len h k (b , i) = trans (h k b) i

  ----------------------------------------------------------------------
  -- 4. The order

  Rises : (off len : Nat) → Set
  Rises off len = (k k′ : Nat) → On off len k → On off len k′ → (k < k′) ≡ true → (c k < c k′) ≡ true

  private
    less-eq : (a b d : Nat) → (b < a) ≡ false → (b < d) ≡ true → (a < d) ≡ true
    less-eq zero    zero    zero    p  ()
    less-eq zero    (suc b) zero    p  ()
    less-eq zero    b       (suc d) p  q = refl
    less-eq (suc a) zero    d       () q
    less-eq (suc a) (suc b) zero    p  ()
    less-eq (suc a) (suc b) (suc d) p  q = less-eq a b d p q

    -- `suc a` is at most `b`.
    up : (a b : Nat) → (b < suc a) ≡ false → (a < b) ≡ true
    up zero    zero    ()
    up (suc a) zero    ()
    up zero    (suc b) e = refl
    up (suc a) (suc b) e = up a b e

    down : (a b : Nat) → (a < b) ≡ true → (b < suc a) ≡ false
    down zero    zero          ()
    down (suc a) zero          ()
    down zero    (suc zero)    e = refl
    down zero    (suc (suc b)) e = refl
    down (suc a) (suc b)       e = down a b e

    chain : (a b d : Nat) → (a < b) ≡ true → (b < d) ≡ true → (a < d) ≡ true
    chain zero    zero    d       () q
    chain (suc a) zero    d       () q
    chain a       (suc b) zero    p  ()
    chain zero    (suc b) (suc d) p  q = refl
    chain (suc a) (suc b) (suc d) p  q = chain a b d p q

    -- A rising list stays above its bound.
    above : (lo off len : Nat) → rising lo (images off len) ≡ true → (x : Nat) → (x < len) ≡ true → ((off + x) < B) ≡ true → (c (off + x) < lo) ≡ false
    above lo off zero      h x () b
    above lo off (suc len) h x a b with off < B in e
    above lo off (suc len) h x       a b | false = ⊥-elim (true≢false (trans (sym b) (after off x e)))
    above lo off (suc len) h zero    a b | true  = trans (cong (λ k → c k < lo) (+-zero off)) (flipped _ (fst (both (flip (c off < lo)) _ h)))
    above lo off (suc len) h (suc x) a b | true  = trans (cong (λ k → c k < lo) (+-suc off x)) (not-less (above (suc (c off)) (suc off) len (snd p) x a (trans (cong (_< B) (sym (+-suc off x))) b)))
      where
      p = both (flip (c off < lo)) _ h
      not-less : {d : Nat} → (d < suc (c off)) ≡ false → (d < lo) ≡ false
      not-less {d} q with or-else (d < lo)
      ... | inr r = r
      ... | inl r = ⊥-elim (true≢false (trans (sym (chain (c off) d lo (up (c off) d q) r)) (flipped _ (fst p))))

  rising-pairs : (lo off len : Nat) → rising lo (images off len) ≡ true → (x y : Nat) → (x < y) ≡ true → (y < len) ≡ true → ((off + y) < B) ≡ true → (c (off + x) < c (off + y)) ≡ true
  rising-pairs lo off len       h x zero    () a b
  rising-pairs lo off zero      h x (suc y) l () b
  rising-pairs lo off (suc len) h x (suc y) l a b with off < B in e
  ... | false = ⊥-elim (true≢false (trans (sym b) (after off (suc y) e)))
  rising-pairs lo off (suc len) h zero    (suc y) l a b | true = subst (λ k → (c k < c (off + suc y)) ≡ true) (sym (+-zero off))
    (subst (λ k → (c off < c k) ≡ true) (sym (+-suc off y)) (up (c off) (c (suc off + y)) (above (suc (c off)) (suc off) len (snd (both (flip (c off < lo)) _ h)) y a (trans (cong (_< B) (sym (+-suc off y))) b))))
  rising-pairs lo off (suc len) h (suc x) (suc y) l a b | true = subst (λ k → (c k < c (off + suc y)) ≡ true) (sym (+-suc off x))
    (subst (λ k → (c (suc off + x) < c k) ≡ true) (sym (+-suc off y)) (rising-pairs (suc (c off)) (suc off) len (snd (both (flip (c off < lo)) _ h)) x y l a (trans (cong (_< B) (sym (+-suc off y))) b)))

  pairs-rising : (lo off len : Nat) → ((x : Nat) → (x < len) ≡ true → ((off + x) < B) ≡ true → (c (off + x) < lo) ≡ false)
               → ((x y : Nat) → (x < y) ≡ true → (y < len) ≡ true → ((off + y) < B) ≡ true → (c (off + x) < c (off + y)) ≡ true) → rising lo (images off len) ≡ true
  pairs-rising lo off zero      u h = refl
  pairs-rising lo off (suc len) u h with off < B in e
  ... | false = refl
  ... | true  = joined (cong flip (trans (cong (λ k → c k < lo) (sym (+-zero off))) (u 0 refl (trans (cong (_< B) (+-zero off)) e))))
    (pairs-rising (suc (c off)) (suc off) len
      (λ x a b → down (c off) (c (suc off + x)) (subst (λ k → (c off < c k) ≡ true) (+-suc off x) (subst (λ k → (c k < c (off + suc x)) ≡ true) (+-zero off) (h 0 (suc x) refl a (trans (cong (_< B) (+-suc off x)) b)))))
      λ x y l a b → subst (λ k → (c (suc off + x) < c k) ≡ true) (+-suc off y) (subst (λ k → (c k < c (off + suc y)) ≡ true) (+-suc off x) (h (suc x) (suc y) l a (trans (cong (_< B) (+-suc off y)) b))))

  private
    -- A rising list of numbers between `lo` and `lo + size` has no gap.
    no-gap : (lo off len : Nat) → rising lo (images off len) ≡ true
           → ((x : Nat) → (x < len) ≡ true → ((off + x) < B) ≡ true → (c (off + x) < (lo + size (images off len))) ≡ true)
           → (x : Nat) → (x < len) ≡ true → ((off + x) < B) ≡ true → c (off + x) ≡ lo + x
    no-gap lo off zero      h u x () b
    no-gap lo off (suc len) h u x a b with off < B in e
    ... | false = ⊥-elim (true≢false (trans (sym b) (after off x e)))
    ... | true  = go x a b
      where
      p = both (flip (c off < lo)) _ h
      N = size (images (suc off) len)
      weaker : (lo′ lo″ : Nat) (js : List Nat) → (lo″ < lo′) ≡ false → rising lo″ js ≡ true → rising lo′ js ≡ true
      weaker lo′ lo″ []       w r = refl
      weaker lo′ lo″ (j ∷ js) w r = let p , q = both (flip (j < lo″)) _ r in joined (cong flip (low (flipped _ p))) q
        where
        low : (j < lo″) ≡ false → (j < lo′) ≡ false
        low s with or-else (j < lo′)
        ... | inr z = z
        ... | inl z = ⊥-elim (true≢false (trans (sym (less-eq lo″ j lo′ s z)) w))
      tail : (x : Nat) → (x < len) ≡ true → ((suc off + x) < B) ≡ true → c (suc off + x) ≡ suc lo + x
      tail = no-gap (suc lo) (suc off) len (weaker (suc lo) (suc (c off)) (images (suc off) len) (flipped _ (fst p)) (snd p))
        λ x a b → trans (cong (_< suc (lo + N)) (cong c (sym (+-suc off x)))) (trans (cong (c (off + suc x) <_) (sym (+-suc lo N))) (u (suc x) a (trans (cong (_< B) (+-suc off x)) b)))
      -- Not below `lo`, and below the next one or the end
      equal : (a b : Nat) → (a < b) ≡ false → (a < suc b) ≡ true → a ≡ b
      equal a b p q with or-last a b q
      ... | inl r = ⊥-elim (true≢false (trans (sym r) p))
      ... | inr r = r
      head-below : (c off < suc lo) ≡ true
      head-below with or-else (0 < N)
      ... | inl z = let a , b = both (0 < len) _ (trans (sym (members (suc off) len 0)) z) in
        trans (cong (c off <_) (sym (trans (tail 0 a b) (+-zero (suc lo))))) (up (c off) (c (suc off + 0)) (above (suc (c off)) (suc off) len (snd p) 0 a b))
      ... | inr z = trans (cong (c off <_) (sym (trans (cong (λ n → lo + suc n) (nil N z)) (trans (+-suc lo 0) (cong suc (+-zero lo))))))
                          (trans (cong (λ k → c k < (lo + suc N)) (sym (+-zero off))) (u 0 refl (trans (cong (_< B) (+-zero off)) e)))
        where
        nil : (n : Nat) → (0 < n) ≡ false → n ≡ 0
        nil zero e = refl
      go : (x : Nat) → (x < suc len) ≡ true → ((off + x) < B) ≡ true → c (off + x) ≡ lo + x
      go zero    a b = trans (cong c (+-zero off)) (trans (equal (c off) lo (flipped _ (fst p)) head-below) (sym (+-zero lo)))
      go (suc x) a b = trans (cong c (+-suc off x)) (trans (tail x a (trans (cong (_< B) (sym (+-suc off x))) b)) (sym (+-suc lo x)))

  -- The members stay in the window and in order only if none of them moves.
  fixed : (below : (k : Nat) → (k < B) ≡ true → (c k < B) ≡ true) (off len : Nat)
        → ((k : Nat) → On off len k → inside off len (c k) ≡ true) → rising 0 (images off len) ≡ true → (k : Nat) → On off len k → c k ≡ k
  fixed below off len s r k o = let x , p , a = member off len k o in trans (cong c (sym p)) (trans (no-gap off off len up-from room x a (trans (cong (_< B) p) (fst o))) p)
    where
    up-from : rising off (images off len) ≡ true
    up-from = pairs-rising off off len (λ x a b → flipped _ (fst (both (flip (c (off + x) < off)) _ (s _ (is-member off len x b a))))) (rising-pairs 0 off len r)
    room : (x : Nat) → (x < len) ≡ true → ((off + x) < B) ≡ true → (c (off + x) < (off + size (images off len))) ≡ true
    room x a b = let o = is-member off len x b a ; y , p , z = member off len (c (off + x)) (below _ b , s _ o) in
      trans (cong (_< (off + size (images off len))) (sym p)) (trans (below-add off _ y) (trans (members off len y) (joined z (trans (cong (_< B) p) (below _ b)))))
