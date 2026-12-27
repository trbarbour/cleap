{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA24Q, when a page stays in one piece. If neither its first number nor the one after
-- its last lies inside a halted end, its rows have the same numbers as before, perhaps in
-- another order. In any case only the rows of an end that the page cuts can leave it.
module CA24Q.Interval where

open import Kics.Base
open import Agda.Builtin.Nat using (_-_ ; _<_)
open import Kics.Bag using (sym ; trans ; cong ; subst)
open import Kics.Runtime using (Tree ; Decisions ; ret ; fail ; choice ; decided)
open import CA14C.Program using (Keys ; Bits ; flip)
open import CA19B.Table using (follow)
open import CA20C.Ends using (End)
open import CA20C.Assign using (assigned ; fate)
open import CA20C.Partition using (Covers ; CoversC)
open import CA21G.Position
open import CA23E.Block using (width ; laid ; stays-inside)
open import CA23E.Carry using (carry ; carryC ; carry-in ; carry-back ; start ; startC ; start-in)
open import CA23E.Moved using (rest-below ; carry-below ; back-below ; back-and-there ; forward ; backward)
open import CA23E.Numbers using (over ; below-add ; not-below ; minus ; below-more ; +-assoc)
open import CA23E.Wins using (gained ; gainedC ; gained-in ; newly)
open import CA24Q.Refine

private variable
  A : Set

private
  the : A → Maybe A → A
  the _ (just x) = x
  the x nothing  = x

  given : {X : Set} (b : Bool) (x : X) {y : X} → only-if b x ≡ just y → (b ≡ true) × (x ≡ y)
  given true x {y} e = refl , cong (the y) e

  both : (a b : Bool) → (a && b) ≡ true → (a ≡ true) × (b ≡ true)
  both true b e = refl , e

  below-not : (j k s : Nat) → (j < k) ≡ true → (s < k) ≡ false → (j < s) ≡ true
  below-not j       zero    s       () b
  below-not zero    (suc k) zero    a  ()
  below-not zero    (suc k) (suc s) a  b = refl
  below-not (suc j) (suc k) zero    a  ()
  below-not (suc j) (suc k) (suc s) a  b = below-not j k s a b

  -- `c` is below `s`, and `k` isn't.
  not-back : (k c s : Nat) → (k < s) ≡ false → (c < s) ≡ true → (k < c) ≡ false
  not-back k       c       zero    a  ()
  not-back zero    c       (suc s) () b
  not-back (suc k) zero    (suc s) a  b = refl
  not-back (suc k) (suc c) (suc s) a  b = not-back k c s a b

------------------------------------------------------------------------
-- 1. A row doesn't cross a clean number.

module _ (m : Nat) (ws : Keys m) where

  bound-kept : (f g : Nat) (δ : Decisions) (t : Tree A) → Covers m ws δ t → (c : Nat) → clean m ws f δ t c ≡ true
             → (k : Nat) → (k < block m δ ws) ≡ true → (carry m ws f g δ t k < c) ≡ (k < c)
  bound-kept f g δ (ret _) h c o k e = refl
  bound-kept f g δ fail    h c o k e = refl
  bound-kept f g δ (choice i l r) h c o k e = go (decided i δ) refl f h o (carry-below m ws f g δ (choice i l r) h k e)
    where
    B = block m δ ws
    at-cut : (j c : Nat) → (j < B) ≡ true → (is-zero c || flip (c < B)) ≡ true → (j < c) ≡ (k < c)
    at-cut zero    zero    b o = none k
      where
      none : (k : Nat) → false ≡ (k < zero)
      none zero    = refl
      none (suc _) = refl
    at-cut (suc j) zero    b o = at-cut zero zero (first (suc j) B b) o
      where
      first : (j B : Nat) → (j < B) ≡ true → (zero < B) ≡ true
      first j zero    ()
      first j (suc B) b = refl
    at-cut j (suc c) b o = past (suc c < B) refl o
      where
      past : (q : Bool) → (suc c < B) ≡ q → flip q ≡ true → (j < suc c) ≡ (k < suc c)
      past true  q ()
      past false q _ = trans (below-not j B (suc c) b q) (sym (below-not k B (suc c) e q))
    go : (d : Maybe Bool) → decided i δ ≡ d → (f : Nat) → CoversC d m ws δ i l r → cleanC d m ws f δ i l r c ≡ true
       → (carryC d m ws f g δ i l r k < B) ≡ true → (carryC d m ws f g δ i l r k < c) ≡ (k < c)
    go (just false) u f       h           o b = bound-kept f g δ l h c o k e
    go (just true)  u f       h           o b = bound-kept f g δ r h c o k e
    go nothing      u zero    h           o b = at-cut _ c b o
    go nothing      u (suc f) (n , p , q) o b = by (c < s) (k < s) refl refl o
      where
      s = block m ((i , false) ∷ δ) ws
      by : (x y : Bool) → (c < s) ≡ x → (k < s) ≡ y → clean-in x m ws f δ i l r s c ≡ true → (carry-in y m ws f g δ i l r s k < c) ≡ (k < c)
      by true  true  cs ks o = bound-kept f g _ l p c o k ks
      by true  false cs ks o = trans (not-back _ c s (not-below s _) cs) (sym (not-back k c s ks cs))
      by false true  cs ks o = trans (below-not _ s c (carry-below m ws f g _ l p k ks) cs) (sym (below-not k s c ks cs))
      by false false cs ks o = trans (shift (carry m ws f g _ r (k - s)) (k - s) (bound-kept f g _ r q (c - s) o (k - s) (rest-below m ws δ i u n k ks e))) (cong (_< c) (over s k ks))
        where
        shift : (a b : Nat) → (a < (c - s)) ≡ (b < (c - s)) → ((s + a) < c) ≡ ((s + b) < c)
        shift a b w = trans (cong ((s + a) <_) (sym (over s c cs))) (trans (below-add s (c - s) a) (trans w (trans (sym (below-add s (c - s) b)) (cong ((s + b) <_) (over s c cs)))))

------------------------------------------------------------------------
-- 2. The page as a set of numbers

module _ (m : Nat) (ws : Keys m) (f g : Nat) (δ : Decisions) (t : Tree A) (h : Covers m ws δ t) where

  private
    B = block m δ ws
    to-new = carry m ws f g δ t

  -- Number by number: on the page before if and only if on the same page now
  interval-kept : (off len : Nat) → keeps-interval m ws f δ t off len ≡ true → (k : Nat) → (k < B) ≡ true → inside off len (to-new k) ≡ inside off len k
  interval-kept off len o k e = let a , b = both _ _ o in
    trans (cong (λ x → flip x && (to-new k < (off + len))) (bound-kept m ws f g δ t h off a k e)) (cong (flip (k < off) &&_) (bound-kept m ws f g δ t h (off + len) b k e))

  -- So the same page at the larger fuel has the same assignments, each once by CA21G.
  still-there : (off len : Nat) → keeps-interval m ws f δ t off len ≡ true → (k : Nat) (ρ : Bits m) (e : End A) → selected m ws f δ t k ≡ just (ρ , e) → inside off len k ≡ true
              → Σ Nat λ j → (selected m ws (f + g) δ t j ≡ just (ρ , fate (assigned m ws δ ρ) (f + g) δ t)) × (inside off len j ≡ true)
  still-there off len o k ρ e s i = to-new k , forward m ws f g δ t h k ρ e s , trans (interval-kept off len o k (fst (given (k < B) _ s))) i

  nothing-new : (off len : Nat) → keeps-interval m ws f δ t off len ≡ true → (j : Nat) (ρ : Bits m) (e : End A) → selected m ws (f + g) δ t j ≡ just (ρ , e) → inside off len j ≡ true
              → Σ Nat λ k → (selected m ws f δ t k ≡ just (ρ , fate (assigned m ws δ ρ) f δ t)) × (inside off len k ≡ true)
  nothing-new off len o j ρ e s i = k , backward m ws f g δ t h j ρ e s , trans (sym (interval-kept off len o k (back-below m ws f g δ t h j b))) (trans (cong (inside off len) (back-and-there m ws f g δ t h j b)) i)
    where
    b = fst (given (j < B) _ s)
    k = carry-back m ws f g δ t j

  -- Any page: a row whose old end lies on the page with all its rows stays on it.
  whole-end-stays : (off len k : Nat) → (k < B) ≡ true → (start m ws f δ t k < off) ≡ false → ((off + len) < (start m ws f δ t k + width m ws f δ t k)) ≡ false
                  → inside off len (to-new k) ≡ true
  whole-end-stays off len k e a b = let j , p , q = stays-inside m ws f g δ t h k e in subst (λ x → inside off len x ≡ true) p
    (joined (above (start m ws f δ t k) j off a) (below-not (start m ws f δ t k + j) (start m ws f δ t k + width m ws f δ t k) (off + len) (trans (below-add (start m ws f δ t k) (width m ws f δ t k) j) q) b))
    where
    joined : {x y : Bool} → x ≡ false → y ≡ true → (flip x && y) ≡ true
    joined refl refl = refl
    above : (a j off : Nat) → (a < off) ≡ false → ((a + j) < off) ≡ false
    above zero    zero    zero    e = refl
    above zero    (suc j) zero    e = refl
    above (suc a) j       zero    e = refl
    above (suc a) j       (suc o) e = above a j o e

------------------------------------------------------------------------
-- 3. The numbers among the winners. CA23E's `success-moves` adds `gained` to the number of a row
-- that had won. That shift is the same at all rows of one old end, so a page needs it once per end.

module _ (m : Nat) (ws : Keys m) where

  one-shift : (f g : Nat) (δ : Decisions) (t : Tree A) → Covers m ws δ t → (k : Nat) → (k < block m δ ws) ≡ true
            → (j : Nat) → (j < width m ws f δ t k) ≡ true → gained m ws f g δ t (start m ws f δ t k + j) ≡ gained m ws f g δ t k
  one-shift f g δ (ret _) h k e j b = refl
  one-shift f g δ fail    h k e j b = refl
  one-shift f g δ (choice i l r) h k e j b = go (decided i δ) refl f h b
    where
    go : (c : Maybe Bool) → decided i δ ≡ c → (f : Nat) → CoversC c m ws δ i l r → (j < block m (follow δ (fst (snd (place-atC c m ws f δ i l r k)))) ws) ≡ true
       → gainedC c m ws f g δ i l r (startC c m ws f δ i l r k + j) ≡ gainedC c m ws f g δ i l r k
    go (just false) u f       h           b = one-shift f g δ l h k e j b
    go (just true)  u f       h           b = one-shift f g δ r h k e j b
    go nothing      u zero    h           b = refl
    go nothing      u (suc f) (n , p , q) b = by (k < s) refl b
      where
      s = block m ((i , false) ∷ δ) ws
      by : (c : Bool) → (k < s) ≡ c → (j < block m (follow δ (fst (snd (place-in c m ws f δ i l r s k)))) ws) ≡ true
         → gained-in ((start-in c m ws f δ i l r s k + j) < s) m ws f g δ i l r s (start-in c m ws f δ i l r s k + j) ≡ gained-in c m ws f g δ i l r s k
      by true  w b = trans (cong (λ c → gained-in c m ws f g δ i l r s x) inside-s) (one-shift f g _ l p k w j b)
        where
        a = start m ws f ((i , false) ∷ δ) l k
        x = a + j
        inside-s : (x < s) ≡ true
        inside-s = let later , z = laid m ws f ((i , false) ∷ δ) l p k w in subst (λ y → (x < y) ≡ true) (trans (+-assoc a _ later) z)
          (below-more x (a + width m ws f ((i , false) ∷ δ) l k) later (trans (below-add a (width m ws f ((i , false) ∷ δ) l k) j) b))
      by false w b = trans (cong (λ y → gained-in (y < s) m ws f g δ i l r s y) (+-assoc s a j)) (trans (cong (λ c → gained-in c m ws f g δ i l r s (s + (a + j))) (not-below s (a + j)))
        (cong (newly m ws f g ((i , false) ∷ δ) l +_) (trans (cong (gained m ws f g ((i , true) ∷ δ) r) (minus s (a + j))) (one-shift f g _ r q (k - s) (rest-below m ws δ i u n k w e) j b))))
        where a = start m ws f ((i , true) ∷ δ) r (k - s)
