{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA31C, the search for a path that asks for all open keys of a tree. It works through
-- a line of open parts of the tree. One PROBE takes the first part and follows one path in
-- it, guided by a given assignment. Where the path has to choose, the other side joins the
-- end of the line. Where few keys are left, one ordinary search of what is below decides
-- all of it at once. The number of probes is given, and nothing else ends the search early.
--
-- So all paths that leave the guide once are tried before those that leave it twice.
module CA31C.Hunt where

open import Agda.Builtin.Nat using (_<_)
open import Kics.Base
open import Kics.Bag using (sym; trans; cong; subst)
open import Kics.Runtime using (ID; Decisions; decided; sameID; Tree; ret; choice; fail; search; status; Status; cut; exhausted; _≤_; ≤-refl; ≤-suc)
open import CA15E.Assignments using (Assignment; Agrees; same-key; key-itself; agrees-newest; agrees-less; agrees-more)
open import CA18B.Justified using (Known-key; Coveredᵀ)
open import CA22L.Cost using (Once; price; price-listed)
open import CA27B.Numbers using (go-on; go-on-agrees)
open import CA27B.Path using (Open; Asks; AsksC; Asks-all)
open import CA28O.Way using (Decided)
open import CA30C.Use using (shown)
open import CA29S.Exact using (Path-for; cut-path; path-cuts)

private variable
  A X Y : Set

------------------------------------------------------------------------
-- 1. What a hunt says about `X`, and how many probes it had left. To have stopped is no answer.

data Reply (X : Set) : Set where
  a-path  : X → Nat → Reply X
  none    : (X → ⊥) → Nat → Reply X
  stopped : Reply X

carried : (X → Y) → (Y → X) → Reply X → Reply Y
carried to from (a-path x n) = a-path (to x) n
carried to from (none k n)   = none (λ y → k (from y)) n
carried to from stopped      = stopped

-- It knows, and it has found a path.
Knows : Reply X → Set
Knows (a-path _ _) = ⊤
Knows (none _ _)   = ⊤
Knows stopped      = ⊥

still-knows : (to : X → Y) (from : Y → X) (a : Reply X) → Knows a → Knows (carried to from a)
still-knows to from (a-path _ _) h = tt
still-knows to from (none _ _)   h = tt
still-knows to from stopped      ()

Found : Reply X → Set
Found (a-path _ _) = ⊤
Found (none _ _)   = ⊥
Found stopped      = ⊥

still-found : (to : X → Y) (from : Y → X) (a : Reply X) → Found a → Found (carried to from a)
still-found to from (a-path _ _) h = tt
still-found to from (none _ _)   ()
still-found to from stopped      ()

is-path : Reply X → Bool
is-path (a-path _ _) = true
is-path (none _ _)   = false
is-path stopped      = false

-- Whoever knows says the same.
as-decided : (a : Reply X) (d : Decided X) → Knows a → is-path a ≡ shown d
as-decided (a-path _ _) (inl _) _ = refl
as-decided (a-path x _) (inr k) _ = ⊥-elim (k x)
as-decided (none k _)   (inl x) _ = ⊥-elim (k x)
as-decided (none _ _)   (inr _) _ = refl
as-decided stopped      d       ()

------------------------------------------------------------------------
-- 2. The paths of a tree, and how many there are

ways : Tree A → Nat
ways (ret _)        = 1
ways (choice i l r) = ways l + ways r
ways fail           = 1

private
  ≤-trans : (a b c : Nat) → a ≤ b → b ≤ c → a ≤ c
  ≤-trans zero    b       c       p q = tt
  ≤-trans (suc a) (suc b) (suc c) p q = ≤-trans a b c p q

  on-left : (a b : Nat) → b ≤ a + b
  on-left zero    b = ≤-refl b
  on-left (suc a) b = ≤-suc b (a + b) (on-left a b)

  on-right : (a b : Nat) → a ≤ a + b
  on-right zero    b = tt
  on-right (suc a) b = on-right a b

  add-left : (a b c : Nat) → b ≤ c → a + b ≤ a + c
  add-left zero    b c p = p
  add-left (suc a) b c p = add-left a b c p

  add-right : (a b c : Nat) → a ≤ b → a + c ≤ b + c
  add-right zero    b       c p = on-left b c
  add-right (suc a) (suc b) c p = add-right a b c p

  past : (a b : Nat) → a + suc b ≡ suc (a + b)
  past zero    b = refl
  past (suc a) b = suc-both (past a b)
    where
    suc-both : {m n : Nat} → m ≡ n → suc m ≡ suc n
    suc-both refl = refl

  moved : (a b c : Nat) → (a + b) + c ≡ a + (b + c)
  moved zero    b c = refl
  moved (suc a) b c = by (moved a b c)
    where
    by : {m n : Nat} → m ≡ n → suc m ≡ suc n
    by refl = refl

  swapped : (a b : Nat) → a + b ≡ b + a
  swapped zero    b = nil b
    where
    nil : (b : Nat) → b ≡ b + zero
    nil zero    = refl
    nil (suc b) = by (nil b)
      where
      by : {m n : Nat} → m ≡ n → suc m ≡ suc n
      by refl = refl
  swapped (suc a) b = trans (by (swapped a b)) (sym (past b a))
    where
    by : {m n : Nat} → m ≡ n → suc m ≡ suc n
    by refl = refl

  no-just : {b : Bool} → _≡_ {A = Maybe Bool} (just b) nothing → ⊥
  no-just ()

one-way : (T : Tree A) → 1 ≤ ways T
one-way (ret _)        = tt
one-way (choice i l r) = ≤-trans 1 (ways l) (ways l + ways r) (one-way l) (on-right (ways l) (ways r))
one-way fail           = tt

side : Bool → Tree A → Tree A → Tree A
side false l r = l
side true  l r = r

------------------------------------------------------------------------
-- 3. The hunt. `js` are the keys, each listed once. With at most `r` open keys the rest is
-- decided at once.

module _ {A : Set} (js : List ID) (once : Once js) (r : Nat) (g : Assignment) where

  -- A part of the tree: the decisions on the way to it, itself, and the number of open keys
  record Part : Set where
    constructor part
    field
      before  : Decisions
      below   : Tree A
      open-n  : Nat
      covered : Coveredᵀ js below
      counted : price js before ≡ open-n

  There : Part → Set
  There o = Path-for (Part.before o) (Part.below o) js

  Some : List Part → Set
  Some []       = ⊥
  Some (o ∷ os) = There o ⊎ Some os

  ways-in : List Part → Nat
  ways-in []       = 0
  ways-in (o ∷ os) = ways (Part.below o) + ways-in os

  private
    past-first : (os os′ : List Part) → Some (os ++ os′) → Some os ⊎ Some os′
    past-first []       os′ s       = inr s
    past-first (o ∷ os) os′ (inl x) = inl (inl x)
    past-first (o ∷ os) os′ (inr s) = by (past-first os os′ s)
      where
      by : Some os ⊎ Some os′ → Some (o ∷ os) ⊎ Some os′
      by (inl s) = inl (inr s)
      by (inr s) = inr s

    in-first : (os os′ : List Part) → Some os → Some (os ++ os′)
    in-first (o ∷ os) os′ (inl x) = inl x
    in-first (o ∷ os) os′ (inr s) = inr (in-first os os′ s)

    in-second : (os os′ : List Part) → Some os′ → Some (os ++ os′)
    in-second []       os′ s = s
    in-second (o ∷ os) os′ s = inr (in-second os os′ s)

    ways-both : (os os′ : List Part) → ways-in (os ++ os′) ≡ ways-in os + ways-in os′
    ways-both []       os′ = refl
    ways-both (o ∷ os) os′ = trans (by (ways-both os os′)) (sym (moved (ways (Part.below o)) (ways-in os) (ways-in os′)))
      where
      by : {m n : Nat} → m ≡ n → ways (Part.below o) + m ≡ ways (Part.below o) + n
      by refl = refl

  -- What one probe says about `X` in a tree of `n` ways: a path, or the parts that it left
  -- open. What it looks for is in one of them or nowhere, and they have fewer ways in all.
  data Probe (X : Set) (n : Nat) : Set where
    hit    : X → Probe X n
    passed : (os : List Part) → (X → Some os) → (Some os → X) → suc (ways-in os) ≤ n → Probe X n

  further : (a n : Nat) → a ≤ n → (X → Y) → (Y → X) → Probe X a → Probe Y n
  further a n h to from (hit x)          = hit (to x)
  further a n h to from (passed os f b s) = passed os (λ y → f (from y)) (λ q → to (b q)) (≤-trans (suc (ways-in os)) a n s h)

  -- The other side joins the parts, before those that lie deeper.
  beside : (o : Part) (a n : Nat) → ways (Part.below o) + a ≤ n → (X → Y) → (There o → Y) → (Y → There o ⊎ X) → Probe X a → Probe Y n
  beside o a n h to other from (hit x)          = hit (to x)
  beside o a n h to other from (passed os f b s) = passed (o ∷ os) (λ y → on (from y)) (λ { (inl x) → other x ; (inr q) → to (b q) })
    (≤-trans (suc (w + ways-in os)) (w + a) n (subst (_≤ w + a) (past w (ways-in os)) (add-left w (suc (ways-in os)) a s)) h)
    where
    w = ways (Part.below o)
    on : There o ⊎ _ → Some (o ∷ os)
    on (inl x) = inl x
    on (inr x) = inr (f x)

  module _ (δ : Decisions) where

    private
      Goal : Tree A → Set
      Goal T = Path-for δ T js

      as-side : (b : Bool) (e : Assignment) (l r : Tree A) (j : ID) → AsksC b e l r j → Asks e (side b l r) j
      as-side false e l r j q = q
      as-side true  e l r j q = q

      from-side : (b : Bool) (e : Assignment) (l r : Tree A) (j : ID) → Asks e (side b l r) j → AsksC b e l r j
      from-side false e l r j q = q
      from-side true  e l r j q = q

    -- A decided key asks for nothing new.
    module Known (i : ID) (b : Bool) (o : decided i δ ≡ just b) (l r : Tree A) where

      up : Path-for δ (side b l r) js → Goal (choice i l r)
      up (e , a , q) = e , a , λ j k n → inr (subst (λ c → AsksC c e l r j) (sym (a i b o)) (from-side b e l r j (q j k n)))

      down : Goal (choice i l r) → Path-for δ (side b l r) js
      down (e , a , q) = e , a , λ j k n → on j n (q j k n)
        where
        on : (j : ID) → Open δ j → Asks e (choice i l r) j → Asks e (side b l r) j
        on j n (inl p) = ⊥-elim (no-just (trans (sym o) (subst (Open δ) (sym p) n)))
        on j n (inr s) = as-side b e l r j (subst (λ c → AsksC c e l r j) (a i b o) s)

    -- An open one has two sides.
    module Unknown (i : ID) (o : Open δ i) (l r : Tree A) where

      private
        still-open : (j : ID) (b : Bool) → sameID j i ≡ false → Open δ j → Open ((i , b) ∷ δ) j
        still-open j b d n with sameID j i
        still-open j b d  n | false = n
        still-open j b () n | true

        was-open : (j : ID) (b : Bool) → Open ((i , b) ∷ δ) j → Open δ j × (sameID j i ≡ false)
        was-open j b n with sameID j i
        was-open j b n  | false = n , refl
        was-open j b () | true

      up : (b : Bool) → Path-for ((i , b) ∷ δ) (side b l r) js → Goal (choice i l r)
      up b (e , a , q) = e , agrees-less i b δ e o a , λ j k n → on j k n (sameID j i) refl
        where
        on : (j : ID) → Known-key js j → Open δ j → (c : Bool) → sameID j i ≡ c → Asks e (choice i l r) j
        on j k n true  s = inl (sym (same-key j i s))
        on j k n false s = inr (subst (λ c → AsksC c e l r j) (sym (agrees-newest i b δ e a)) (from-side b e l r j (q j k (still-open j b s n))))

      down : Goal (choice i l r) → Σ Bool λ b → Path-for ((i , b) ∷ δ) (side b l r) js
      down (e , a , q) = e i , e , agrees-more i δ e a , λ j k n → on j n (q j k (fst (was-open j (e i) n)))
        where
        no-both : {c : Bool} → c ≡ true → c ≡ false → ⊥
        no-both refl ()
        on : (j : ID) → Open ((i , e i) ∷ δ) j → Asks e (choice i l r) j → Asks e (side (e i) l r) j
        on j n (inl p) = ⊥-elim (no-both (subst (λ i′ → sameID i′ i ≡ true) p (key-itself i)) (snd (was-open j (e i) n)))
        on j n (inr s) = as-side (e i) e l r j s

  -- The rest at once: one ordinary search with fuel for all open keys but one
  at-once : (δ : Decisions) (T : Tree A) (m : Nat) → Coveredᵀ js T → price js δ ≡ suc m → Decided (Path-for δ T js)
  at-once δ T m k q = by (status (search m δ T)) refl
    where
    by : (s : Status) → status (search m δ T) ≡ s → Decided (Path-for δ T js)
    by cut       x = inl (cut-path js once m δ T k (subst (_≤ suc m) (sym q) (≤-refl m)) x)
    by exhausted x = inr λ w → not-cut (trans (sym x) (path-cuts js once m δ T q w))
      where
      not-cut : exhausted ≡ cut → ⊥
      not-cut ()

  settled : (n : Nat) → 1 ≤ n → Decided X → Probe X n
  settled n h (inl x) = hit x
  settled n h (inr k) = passed [] k (λ ()) h

  private
    suc-same : {m n : Nat} → suc m ≡ suc n → m ≡ n
    suc-same = cong less-one
      where
      less-one : Nat → Nat
      less-one zero    = zero
      less-one (suc n) = n

    -- With no key open each path will do.
    nothing-open : (δ : Decisions) (T : Tree A) → price js δ ≡ zero → Path-for δ T js
    nothing-open δ T q = go-on δ , go-on-agrees δ , λ j k n → ⊥-elim (no-suc (trans (sym q) (price-listed j true δ js once n k)))
      where
      no-suc : {n : Nat} → zero ≡ suc n → ⊥
      no-suc ()

  probe  : (δ : Decisions) (T : Tree A) (p : Nat) → Coveredᵀ js T → price js δ ≡ p → Probe (Path-for δ T js) (ways T)
  walk   : (few : Bool) (δ : Decisions) (T : Tree A) (m : Nat) → Coveredᵀ js T → price js δ ≡ suc m → Probe (Path-for δ T js) (ways T)
  chosen : (c : Maybe Bool) (δ : Decisions) (i : ID) (l r : Tree A) (m : Nat) → decided i δ ≡ c → Coveredᵀ js (choice i l r) → price js δ ≡ suc m
         → Probe (Path-for δ (choice i l r) js) (ways l + ways r)
  guided : (b : Bool) (δ : Decisions) (i : ID) (l r : Tree A) (m : Nat) → Open δ i → Coveredᵀ js (choice i l r) → price js δ ≡ suc m
         → Probe (Path-for δ (choice i l r) js) (ways l + ways r)
  probe δ T zero    k q = hit (nothing-open δ T q)
  probe δ T (suc m) k q = walk (m < r) δ T m k q
  walk true  δ T              m k q = settled (ways T) (one-way T) (at-once δ T m k q)
  walk false δ (ret v)        m k q = settled 1 tt (at-once δ (ret v) m k q)
  walk false δ fail           m k q = settled 1 tt (at-once δ fail m k q)
  walk false δ (choice i l r) m k q = chosen (decided i δ) δ i l r m refl k q
  chosen (just false) δ i l r m o (_ , kl , _) q = further (ways l) (ways l + ways r) (on-right (ways l) (ways r)) (Known.up δ i false o l r) (Known.down δ i false o l r) (probe δ l (suc m) kl q)
  chosen (just true)  δ i l r m o (_ , _ , kr) q = further (ways r) (ways l + ways r) (on-left (ways l) (ways r)) (Known.up δ i true o l r) (Known.down δ i true o l r) (probe δ r (suc m) kr q)
  chosen nothing      δ i l r m o k            q = guided (g i) δ i l r m o k q
  guided false δ i l r m o (ki , kl , kr) q = beside (part ((i , true) ∷ δ) r m kr (less true)) (ways l) (ways l + ways r) (subst (_≤ ways l + ways r) (swapped (ways l) (ways r)) (≤-refl (ways l + ways r)))
    (U.up false) (U.up true) (λ x → on (U.down x)) (probe ((i , false) ∷ δ) l m kl (less false))
    where
    module U = Unknown δ i o l r
    less : (b : Bool) → price js ((i , b) ∷ δ) ≡ m
    less b = suc-same (trans (sym (price-listed i b δ js once o ki)) q)
    on : Σ Bool _ → _ ⊎ _
    on (false , x) = inr x
    on (true  , x) = inl x
  guided true  δ i l r m o (ki , kl , kr) q = beside (part ((i , false) ∷ δ) l m kl (less false)) (ways r) (ways l + ways r) (≤-refl (ways l + ways r))
    (U.up true) (U.up false) (λ x → on (U.down x)) (probe ((i , true) ∷ δ) r m kr (less true))
    where
    module U = Unknown δ i o l r
    less : (b : Bool) → price js ((i , b) ∷ δ) ≡ m
    less b = suc-same (trans (sym (price-listed i b δ js once o ki)) q)
    on : Σ Bool _ → _ ⊎ _
    on (true  , x) = inr x
    on (false , x) = inl x

  -- With this many probes. Only a line that is empty says that there is no path.
  hunt : Nat → (os : List Part) → Reply (Some os)
  next : (n : Nat) (o : Part) (os : List Part) → Probe (There o) (ways (Part.below o)) → Reply (Some (o ∷ os))
  hunt n       []                      = none (λ ()) n
  hunt zero    (_ ∷ _)                 = stopped
  hunt (suc n) (o@(part δ T p k q) ∷ os) = next n o os (probe δ T p k q)
  next n o os (hit x)             = a-path (inl x) n
  next n o os (passed left f b _) = carried to from (hunt n (os ++ left))
    where
    to : Some (os ++ left) → Some (o ∷ os)
    to s = by (past-first os left s)
      where
      by : Some os ⊎ Some left → Some (o ∷ os)
      by (inl x) = inr x
      by (inr x) = inl (b x)
    from : Some (o ∷ os) → Some (os ++ left)
    from (inl x) = in-second os left (f x)
    from (inr x) = in-first os left x

  ------------------------------------------------------------------------
  -- 4. A budget of all ways is enough: the hunt doesn't stop before it knows.

  enough : (n : Nat) (os : List Part) → ways-in os ≤ n → Knows (hunt n os)
  enough n       []       h = tt
  enough zero    (o ∷ os) h = ≤-trans 1 (ways (Part.below o)) 0 (one-way (Part.below o)) (≤-trans (ways (Part.below o)) (ways-in (o ∷ os)) 0 (on-right (ways (Part.below o)) (ways-in os)) h)
  enough (suc n) (o@(part δ T p k q) ∷ os) h = by (probe δ T p k q)
    where
    by : (x : Probe (There o) (ways T)) → Knows (next n o os x)
    by (hit _)             = tt
    by (passed left f b s) = still-knows _ _ (hunt n (os ++ left)) (enough n (os ++ left) fewer)
      where
      fewer : ways-in (os ++ left) ≤ n
      fewer = subst (_≤ n) (sym (trans (ways-both os left) (swapped (ways-in os) (ways-in left))))
        (≤-trans (suc (ways-in left + ways-in os)) (ways T + ways-in os) (suc n) (add-right (suc (ways-in left)) (ways T) (ways-in os) s) h)

  ------------------------------------------------------------------------
  -- 5. If the guide itself is such a path, the first probe finds one.

  Hit : {n : Nat} → Probe X n → Set
  Hit (hit _)          = ⊤
  Hit (passed _ _ _ _) = ⊥

  private
    further-hit : (a n : Nat) (h : a ≤ n) (to : X → Y) (from : Y → X) (x : Probe X a) → Hit x → Hit (further a n h to from x)
    further-hit a n h to from (hit _) c = tt
    further-hit a n h to from (passed _ _ _ _) ()

    beside-hit : (o : Part) (a n : Nat) (h : ways (Part.below o) + a ≤ n) (to : X → Y) (other : There o → Y) (from : Y → There o ⊎ X) (x : Probe X a) → Hit x → Hit (beside o a n h to other from x)
    beside-hit o a n h to other from (hit _) c = tt
    beside-hit o a n h to other from (passed _ _ _ _) ()

    settled-hit : (n : Nat) (h : 1 ≤ n) (d : Decided X) → X → Hit (settled n h d)
    settled-hit n h (inl _) x = tt
    settled-hit n h (inr k) x = k x

  Good : Decisions → Tree A → Set
  Good δ T = Agrees δ g × Asks-all g δ T js

  private
    good-hit    : (δ : Decisions) (T : Tree A) (p : Nat) (k : Coveredᵀ js T) (q : price js δ ≡ p) → Good δ T → Hit (probe δ T p k q)
    walk-hit    : (few : Bool) (δ : Decisions) (T : Tree A) (m : Nat) (k : Coveredᵀ js T) (q : price js δ ≡ suc m) → Good δ T → Hit (walk few δ T m k q)
    chosen-hit  : (c : Maybe Bool) (δ : Decisions) (i : ID) (l r : Tree A) (m : Nat) (o : decided i δ ≡ c) (k : Coveredᵀ js (choice i l r)) (q : price js δ ≡ suc m)
                → Good δ (choice i l r) → Hit (chosen c δ i l r m o k q)
    guided-hit  : (b : Bool) (δ : Decisions) (i : ID) (l r : Tree A) (m : Nat) (o : Open δ i) (k : Coveredᵀ js (choice i l r)) (q : price js δ ≡ suc m)
                → Good ((i , b) ∷ δ) (side b l r) → Hit (guided b δ i l r m o k q)
    good-hit δ T zero    k q w = tt
    good-hit δ T (suc m) k q w = walk-hit (m < r) δ T m k q w
    walk-hit true  δ T              m k q w = settled-hit (ways T) (one-way T) (at-once δ T m k q) (g , w)
    walk-hit false δ (ret v)        m k q w = settled-hit 1 tt (at-once δ (ret v) m k q) (g , w)
    walk-hit false δ fail           m k q w = settled-hit 1 tt (at-once δ fail m k q) (g , w)
    walk-hit false δ (choice i l r) m k q w = chosen-hit (decided i δ) δ i l r m refl k q w
    chosen-hit (just false) δ i l r m o (_ , kl , _) q w = further-hit _ _ _ _ _ (probe δ l (suc m) kl q) (good-hit δ l (suc m) kl q (snd (Known.down δ i false o l r (g , w))))
    chosen-hit (just true)  δ i l r m o (_ , _ , kr) q w = further-hit _ _ _ _ _ (probe δ r (suc m) kr q) (good-hit δ r (suc m) kr q (snd (Known.down δ i true o l r (g , w))))
    chosen-hit nothing      δ i l r m o k            q w = guided-hit (g i) δ i l r m o k q (snd (snd (Unknown.down δ i o l r (g , w))))
    guided-hit false δ i l r m o (_ , kl , _) q w = beside-hit _ _ _ _ _ _ _ (probe ((i , false) ∷ δ) l m kl _) (good-hit ((i , false) ∷ δ) l m kl _ w)
    guided-hit true  δ i l r m o (_ , _ , kr) q w = beside-hit _ _ _ _ _ _ _ (probe ((i , true) ∷ δ) r m kr _) (good-hit ((i , true) ∷ δ) r m kr _ w)

  good-guide : (n : Nat) (o : Part) (os : List Part) → Good (Part.before o) (Part.below o) → Found (hunt (suc n) (o ∷ os))
  good-guide n o@(part δ T p k q) os w = by (probe δ T p k q) (good-hit δ T p k q w)
    where
    by : (x : Probe (There o) (ways T)) → Hit x → Found (next n o os x)
    by (hit _)          _ = tt
    by (passed _ _ _ _) ()

  ------------------------------------------------------------------------
  -- 6. If few keys are open from the start, one probe decides everything.

  private
    is-less : (m : Nat) (r : Nat) → suc m ≤ r → (m < r) ≡ true
    is-less zero    (suc r) h = refl
    is-less (suc m) (suc r) h = is-less m r h

  Ends-it : {n : Nat} → Probe X n → Set
  Ends-it (hit _)                = ⊤
  Ends-it (passed [] _ _ _)      = ⊤
  Ends-it (passed (_ ∷ _) _ _ _) = ⊥

  few-enough : (n : Nat) (o : Part) → Part.open-n o ≤ r → Knows (hunt (suc n) (o ∷ []))
  few-enough n o@(part δ T p k q) h = by (probe δ T p k q) (ends p q h)
    where
    in-one : (d : Decided (Path-for δ T js)) → Ends-it (settled (ways T) (one-way T) d)
    in-one (inl _) = tt
    in-one (inr _) = tt
    ends : (p : Nat) (q : price js δ ≡ p) → p ≤ r → Ends-it (probe δ T p k q)
    ends zero    q h = tt
    ends (suc m) q h = subst (λ few → Ends-it (walk few δ T m k q)) (sym (is-less m r h)) (in-one (at-once δ T m k q))
    by : (x : Probe (There o) (ways T)) → Ends-it x → Knows (next n o [] x)
    by (hit _)                _ = tt
    by (passed [] _ _ _)      _ = tt
    by (passed (_ ∷ _) _ _ _) ()
