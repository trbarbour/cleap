{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA29T, the bill and ordinary search. Fuel for the bill is always enough: whatever keys
-- the draws have in common and wherever a guard stops. If all keys are different, it is needed
-- exactly if a path that pays all of each draw gets through to the last draw with something to
-- pay. Without a guard one does, so there the bill is exact.
module CA29T.Exact where

open import Kics.Base
open import Kics.Bag using (sym; trans; cong; subst)
open import Kics.Runtime hiding (run)
open import CA15E.Assignments using (same-key; key-itself)
open import CA18B.Hints using (size)
open import CA22L.Cost using (price)
open import CA27B.Path using (Open)
open import CA28C.Exact using (another-price; charged-is-price; overcharge)
open import CA28C.Hides using (Fresh; Apart; another)
open import CA28C.Price
open import CA29T.Price

private
  ≤-trans : (a b c : Nat) → a ≤ b → b ≤ c → a ≤ c
  ≤-trans zero    b       c       p q = tt
  ≤-trans (suc a) (suc b) (suc c) p q = ≤-trans a b c p q

  both-≤ : (a b c d : Nat) → a ≤ b → c ≤ d → (a + c) ≤ (b + d)
  both-≤ zero    zero    c d p q = q
  both-≤ zero    (suc b) c d p q = ≤-suc c (b + d) (both-≤ zero b c d tt q)
  both-≤ (suc a) (suc b) c d p q = both-≤ a b c d p q

  joined-ends : (p q : Status) → Exhausted p → Exhausted q → Exhausted (both p q)
  joined-ends exhausted exhausted _ _ = tt

------------------------------------------------------------------------
-- 1. One more decision makes no draw dearer, whatever the key is.

cheaper-row : (i : ID) (b : Bool) (δ : Decisions) → Open δ i → (is : List ID) → remaining ((i , b) ∷ δ) is ≤ remaining δ is
cheaper-row i b δ o []       = tt
cheaper-row i b δ o (j ∷ js) = by (sameID j i) refl
  where
  rest = cheaper-row i b δ o js
  by : (c : Bool) → sameID j i ≡ c → remaining ((i , b) ∷ δ) (j ∷ js) ≤ remaining δ (j ∷ js)
  by false e rewrite another j i b δ e with decided j δ
  ... | just false = tt
  ... | just true  = rest
  ... | nothing    = rest
  by true e = at b (this b (sameID j i) refl e) rest
    where
    open-there : decided j δ ≡ nothing
    open-there = trans (cong (λ k → decided k δ) (same-key j i e)) o
    this : (c d : Bool) → sameID j i ≡ d → d ≡ true → decided j ((i , c) ∷ δ) ≡ just c
    this c d f g with sameID j i
    this c d f g    | true  = refl
    this c d refl () | false
    at : (c : Bool) → decided j ((i , c) ∷ δ) ≡ just c → remaining ((i , c) ∷ δ) js ≤ remaining δ js → remaining ((i , c) ∷ δ) (j ∷ js) ≤ remaining δ (j ∷ js)
    at false h r = subst (_≤ remaining δ (j ∷ js)) (sym (ended h)) tt
      where
      ended : decided j ((i , false) ∷ δ) ≡ just false → remaining ((i , false) ∷ δ) (j ∷ js) ≡ 0
      ended h rewrite h = refl
    at true  h r rewrite h | open-there = ≤-suc (remaining ((i , true) ∷ δ) js) (remaining δ js) r

cheaper : (i : ID) (b : Bool) (δ : Decisions) → Open δ i → (rows : Rows) → bill ((i , b) ∷ δ) rows ≤ bill δ rows
cheaper i b δ o []          = tt
cheaper i b δ o (is ∷ rows) = both-≤ (remaining ((i , b) ∷ δ) is) (remaining δ is) (bill ((i , b) ∷ δ) rows) (bill δ rows) (cheaper-row i b δ o is) (cheaper i b δ o rows)

------------------------------------------------------------------------
-- 2. Different keys

fresh-first : (i : ID) (is js : List ID) → Fresh i (is ++ js) → Fresh i is
fresh-first i []       js f       = tt
fresh-first i (_ ∷ is) js (e , f) = e , fresh-first i is js f

fresh-rest : (i : ID) (is js : List ID) → Fresh i (is ++ js) → Fresh i js
fresh-rest i []       js f       = f
fresh-rest i (_ ∷ is) js (_ , f) = fresh-rest i is js f

apart-rest : (is js : List ID) → Apart (is ++ js) → Apart js
apart-rest []       js a       = a
apart-rest (_ ∷ is) js (_ , a) = apart-rest is js a

-- A decision on another key changes no price, and not which paths pay all.
another-bill : (i : ID) (b : Bool) (δ : Decisions) (rows : Rows) → Fresh i (joined rows) → bill ((i , b) ∷ δ) rows ≡ bill δ rows
another-bill i b δ []          f = refl
another-bill i b δ (is ∷ rows) f = trans (cong (_+ bill ((i , b) ∷ δ) rows) (another-price i b δ is (fresh-first i is (joined rows) f)))
  (cong (remaining δ is +_) (another-bill i b δ rows (fresh-rest i is (joined rows) f)))

-- The values that a draw has at the end of a path that pays all of it. There may be two: the
-- last open key offers a value, and the path that goes on there is no longer.
Full  : Decisions → List ID → Nat → Set
FullC : Maybe Bool → Decisions → List ID → Nat → Set
Full δ []       v = v ≡ 0
Full δ (i ∷ is) v = FullC (decided i δ) δ is v
FullC (just false) δ is v = v ≡ suc (size is)
FullC (just true)  δ is v = Full δ is v
FullC nothing      δ is v = Full δ is v ⊎ ((remaining δ is ≡ 0) × (v ≡ suc (size is)))

farthest-full : (δ : Decisions) (is : List ID) → Full δ is (farthest δ is)
farthest-full δ []       = refl
farthest-full δ (i ∷ is) with decided i δ
... | just false = refl
... | just true  = farthest-full δ is
... | nothing    = inl (farthest-full δ is)

full-to   : (i : ID) (b : Bool) (δ : Decisions) (is : List ID) (v : Nat) → Fresh i is → Full δ is v → Full ((i , b) ∷ δ) is v
full-back : (i : ID) (b : Bool) (δ : Decisions) (is : List ID) (v : Nat) → Fresh i is → Full ((i , b) ∷ δ) is v → Full δ is v
full-to i b δ []       v f       h = h
full-to i b δ (j ∷ js) v (f , g) h rewrite another j i b δ f = by (decided j δ) h
  where
  by : (d : Maybe Bool) → FullC d δ js v → FullC d ((i , b) ∷ δ) js v
  by (just false) h             = h
  by (just true)  h             = full-to i b δ js v g h
  by nothing      (inl h)       = inl (full-to i b δ js v g h)
  by nothing      (inr (z , e)) = inr (trans (another-price i b δ js g) z , e)
full-back i b δ []       v f       h = h
full-back i b δ (j ∷ js) v (f , g) h rewrite another j i b δ f = by (decided j δ) h
  where
  by : (d : Maybe Bool) → FullC d ((i , b) ∷ δ) js v → FullC d δ js v
  by (just false) h             = h
  by (just true)  h             = full-back i b δ js v g h
  by nothing      (inl h)       = inl (full-back i b δ js v g h)
  by nothing      (inr (z , e)) = inr (trans (sym (another-price i b δ js g)) z , e)

------------------------------------------------------------------------
-- 3. Ordinary search

module _ {A : Set} (go : List Nat → Bool) (end : List Nat → A) where

  private
    T : List ID → Rows → List Nat → Tree A
    T is rows vs = rungs is >>=ᵀ next go end rows vs

  -- Fuel for the bill is enough. Nothing is supposed about the keys or the guard.
  enough     : (m : Nat) (δ : Decisions) (rows : Rows) (vs : List Nat) → bill δ rows ≤ m → Exhausted (status (search m δ (drawn go end rows vs)))
  enough-row : (m : Nat) (δ : Decisions) (is : List ID) (rows : Rows) (vs : List Nat) → (remaining δ is + bill δ rows) ≤ m → Exhausted (status (search m δ (T is rows vs)))
  enough-on  : (m : Nat) (δ : Decisions) (rows : Rows) (vs : List Nat) (v : Nat) → bill δ rows ≤ m → Exhausted (status (search m δ (next go end rows vs v)))
  enough m δ []          vs p = tt
  enough m δ (is ∷ rows) vs p = enough-row m δ is rows vs p
  enough-on m δ rows vs v p with go (v ∷ vs)
  ... | true  = enough m δ rows (v ∷ vs) p
  ... | false = tt
  enough-row m δ []       rows vs p = enough-on m δ rows vs 0 p
  enough-row m δ (i ∷ is) rows vs p = by (decided i δ) refl m p
    where
    by : (d : Maybe Bool) → decided i δ ≡ d → (m : Nat) → (remaining δ (i ∷ is) + bill δ rows) ≤ m → Exhausted (status (searchC d m δ i (next go end rows vs (suc (size is))) (T is rows vs)))
    by (just false) e m       p rewrite e = enough-on m δ rows vs (suc (size is)) p
    by (just true)  e m       p rewrite e = enough-row m δ is rows vs p
    by nothing      e zero    p rewrite e = ⊥-elim p
    by nothing      e (suc m) p rewrite e = joined-ends _ _
      (enough-on m ((i , false) ∷ δ) rows vs (suc (size is)) (≤-trans (bill ((i , false) ∷ δ) rows) (bill δ rows) m (cheaper i false δ e rows) (≤-trans (bill δ rows) (remaining δ is + bill δ rows) m (after (remaining δ is)) p)))
      (enough-row m ((i , true) ∷ δ) is rows vs (≤-trans (remaining ((i , true) ∷ δ) is + bill ((i , true) ∷ δ) rows) (remaining δ is + bill δ rows) m
        (both-≤ (remaining ((i , true) ∷ δ) is) (remaining δ is) (bill ((i , true) ∷ δ) rows) (bill δ rows) (cheaper-row i true δ e is) (cheaper i true δ e rows)) p))
      where
      after : (a : Nat) → bill δ rows ≤ (a + bill δ rows)
      after zero    = ≤-refl (bill δ rows)
      after (suc a) = ≤-suc (bill δ rows) (a + bill δ rows) (after a)

  -- A path that pays all of each draw comes to the last draw with something to pay.
  Reaches  : Decisions → Rows → List Nat → Set
  Reaches′ : Decisions → List ID → Rows → List Nat → Set
  Reaches δ []          vs = ⊤
  Reaches δ (is ∷ rows) vs = Reaches′ δ is rows vs
  Reaches′ δ is rows vs = Σ Nat λ v → Full δ is v × ((bill δ rows ≡ 0) ⊎ ((go (v ∷ vs) ≡ true) × Reaches δ rows (v ∷ vs)))

  -- A decision on another key makes no difference.
  Same-reach : Decisions → Decisions → Rows → Set
  Same-reach δ γ rows = (vs : List Nat) → Reaches δ rows vs → Reaches γ rows vs

  private
    moved : (δ γ : Decisions) (is : List ID) (rows : Rows) → ((v : Nat) → Full δ is v → Full γ is v) → bill δ rows ≡ bill γ rows → Same-reach δ γ rows
          → (vs : List Nat) → Reaches′ δ is rows vs → Reaches′ γ is rows vs
    moved δ γ is rows f p r vs (v , h , inl z)       = v , f v h , inl (trans (sym p) z)
    moved δ γ is rows f p r vs (v , h , inr (g , k)) = v , f v h , inr (g , r (v ∷ vs) k)

    to-new : (i : ID) (b : Bool) (δ : Decisions) (rows : Rows) → Fresh i (joined rows) → Same-reach δ ((i , b) ∷ δ) rows × Same-reach ((i , b) ∷ δ) δ rows
    to-new i b δ []          f = (λ vs _ → tt) , λ vs _ → tt
    to-new i b δ (is ∷ rows) f =
      moved δ γ is rows (λ v → full-to i b δ is v fi) (sym (another-bill i b δ rows fr)) (fst (to-new i b δ rows fr)) ,
      moved γ δ is rows (λ v → full-back i b δ is v fi) (another-bill i b δ rows fr) (snd (to-new i b δ rows fr))
      where
      γ  = (i , b) ∷ δ
      fi = fresh-first i is (joined rows) f
      fr = fresh-rest i is (joined rows) f

    after-row : (a b : Nat) → b ≤ (a + b)
    after-row zero    b = ≤-refl b
    after-row (suc a) b = ≤-suc b (a + b) (after-row a b)

  module _ (δ : Decisions) (i : ID) (b : Bool) (is : List ID) (rows : Rows) (f : Fresh i (is ++ joined rows)) where

    private
      γ  = (i , b) ∷ δ
      fr = fresh-rest i is (joined rows) f
      fi = fresh-first i is (joined rows) f

    same-sum : remaining γ is + bill γ rows ≡ remaining δ is + bill δ rows
    same-sum = trans (cong (_+ bill γ rows) (another-price i b δ is fi)) (cong (remaining δ is +_) (another-bill i b δ rows fr))

    reach-to : (vs : List Nat) → Reaches′ δ is rows vs → Reaches′ γ is rows vs
    reach-to = moved δ γ is rows (λ v → full-to i b δ is v fi) (sym (another-bill i b δ rows fr)) (fst (to-new i b δ rows fr))
    reach-back : (vs : List Nat) → Reaches′ γ is rows vs → Reaches′ δ is rows vs
    reach-back = moved γ δ is rows (λ v → full-back i b δ is v fi) (another-bill i b δ rows fr) (snd (to-new i b δ rows fr))

  -- Then a search that ends has had fuel for the bill.
  Behind : Decisions → Rows → List Nat → Nat → Set
  Behind δ rows vs v = (bill δ rows ≡ 0) ⊎ ((go (v ∷ vs) ≡ true) × Reaches δ rows (v ∷ vs))

  needed     : (m : Nat) (δ : Decisions) (rows : Rows) (vs : List Nat) → Apart (joined rows) → Reaches δ rows vs → Exhausted (status (search m δ (drawn go end rows vs))) → bill δ rows ≤ m
  needed-row : (m : Nat) (δ : Decisions) (is : List ID) (rows : Rows) (vs : List Nat) → Apart (is ++ joined rows) → Reaches′ δ is rows vs
             → Exhausted (status (search m δ (T is rows vs))) → (remaining δ is + bill δ rows) ≤ m
  needed-on  : (m : Nat) (δ : Decisions) (rows : Rows) (vs : List Nat) (v : Nat) → Apart (joined rows) → Behind δ rows vs v → Exhausted (status (search m δ (next go end rows vs v))) → bill δ rows ≤ m
  needed m δ []          vs a h x = tt
  needed m δ (is ∷ rows) vs a h x = needed-row m δ is rows vs a h x
  needed-on m δ rows vs v a (inl z)       x = subst (_≤ m) (sym z) tt
  needed-on m δ rows vs v a (inr (g , h)) x rewrite g = needed m δ rows (v ∷ vs) a h x
  needed-row m δ []       rows vs a       (v , refl , h) x = needed-on m δ rows vs 0 a h x
  needed-row m δ (i ∷ is) rows vs (f , a) (v , p , h)    x = by (decided i δ) refl m p x
    where
    left-end = suc (size is)
    by : (d : Maybe Bool) → decided i δ ≡ d → (m : Nat) → FullC d δ is v → Exhausted (status (searchC d m δ i (next go end rows vs left-end) (T is rows vs))) → (remaining δ (i ∷ is) + bill δ rows) ≤ m
    by (just false) e m       refl x rewrite e = needed-on m δ rows vs left-end (apart-rest is (joined rows) a) h x
    by (just true)  e m       p    x rewrite e = needed-row m δ is rows vs a (v , p , h) x
    by nothing      e zero    p    ()
    by nothing      e (suc m) (inl p) x rewrite e = subst (_≤ m) (same-sum δ i true is rows f)
      (needed-row m ((i , true) ∷ δ) is rows vs a (reach-to δ i true is rows f vs (v , p , h)) (snd (both-exhausted _ _ x)))
    by nothing      e (suc m) (inr (z , refl)) x rewrite e | z = subst (_≤ m) (another-bill i false δ rows fr)
      (needed-on m γ rows vs left-end (apart-rest is (joined rows) a) (there h) (fst (both-exhausted _ _ x)))
      where
      γ  = (i , false) ∷ δ
      fr = fresh-rest i is (joined rows) f
      there : Behind δ rows vs left-end → Behind γ rows vs left-end
      there (inl z)       = inl (trans (another-bill i false δ rows fr) z)
      there (inr (g , k)) = inr (g , fst (to-new i false δ rows fr) (left-end ∷ vs) k)

  -- And if no such path gets through, one unit less is enough.
  saved     : (m : Nat) (δ : Decisions) (rows : Rows) (vs : List Nat) → Apart (joined rows) → bill δ rows ≡ suc m → Exhausted (status (search m δ (drawn go end rows vs))) ⊎ Reaches δ rows vs
  saved-row : (m : Nat) (δ : Decisions) (is : List ID) (rows : Rows) (vs : List Nat) → Apart (is ++ joined rows) → remaining δ is + bill δ rows ≡ suc m
            → Exhausted (status (search m δ (T is rows vs))) ⊎ Reaches′ δ is rows vs
  saved-on  : (m : Nat) (δ : Decisions) (rows : Rows) (vs : List Nat) (v : Nat) → Apart (joined rows) → bill δ rows ≡ suc m → Exhausted (status (search m δ (next go end rows vs v))) ⊎ Behind δ rows vs v
  saved m δ []          vs a ()
  saved m δ (is ∷ rows) vs a p = saved-row m δ is rows vs a p
  saved-on m δ rows vs v a p with go (v ∷ vs)
  ... | false = inl tt
  ... | true  = by (saved m δ rows (v ∷ vs) a p)
    where
    by : Exhausted (status (search m δ (drawn go end rows (v ∷ vs)))) ⊎ Reaches δ rows (v ∷ vs) → Exhausted (status (search m δ (drawn go end rows (v ∷ vs)))) ⊎ ((bill δ rows ≡ 0) ⊎ ((true ≡ true) × Reaches δ rows (v ∷ vs)))
    by (inl x) = inl x
    by (inr r) = inr (inr (refl , r))
  saved-row m δ []       rows vs a       p = by (saved-on m δ rows vs 0 a p)
    where
    by : Exhausted (status (search m δ (next go end rows vs 0))) ⊎ Behind δ rows vs 0 → Exhausted (status (search m δ (next go end rows vs 0))) ⊎ Reaches′ δ [] rows vs
    by (inl x) = inl x
    by (inr h) = inr (0 , refl , h)
  saved-row m δ (i ∷ is) rows vs (f , a) p = by (decided i δ) refl m p
    where
    left-end = suc (size is)
    L = next go end rows vs left-end
    R = T is rows vs
    fr = fresh-rest i is (joined rows) f
    ar = apart-rest is (joined rows) a
    Result : Maybe Bool → Nat → Set
    Result d m = Exhausted (status (searchC d m δ i L R)) ⊎ (Σ Nat λ v → FullC d δ is v × Behind δ rows vs v)
    by : (d : Maybe Bool) → decided i δ ≡ d → (m : Nat) → remaining δ (i ∷ is) + bill δ rows ≡ suc m → Result d m
    by (just false) e m p rewrite e = at (saved-on m δ rows vs left-end ar p)
      where
      at : Exhausted (status (search m δ L)) ⊎ Behind δ rows vs left-end → Result (just false) m
      at (inl x) = inl x
      at (inr h) = inr (left-end , refl , h)
    by (just true)  e m p rewrite e = saved-row m δ is rows vs a p
    by nothing e zero p rewrite e = let z , h = none (remaining δ is) (bill δ rows) (pred p) in inr (left-end , inr z , h)
      where
      pred : {a b : Nat} → suc a ≡ suc b → a ≡ b
      pred e = cong (λ { zero → zero ; (suc n) → n }) e
      none : (a b : Nat) → a + b ≡ 0 → ((a ≡ 0) × (left-end ≡ left-end)) × ((b ≡ 0) ⊎ ((go (left-end ∷ vs) ≡ true) × Reaches δ rows (left-end ∷ vs)))
      none zero zero e = (refl , refl) , inl refl
      none zero (suc b) ()
      none (suc a) b ()
    by nothing e (suc m) p rewrite e = combine (saved-row m ((i , true) ∷ δ) is rows vs a (trans (same-sum δ i true is rows f) q))
      where
      q : remaining δ is + bill δ rows ≡ suc m
      q = cong (λ { zero → zero ; (suc n) → n }) p
      γ = (i , false) ∷ δ
      back : Behind γ rows vs left-end → Behind δ rows vs left-end
      back (inl z)       = inl (trans (sym (another-bill i false δ rows fr)) z)
      back (inr (g , k)) = inr (g , snd (to-new i false δ rows fr) (left-end ∷ vs) k)
      -- The left side: it has fuel for all that follows, unless this was the last open key.
      left-side : (r : Nat) → remaining δ is ≡ r → Exhausted (status (search m γ L)) ⊎ ((remaining δ is ≡ 0) × Behind δ rows vs left-end)
      left-side zero    z = at (saved-on m γ rows vs left-end ar (trans (another-bill i false δ rows fr) (trans (cong (_+ bill δ rows) (sym z)) q)))
        where
        at : Exhausted (status (search m γ L)) ⊎ Behind γ rows vs left-end → Exhausted (status (search m γ L)) ⊎ ((remaining δ is ≡ 0) × Behind δ rows vs left-end)
        at (inl x) = inl x
        at (inr h) = inr (z , back h)
      left-side (suc r) z = inl (enough-on m γ rows vs left-end (subst (_≤ m) (sym (another-bill i false δ rows fr))
        (subst (bill δ rows ≤_) (cong (λ { zero → zero ; (suc n) → n }) (trans (cong (_+ bill δ rows) (sym z)) q)) (after-row r (bill δ rows)))))
      combine : Exhausted (status (search m ((i , true) ∷ δ) R)) ⊎ Reaches′ ((i , true) ∷ δ) is rows vs → Result nothing (suc m)
      combine (inr r) = let v , h , k = reach-back δ i true is rows f vs r in inr (v , inl h , k)
      combine (inl x) = at (left-side (remaining δ is) refl)
        where
        at : Exhausted (status (search m γ L)) ⊎ ((remaining δ is ≡ 0) × Behind δ rows vs left-end) → Result nothing (suc m)
        at (inl y)       = inl (joined-ends _ _ y x)
        at (inr (z , h)) = inr (left-end , inr (z , refl) , h)

  -- So the bill is the exact price if and only if such a path gets through.
  Exact : Decisions → Rows → List Nat → Set
  Exact δ rows vs = (m : Nat) → Exhausted (status (search m δ (drawn go end rows vs))) → bill δ rows ≤ m

  reaches-exact : (δ : Decisions) (rows : Rows) (vs : List Nat) → Apart (joined rows) → Reaches δ rows vs → Exact δ rows vs
  reaches-exact δ rows vs a h m = needed m δ rows vs a h

  exact-reaches : (δ : Decisions) (rows : Rows) (vs : List Nat) → Apart (joined rows) → Exact δ rows vs → (bill δ rows ≡ 0) ⊎ Reaches δ rows vs
  exact-reaches δ rows vs a x = by (bill δ rows) refl
    where
    not-less : (b : Nat) → suc b ≤ b → ⊥
    not-less (suc b) p = not-less b p
    by : (b : Nat) → bill δ rows ≡ b → (bill δ rows ≡ 0) ⊎ Reaches δ rows vs
    by zero    e = inl e
    by (suc b) e = at (saved b δ rows vs a e)
      where
      at : Exhausted (status (search b δ (drawn go end rows vs))) ⊎ Reaches δ rows vs → (bill δ rows ≡ 0) ⊎ Reaches δ rows vs
      at (inl y) = ⊥-elim (not-less b (subst (_≤ b) e (x b y)))
      at (inr r) = inr r

------------------------------------------------------------------------
-- 4. Every draw finished: the bill is the exact price, so the prices add up.

module _ {A : Set} (end : List Nat → A) where

  never-stopped : (δ : Decisions) (rows : Rows) (vs : List Nat) → Reaches always end δ rows vs
  never-stopped δ []          vs = tt
  never-stopped δ (is ∷ rows) vs = farthest δ is , farthest-full δ is , inr (refl , never-stopped δ rows (farthest δ is ∷ vs))

  exact-bill : (δ : Decisions) (rows : Rows) (vs : List Nat) → Apart (joined rows) → (m : Nat)
             → (Exhausted (status (search m δ (drawn always end rows vs))) → bill δ rows ≤ m) × (bill δ rows ≤ m → Exhausted (status (search m δ (drawn always end rows vs))))
  exact-bill δ rows vs a m = needed always end m δ rows vs a (never-stopped δ rows vs) , enough always end m δ rows vs

------------------------------------------------------------------------
-- 5. The count of open keys, by CA22L, is higher by the hidden ones of all draws.

private
  plus-assoc : (a b c : Nat) → (a + b) + c ≡ a + (b + c)
  plus-assoc zero    b c = refl
  plus-assoc (suc a) b c = cong suc (plus-assoc a b c)
  plus-suc : (a b : Nat) → a + suc b ≡ suc (a + b)
  plus-suc zero    b = refl
  plus-suc (suc a) b = cong suc (plus-suc a b)
  swap : (a b c : Nat) → a + (b + c) ≡ b + (a + c)
  swap zero    b c = refl
  swap (suc a) b c = trans (cong suc (swap a b c)) (sym (plus-suc b (a + c)))

  price-joins : (δ : Decisions) (is js : List ID) → price (is ++ js) δ ≡ charged δ is + price js δ
  price-joins δ []       js = refl
  price-joins δ (i ∷ is) js with decided i δ
  ... | just _  = price-joins δ is js
  ... | nothing = cong suc (price-joins δ is js)

counted-is-price : (δ : Decisions) (rows : Rows) → counted δ rows ≡ price (joined rows) δ
counted-is-price δ []          = refl
counted-is-price δ (is ∷ rows) = trans (cong (charged δ is +_) (counted-is-price δ rows)) (sym (price-joins δ is (joined rows)))

too-high-by : (δ : Decisions) (rows : Rows) → counted δ rows ≡ bill δ rows + unseen δ rows
too-high-by δ []          = refl
too-high-by δ (is ∷ rows) = trans (cong (_+ counted δ rows) (overcharge δ is)) (trans (cong ((remaining δ is + hidden δ is) +_) (too-high-by δ rows)) (regroup (remaining δ is) (hidden δ is) (bill δ rows) (unseen δ rows)))
  where
  regroup : (a b c d : Nat) → (a + b) + (c + d) ≡ (a + c) + (b + d)
  regroup a b c d = trans (plus-assoc a b (c + d)) (trans (cong (a +_) (swap b c d)) (sym (plus-assoc a c (b + d))))
