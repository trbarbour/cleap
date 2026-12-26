{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA23H, the theorems. For a request that covers the tree, a page is what `take` and
-- `drop` give from the actual list, for all offsets and lengths, and what CA21G's selection
-- gives one position at a time.
module CA23H.Exact where

open import Kics.Base
open import Agda.Builtin.Nat using (_-_ ; _<_)
open import Kics.Bag using (sym ; trans ; cong ; subst)
open import Kics.Runtime using (ID ; Tree ; Decisions ; ret ; fail ; choice ; decided ; sameID)
open import CA14C.Program using (Keys ; Bits ; map ; Var)
open import CA14C.Order using (each-++)
open import CA14C.Project using (size)
open import CA18D.Word using (need ; length ; known ; shut ; shut-more ; open-keys ; open-keysC ; open-keys-cong ; key-at ; sameID-self ; sameID-sound)
open import CA18D.Order using (walk ; walkC)
open import CA19B.Table using (completions)
open import CA20C.Ends using (End ; Kind ; won ; lost ; halted ; ends ; endsC ; step)
open import CA20C.Assign using (Named ; assigned ; fate)
open import CA20C.Partition using (Covers ; CoversC)
open import CA20C.Order using (by-path)
open import CA21G.Position using (onto ; two^ ; block ; selected)
open import CA21G.Exact using (_!_ ; as-walk ; walk-size ; all-places ; its-rows ; places-size ; select-list ; selected-fate)
open import CA23H.Page

private variable
  A B : Set

------------------------------------------------------------------------
-- Lists. `take` and `drop` are the specification.

take : Nat → List A → List A
take zero    xs       = []
take (suc n) []       = []
take (suc n) (x ∷ xs) = x ∷ take n xs

drop : Nat → List A → List A
drop zero    xs       = xs
drop (suc n) []       = []
drop (suc n) (_ ∷ xs) = drop n xs

private
  two : {xs xs′ ys ys′ : List A} → xs ≡ xs′ → ys ≡ ys′ → xs ++ ys ≡ xs′ ++ ys′
  two refl refl = refl

  nil : (xs : List A) → xs ++ [] ≡ xs
  nil []       = refl
  nil (x ∷ xs) = cong (x ∷_) (nil xs)

  map-++ : (g : A → B) (xs ys : List A) → map g (xs ++ ys) ≡ map g xs ++ map g ys
  map-++ g []       ys = refl
  map-++ g (x ∷ xs) ys = cong (g x ∷_) (map-++ g xs ys)

  map-map : {C : Set} (g : B → C) (h : A → B) (xs : List A) → map g (map h xs) ≡ map (λ x → g (h x)) xs
  map-map g h []       = refl
  map-map g h (x ∷ xs) = cong (g (h x) ∷_) (map-map g h xs)

  size-map : (g : A → B) (xs : List A) → size (map g xs) ≡ size xs
  size-map g []       = refl
  size-map g (_ ∷ xs) = cong suc (size-map g xs)

  take-nil : (n : Nat) → take {A} n [] ≡ []
  take-nil zero    = refl
  take-nil (suc n) = refl

  drop-nil : (n : Nat) → drop {A} n [] ≡ []
  drop-nil zero    = refl
  drop-nil (suc n) = refl

  take-map : (g : A → B) (n : Nat) (xs : List A) → take n (map g xs) ≡ map g (take n xs)
  take-map g zero    xs       = refl
  take-map g (suc n) []       = refl
  take-map g (suc n) (x ∷ xs) = cong (g x ∷_) (take-map g n xs)

  drop-map : (g : A → B) (o : Nat) (xs : List A) → drop o (map g xs) ≡ map g (drop o xs)
  drop-map g zero    xs       = refl
  drop-map g (suc o) []       = refl
  drop-map g (suc o) (x ∷ xs) = drop-map g o xs

  window-map : (g : A → B) (n o : Nat) (xs : List A) → take n (drop o (map g xs)) ≡ map g (take n (drop o xs))
  window-map g n o xs = trans (cong (take n) (drop-map g o xs)) (take-map g n (drop o xs))

  take-++ : (n : Nat) (xs ys : List A) → take n (xs ++ ys) ≡ take n xs ++ take (n - size xs) ys
  take-++ zero    []       ys = refl
  take-++ zero    (_ ∷ xs) ys = refl
  take-++ (suc n) []       ys = refl
  take-++ (suc n) (x ∷ xs) ys = cong (x ∷_) (take-++ n xs ys)

  -- The page begins in the first part: the second one gives the rest, from its start.
  begins-left : (n o : Nat) (xs ys : List A) → (o < size xs) ≡ true → take n (drop o (xs ++ ys)) ≡ take n (drop o xs) ++ take (n - (size xs - o)) ys
  begins-left n zero    (x ∷ xs) ys e = take-++ n (x ∷ xs) ys
  begins-left n (suc o) (x ∷ xs) ys e = begins-left n o xs ys e

  -- The page begins after the first part.
  begins-right : (o : Nat) (xs ys : List A) → (o < size xs) ≡ false → drop o (xs ++ ys) ≡ drop (o - size xs) ys
  begins-right zero    []       ys e = refl
  begins-right (suc o) []       ys e = refl
  begins-right (suc o) (x ∷ xs) ys e = begins-right o xs ys e

  or-else : (b : Bool) → (b ≡ true) ⊎ (b ≡ false)
  or-else true  = inl refl
  or-else false = inr refl

------------------------------------------------------------------------
-- 1. The sizes. A drawn key that was asked for and open takes one from CA18D's `need`.

halves-step : (k : Nat) → halves (suc k) ≡ two^ k ∷ halves k
halves-step zero    = refl
halves-step (suc k) = trans (cong grown (halves-step k)) (cong (two^ (suc k) ∷_) (sym (halves-step k)))

private
  true≢false : true ≡ false → ⊥
  true≢false ()

  sameID-sym : (i j : ID) → sameID i j ≡ false → sameID j i ≡ false
  sameID-sym i j e = go (or-else (sameID j i))
    where
    go : (sameID j i ≡ true) ⊎ (sameID j i ≡ false) → sameID j i ≡ false
    go (inl h) = ⊥-elim (true≢false (trans (sym (sameID-self i)) (trans (cong (sameID i) (sym (sameID-sound j i h))) e)))
    go (inr h) = h

  swap : (p q s : Bool) → (p || (q || s)) ≡ (q || (p || s))
  swap true  true  s = refl
  swap true  false s = refl
  swap false true  s = refl
  swap false false s = refl

  one-fewer : (n : Nat) (s : ID → Bool) (ks : Keys n) (i : ID) → Named n ks i → s i ≡ false
            → length (open-keys n s ks) ≡ suc (length (open-keys n (λ j → sameID j i || s j) ks))
  one-fewer (suc n) s (k , ks) i (x , h) o = go (sameID k i) (s k) refl refl x h
    where
    t : ID → Bool
    t j = sameID j i || s j
    Goal : Bool → Bool → Set
    Goal a b = length (open-keysC b n s k ks) ≡ suc (length (open-keysC (a || b) n t k ks))
    go : (a b : Bool) → sameID k i ≡ a → s k ≡ b → (x : Var (suc n)) → key-at (suc n) (k , ks) x ≡ i → length (open-keysC (s k) n s k ks) ≡ suc (length (open-keysC (sameID k i || s k) n t k ks))
    go a b p q x h = subst₂ (split a b p q x h)
      where
      subst₂ : Goal a b → length (open-keysC (s k) n s k ks) ≡ suc (length (open-keysC (sameID k i || s k) n t k ks))
      subst₂ g = trans (cong (λ b → length (open-keysC b n s k ks)) q) (trans g (cong (λ c → suc (length (open-keysC c n t k ks))) (sym (trans (cong (_|| s k) p) (cong (a ||_) q)))))
      split : (a b : Bool) → sameID k i ≡ a → s k ≡ b → (x : Var (suc n)) → key-at (suc n) (k , ks) x ≡ i → Goal a b
      split true  true  p q x       h = ⊥-elim (true≢false (trans (sym q) (trans (cong s (sameID-sound k i p)) o)))
      split true  false p q x       h = cong (λ j → suc (length (open-keys n (λ m → sameID m j || s m) ks))) (sameID-sound k i p)
      split false b     p q (inl _) h = ⊥-elim (true≢false (trans (sym (sameID-self i)) (trans (cong (λ j → sameID j i) (sym h)) p)))
      split false true  p q (inr x) h = one-fewer n s ks i (x , h) o
      split false false p q (inr x) h = cong suc (trans
        (one-fewer n (λ j → sameID j k || s j) ks i (x , h) (trans (cong (_|| s i) (sameID-sym k i p)) o))
        (cong (λ xs → suc (length xs)) (open-keys-cong n _ _ (λ j → swap (sameID j i) (sameID j k) (s j)) ks)))

-- A draw of the tree
drawn : (m : Nat) (ws : Keys m) (δ : Decisions) (i : ID) (b : Bool) → Named m ws i → decided i δ ≡ nothing → need m δ ws ≡ suc (need m ((i , b) ∷ δ) ws)
drawn m ws δ i b n u = trans (one-fewer m (shut δ) ws i n (cong known u)) (cong (λ xs → suc (length xs)) (open-keys-cong m _ _ (λ j → sym (shut-more i b δ j)) ws))

-- An open key of a row
stepped : (m : Nat) (δ : Decisions) (i : ID) (is : Keys m) (b : Bool) → decided i δ ≡ nothing → need (suc m) δ (i , is) ≡ suc (need m ((i , b) ∷ δ) is)
stepped m δ i is b u = trans (cong (λ c → length (open-keysC (known c) m (shut δ) i is)) u) (cong (λ xs → suc (length xs)) (open-keys-cong m _ _ (λ j → sym (shut-more i b δ j)) is))

private
  -- Both sides have the same size, and the list of the sizes says it.
  sizes-at : {n : Nat} (k k′ : Nat) → n ≡ suc k → n ≡ suc k′ → (halves n ≡ two^ k ∷ halves k) × (halves k ≡ halves k′)
  sizes-at k k′ refl q = halves-step k , cong halves (cong pred q)
    where
    pred : Nat → Nat
    pred zero    = zero
    pred (suc n) = n

------------------------------------------------------------------------
-- 2. Within one path

rows-exact : (len m : Nat) (δ : Decisions) (ws : Keys m) (off : Nat) → rows len m δ ws (halves (need m δ ws)) off ≡ take len (drop off (walk m δ ws))
rows-exact zero      m       δ ws       off       = refl
rows-exact (suc len) zero    δ _        zero      = cong (tt ∷_) (sym (take-nil len))
rows-exact (suc len) zero    δ _        (suc off) = sym (cong (take (suc len)) (drop-nil off))
rows-exact (suc len) (suc m) δ (i , is) off       = go (decided i δ) refl
  where
  n = suc len
  on : Bool → Bits m → Bits (suc m)
  on b = b ,_
  go : (c : Maybe Bool) → decided i δ ≡ c → rowsC c n m δ i is (halves (need (suc m) δ (i , is))) off ≡ take n (drop off (walkC c m δ i is))
  go (just b) u = trans (cong (map (on b)) (trans (cong (λ k → rows n m δ is (halves k) off) (cong (λ c → length (open-keysC (known c) m (shut δ) i is)) u)) (rows-exact n m δ is off))) (sym (window-map (on b) n off (walk m δ is)))
  go nothing  u = trans (cong (λ ss → rowsC nothing n m δ i is ss off) (fst sizes)) (by (off < s) refl)
    where
    at-false at-true : Bits m → Bits (suc m)
    at-false = false ,_
    at-true  = true ,_
    s = block m ((i , false) ∷ δ) is
    F = walk m ((i , false) ∷ δ) is
    T = walk m ((i , true) ∷ δ) is
    ss = halves (need m ((i , false) ∷ δ) is)
    sizes = sizes-at (need m ((i , false) ∷ δ) is) (need m ((i , true) ∷ δ) is) (stepped m δ i is false u) (stepped m δ i is true u)
    sF : size (map at-false F) ≡ s
    sF = trans (size-map at-false F) (walk-size m _ is)
    right : (k o : Nat) → map at-true (rows k m ((i , true) ∷ δ) is ss o) ≡ take k (drop o (map at-true T))
    right k o = trans (cong (map at-true) (trans (cong (λ ss → rows k m _ is ss o) (snd sizes)) (rows-exact k m _ is o))) (sym (window-map at-true k o T))
    by : (b : Bool) → (off < s) ≡ b → rows-in b n m δ i is s ss off ≡ take n (drop off (map at-false F ++ map at-true T))
    by true  e = trans (two (trans (cong (map at-false) (rows-exact n m _ is off)) (sym (window-map at-false n off F))) (trans (right (n - (s - off)) 0) (cong (λ s → take (n - (s - off)) (map at-true T)) (sym sF))))
      (sym (begins-left n off (map at-false F) (map at-true T) (trans (cong (off <_) sF) e)))
    by false e = trans (right n (off - s)) (trans (cong (λ s → take n (drop (off - s) (map at-true T))) (sym sF)) (cong (take n) (sym (begins-right off (map at-false F) (map at-true T) (trans (cong (off <_) sF) e)))))

------------------------------------------------------------------------
-- 3. The tree

private
  one-end : (len m : Nat) (ws : Keys m) (δ : Decisions) (e : Kind A) (off : Nat) → at-end len m ws δ e (halves (need m δ ws)) off ≡ take len (drop off (all-places m ws δ (([] , e) ∷ [])))
  one-end len m ws δ e off = trans (cong (map _) (rows-exact len m δ ws off)) (trans (sym (window-map _ len off (walk m δ ws)))
    (cong (λ xs → take len (drop off xs)) (sym (trans (nil _) (cong (map _) (as-walk m ws δ))))))

  places-step : (m : Nat) (ws : Keys m) (δ : Decisions) (i : ID) (b : Bool) (es : List (End A)) → all-places m ws δ (map (step i b) es) ≡ map (onto i b) (all-places m ws ((i , b) ∷ δ) es)
  places-step m ws δ i b []       = refl
  places-step m ws δ i b (e ∷ es) = trans (two (sym (map-map (onto i b) (_, e) (completions m ws ((i , b) ∷ δ) (fst e)))) (places-step m ws δ i b es)) (sym (map-++ (onto i b) (map (_, e) (completions m ws ((i , b) ∷ δ) (fst e))) _))

places-exact : (len m : Nat) (ws : Keys m) (f : Nat) (δ : Decisions) (t : Tree A) → Covers m ws δ t → (off : Nat)
             → places len m ws f δ t (halves (need m δ ws)) off ≡ take len (drop off (all-places m ws δ (ends f δ t)))
places-exact zero      m ws f δ t              h off = refl
places-exact (suc len) m ws f δ (ret v)        h off = one-end (suc len) m ws δ (won v) off
places-exact (suc len) m ws f δ fail           h off = one-end (suc len) m ws δ lost off
places-exact {A} (suc len) m ws f δ (choice i l r) h off = go (decided i δ) refl f h
  where
  n = suc len
  go : (c : Maybe Bool) → decided i δ ≡ c → (f : Nat) → CoversC c m ws δ i l r → placesC c n m ws f δ i l r (halves (need m δ ws)) off ≡ take n (drop off (all-places m ws δ (endsC c f δ i l r)))
  go (just false) u f       h           = places-exact n m ws f δ l h off
  go (just true)  u f       h           = places-exact n m ws f δ r h off
  go nothing      u zero    h           = one-end n m ws δ halted off
  go nothing      u (suc f) (q , g , h) = trans (cong (λ ss → placesC nothing n m ws (suc f) δ i l r ss off) (fst sizes)) (trans (by (off < s) refl) (cong (λ xs → take n (drop off xs)) (sym at-split)))
    where
    s = block m ((i , false) ∷ δ) ws
    F = all-places m ws ((i , false) ∷ δ) (ends f ((i , false) ∷ δ) l)
    T = all-places m ws ((i , true) ∷ δ) (ends f ((i , true) ∷ δ) r)
    ss = halves (need m ((i , false) ∷ δ) ws)
    sizes = sizes-at (need m ((i , false) ∷ δ) ws) (need m ((i , true) ∷ δ) ws) (drawn m ws δ i false q u) (drawn m ws δ i true q u)
    at-split : all-places m ws δ (endsC nothing (suc f) δ i l r) ≡ map (onto i false) F ++ map (onto i true) T
    at-split = trans (each-++ _ (map (step i false) (ends f _ l)) _) (two (places-step m ws δ i false (ends f _ l)) (places-step m ws δ i true (ends f _ r)))
    sF : size (map (onto i false) F) ≡ s
    sF = trans (size-map _ F) (places-size m ws f _ l g)
    right : (k o : Nat) → map (onto i true) (places k m ws f ((i , true) ∷ δ) r ss o) ≡ take k (drop o (map (onto i true) T))
    right k o = trans (cong (map _) (trans (cong (λ ss → places k m ws f _ r ss o) (snd sizes)) (places-exact k m ws f _ r h o))) (sym (window-map _ k o T))
    by : (b : Bool) → (off < s) ≡ b → places-in b n m ws f δ i l r s ss off ≡ take n (drop off (map (onto i false) F ++ map (onto i true) T))
    by true  e = trans (two (trans (cong (map _) (places-exact n m ws f _ l g off)) (sym (window-map _ n off F))) (trans (right (n - (s - off)) 0) (cong (λ s → take (n - (s - off)) (map (onto i true) T)) (sym sF))))
      (sym (begins-left n off (map _ F) (map _ T) (trans (cong (off <_) sF) e)))
    by false e = trans (right n (off - s)) (trans (cong (λ s → take n (drop (off - s) (map (onto i true) T))) (sym sF)) (cong (take n) (sym (begins-right off (map _ F) (map _ T) (trans (cong (off <_) sF) e)))))

------------------------------------------------------------------------
-- 4. What a caller has

-- One position after the other, until one is refused
one-by-one  : (Nat → Maybe B) → (off len : Nat) → List B
one-by-oneC : Maybe B → (Nat → Maybe B) → (off len : Nat) → List B
one-by-one g off zero      = []
one-by-one g off (suc len) = one-by-oneC (g off) g off len
one-by-oneC (just x) g off len = x ∷ one-by-one g (suc off) len
one-by-oneC nothing  g off len = []

private
  same-reads : (g h : Nat → Maybe B) → ((k : Nat) → g k ≡ h k) → (off len : Nat) → one-by-one g off len ≡ one-by-one h off len
  same-reads g h e off zero      = refl
  same-reads g h e off (suc len) with g off | h off | e off
  ... | just x  | just y  | q = next (the q) (same-reads g h e (suc off) len)
    where
    the : just x ≡ just y → x ≡ y
    the q = cong (λ { (just z) → z ; nothing → x }) q
    next : {xs ys : List _} → x ≡ y → xs ≡ ys → x ∷ xs ≡ y ∷ ys
    next refl refl = refl
  ... | nothing | nothing | q = refl
  ... | just _  | nothing | ()
  ... | nothing | just _  | ()

  shifted : (x : B) (xs : List B) (off len : Nat) → one-by-one ((x ∷ xs) !_) (suc off) len ≡ one-by-one (xs !_) off len
  shifted x xs off zero      = refl
  shifted x xs off (suc len) with xs ! off
  ... | just y  = cong (y ∷_) (shifted x xs (suc off) len)
  ... | nothing = refl

  reads : (xs : List B) (off len : Nat) → one-by-one (xs !_) off len ≡ take len (drop off xs)
  reads xs       off       zero      = refl
  reads []       zero      (suc len) = refl
  reads []       (suc off) (suc len) = refl
  reads (x ∷ xs) zero      (suc len) = cong (x ∷_) (trans (shifted x xs 0 len) (reads xs 0 len))
  reads (x ∷ xs) (suc off) (suc len) = trans (shifted x xs off (suc len)) (reads xs off (suc len))

  read-from : (g : Nat → Maybe B) (off len : Nat) {x : B} → x ∈ one-by-one g off len → Σ Nat λ k → g k ≡ just x
  read-from {B} g off (suc len) {x} q = go (g off) refl q
    where
    go : (r : Maybe B) → g off ≡ r → x ∈ one-by-oneC r g off len → Σ Nat λ k → g k ≡ just x
    go (just y) e (inl p) = off , trans e (cong just p)
    go (just y) e (inr p) = read-from g (suc off) len p
    go nothing  e ()

  take-+ : (a b : Nat) (xs : List A) → take (a + b) xs ≡ take a xs ++ take b (drop a xs)
  take-+ zero    b xs       = refl
  take-+ (suc a) b []       = sym (take-nil b)
  take-+ (suc a) b (x ∷ xs) = cong (x ∷_) (take-+ a b xs)

  drop-+ : (a b : Nat) (xs : List A) → drop (a + b) xs ≡ drop b (drop a xs)
  drop-+ zero    b xs       = refl
  drop-+ (suc a) b []       = sym (drop-nil b)
  drop-+ (suc a) b (x ∷ xs) = drop-+ a b xs

  take-all : (xs : List A) → take (size xs) xs ≡ xs
  take-all []       = refl
  take-all (x ∷ xs) = cong (x ∷_) (take-all xs)

module _ (m : Nat) (ws : Keys m) (f : Nat) (δ : Decisions) (t : Tree A) (h : Covers m ws δ t) where

  private
    PS = all-places m ws δ (ends f δ t)

  -- The page of the list with routes and fates
  page-places : (off len : Nat) → page m ws f δ t off len ≡ take len (drop off PS)
  page-places off len = places-exact len m ws f δ t h off

  -- Its rows: the page of CA20C's own table
  page-rows : (off len : Nat) → map fst (page m ws f δ t off len) ≡ take len (drop off (by-path m ws δ (ends f δ t)))
  page-rows off len = trans (cong (map fst) (page-places off len)) (trans (sym (window-map fst len off PS)) (cong (λ xs → take len (drop off xs)) (its-rows m ws δ (ends f δ t))))

  -- Row, route and fate are those of repeated selection.
  page-selects : (off len : Nat) → page m ws f δ t off len ≡ one-by-one (selected m ws f δ t) off len
  page-selects off len = trans (page-places off len) (trans (sym (reads PS off len)) (sym (same-reads _ _ (select-list m ws f δ t h) off len)))

  -- Each row stands with its own route and fate.
  page-fates : (off len : Nat) (ρ : Bits m) (e : End A) → (ρ , e) ∈ page m ws f δ t off len → e ≡ fate (assigned m ws δ ρ) f δ t
  page-fates off len ρ e q = let k , s = read-from _ off len (subst ((ρ , e) ∈_) (page-selects off len) q) in selected-fate m ws f δ t h k ρ e s

  -- Two pages, one after the other, are one page: nothing is lost or repeated between them.
  pages-join : (off a b : Nat) → page m ws f δ t off (a + b) ≡ page m ws f δ t off a ++ page m ws f δ t (off + a) b
  pages-join off a b = trans (page-places off (a + b)) (trans (take-+ a b (drop off PS))
    (sym (two (page-places off a) (trans (page-places (off + a) b) (cong (take b) (drop-+ off a PS))))))

  -- The page of all positions is the list.
  page-all : page m ws f δ t 0 (block m δ ws) ≡ PS
  page-all = trans (page-places 0 _) (trans (cong (λ n → take n PS) (sym (places-size m ws f δ t h))) (take-all PS))
