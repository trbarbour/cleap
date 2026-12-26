{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA24L, the theorems. A slice is a slice of the table in the order of the request, for
-- every request, offset and length. If the request covers the tree, the table is a
-- permutation of all completions in the order of the paths, with routes and ends. The two are
-- the same list exactly if CA21F's condition on the paid splits holds.
module CA24L.Exact where

open import Kics.Base
open import Agda.Builtin.Nat using (_*_ ; _-_ ; _<_)
open import Kics.Bag using (_≅_ ; iso ; to ; from ; to-from ; from-to ; id≅ ; _∘≅_ ; Σ≅ ; ×≅ ; sym ; trans ; cong ; subst)
open import Kics.Runtime using (ID ; Tree ; Decisions ; decided ; sameID)
open import CA14C.Program using (Keys ; Bits ; map)
open import CA14C.Paths using (map-in)
open import CA14C.Project using (size)
open import CA18D.Word using (Consistent ; need ; shut ; length ; open-keys ; open-keysC ; open-keys-cong ; shut-more ; known)
open import CA18D.Order using (walk ; walkC)
open import CA18D.Paths using (fitting-once)
open import CA19B.Table using (completions ; unguarded ; follow)
open import CA20C.Ends using (End ; ends)
open import CA20C.Assign using (assigned ; fate)
open import CA20C.Partition using (Covers ; own)
open import CA20C.Order using (assignments ; by-path ; permutation)
open import CA21F.Paid using (Paid)
open import CA21F.Exact using (sufficient ; necessary)
open import CA21G.Position using (Place ; block ; two^ ; selected ; ranked)
open import CA21G.Exact using (all-places ; its-rows ; as-walk ; walk-size ; has-rank ; rank-select)
open import CA22G.Success using (ladder ; top)
open import CA24L.Slice

private variable
  A B C : Set

------------------------------------------------------------------------
-- Lists

drop : Nat → List A → List A
drop zero    xs       = xs
drop (suc k) []       = []
drop (suc k) (_ ∷ xs) = drop k xs

private
  two : {xs xs′ ys ys′ : List A} → xs ≡ xs′ → ys ≡ ys′ → xs ++ ys ≡ xs′ ++ ys′
  two refl refl = refl

  next : {x y : A} {xs ys : List A} → x ≡ y → xs ≡ ys → x ∷ xs ≡ y ∷ ys
  next refl refl = refl

  size-map : (g : A → B) (xs : List A) → size (map g xs) ≡ size xs
  size-map g []       = refl
  size-map g (_ ∷ xs) = cong suc (size-map g xs)

  map-++ : (g : A → B) (xs ys : List A) → map g (xs ++ ys) ≡ map g xs ++ map g ys
  map-++ g []       ys = refl
  map-++ g (x ∷ xs) ys = cong (g x ∷_) (map-++ g xs ys)

  map-map : (g : B → C) (h : A → B) (xs : List A) → map g (map h xs) ≡ map (λ x → g (h x)) xs
  map-map g h []       = refl
  map-map g h (x ∷ xs) = cong (g (h x) ∷_) (map-map g h xs)

  map-id : (xs : List A) → map (λ x → x) xs ≡ xs
  map-id []       = refl
  map-id (x ∷ xs) = cong (x ∷_) (map-id xs)

  take-map : (g : A → B) (n : Nat) (xs : List A) → take n (map g xs) ≡ map g (take n xs)
  take-map g zero    xs       = refl
  take-map g (suc n) []       = refl
  take-map g (suc n) (x ∷ xs) = cong (g x ∷_) (take-map g n xs)

  drop-map : (g : A → B) (k : Nat) (xs : List A) → drop k (map g xs) ≡ map g (drop k xs)
  drop-map g zero    xs       = refl
  drop-map g (suc k) []       = refl
  drop-map g (suc k) (x ∷ xs) = drop-map g k xs

  drop-left : (xs ys : List A) (k : Nat) → (k < size xs) ≡ true → drop k (xs ++ ys) ≡ drop k xs ++ ys
  drop-left (x ∷ xs) ys zero    e = refl
  drop-left (x ∷ xs) ys (suc k) e = drop-left xs ys k e

  drop-right : (xs ys : List A) (k : Nat) → (k < size xs) ≡ false → drop k (xs ++ ys) ≡ drop (k - size xs) ys
  drop-right []       ys k       e = refl
  drop-right (x ∷ xs) ys (suc k) e = drop-right xs ys k e

  drop-nil : (k : Nat) → drop {A} k [] ≡ []
  drop-nil zero    = refl
  drop-nil (suc k) = refl

  drop-end : (xs : List A) (k : Nat) → (k < size xs) ≡ false → drop k xs ≡ []
  drop-end []       k       e = drop-nil k
  drop-end (x ∷ xs) (suc k) e = drop-end xs k e

  take-nil : (n : Nat) → take {A} n [] ≡ []
  take-nil zero    = refl
  take-nil (suc n) = refl

  take-all : (xs : List A) → take (size xs) xs ≡ xs
  take-all []       = refl
  take-all (x ∷ xs) = cong (x ∷_) (take-all xs)

  -- Two slices, one after the other
  take-drop : (j n k : Nat) (xs : List A) → take n (drop k xs) ++ take j (drop (k + n) xs) ≡ take (n + j) (drop k xs)
  take-drop j zero    k xs       = cong (λ i → take j (drop i xs)) (+-zero k)
    where
    +-zero : (k : Nat) → k + 0 ≡ k
    +-zero zero    = refl
    +-zero (suc k) = cong suc (+-zero k)
  take-drop j (suc n) zero    []       = take-nil j
  take-drop j (suc n) zero    (x ∷ xs) = cong (x ∷_) (take-drop j n zero xs)
  take-drop j (suc n) (suc k) []       = take-nil j
  take-drop j (suc n) (suc k) (x ∷ xs) = take-drop j (suc n) k xs

  -- A member of a slice is a member of the list.
  from-take : (n : Nat) (xs : List A) {x : A} → x ∈ take n xs → x ∈ xs
  from-take (suc n) (y ∷ xs) (inl e) = inl e
  from-take (suc n) (y ∷ xs) (inr i) = inr (from-take n xs i)

  from-drop : (k : Nat) (xs : List A) {x : A} → x ∈ drop k xs → x ∈ xs
  from-drop zero    xs       i = i
  from-drop (suc k) (y ∷ xs) i = inr (from-drop k xs i)

  or-else : (b : Bool) → (b ≡ true) ⊎ (b ≡ false)
  or-else true  = inl refl
  or-else false = inr refl

  listed : {xs ys : List A} {v : A} → xs ≡ ys → v ∈ xs ≅ v ∈ ys
  listed refl = id≅

  back : A ≅ B → B ≅ A
  back h = iso (from h) (to h) (to-from h) (from-to h)

------------------------------------------------------------------------
-- 1. The rows

private
  -- One more decision on an open key at the front takes one power of two.
  lowered : (m : Nat) (δ : Decisions) (i : ID) (b : Bool) (is : Keys m) → length (open-keys m (λ j → sameID j i || shut δ j) is) ≡ need m ((i , b) ∷ δ) is
  lowered m δ i b is = cong length (open-keys-cong m _ _ (λ j → sym (shut-more i b δ j)) is)

  top-block : (n : Nat) → top (ladder n) ≡ two^ n
  top-block zero    = refl
  top-block (suc n) = cong (λ s → s * 2) (top-block n)

  walk-top : (m : Nat) (δ : Decisions) (ws : Keys m) → size (walk m δ ws) ≡ top (ladder (need m δ ws))
  walk-top m δ ws = trans (walk-size m δ ws) (sym (top-block (need m δ ws)))

rows-drop : (m : Nat) (δ : Decisions) (ws : Keys m) (k : Nat) → rows-from m δ ws (ladder (need m δ ws)) k ≡ drop k (walk m δ ws)
rows-drop zero    δ _        zero    = refl
rows-drop zero    δ _        (suc k) = sym (drop-nil k)
rows-drop (suc m) δ (i , is) k       = go (decided i δ)
  where
  go : (c : Maybe Bool) → rows-fromC c m δ i is (ladder (length (open-keysC (known c) m (shut δ) i is))) k ≡ drop k (walkC c m δ i is)
  go (just b) = trans (cong (map (b ,_)) (rows-drop m δ is k)) (sym (drop-map (b ,_) k (walk m δ is)))
  go nothing  = by (or-else (k < s))
    where
    ss = ladder (length (open-keys m (λ j → sameID j i || shut δ j) is))
    s = top ss
    F = map (false ,_) (walk m ((i , false) ∷ δ) is)
    T = walk m ((i , true) ∷ δ) is
    side : (b : Bool) (k : Nat) → rows-from m ((i , b) ∷ δ) is ss k ≡ drop k (walk m ((i , b) ∷ δ) is)
    side b k = trans (cong (λ n → rows-from m ((i , b) ∷ δ) is (ladder n) k) (lowered m δ i b is)) (rows-drop m ((i , b) ∷ δ) is k)
    sF : size F ≡ s
    sF = trans (size-map _ (walk m ((i , false) ∷ δ) is)) (trans (walk-top m _ is) (cong (λ n → top (ladder n)) (sym (lowered m δ i false is))))
    by : ((k < s) ≡ true) ⊎ ((k < s) ≡ false) → rows-in (k < s) m δ i is ss k ≡ drop k (F ++ map (true ,_) T)
    by (inl h) = trans (cong (λ c → rows-in c m δ i is ss k) h) (trans
      (two (trans (cong (map (false ,_)) (side false k)) (sym (drop-map _ k (walk m ((i , false) ∷ δ) is)))) refl)
      (sym (drop-left F (map (true ,_) T) k (trans (cong (k <_) sF) h))))
    by (inr h) = trans (cong (λ c → rows-in c m δ i is ss k) h) (trans
      (trans (cong (map (true ,_)) (side true (k - s))) (sym (drop-map _ (k - s) T)))
      (sym (trans (drop-right F (map (true ,_) T) k (trans (cong (k <_) sF) h)) (cong (λ s → drop (k - s) (map (true ,_) T)) sF))))

------------------------------------------------------------------------
-- 2. The slice is the table's, for every request. Coverage isn't needed.

module _ (m : Nat) (ws : Keys m) (f : Nat) (δ : Decisions) (t : Tree A) where

  private
    TB = table m ws f δ t
    G  = own-place m ws f δ t

  slice-table : (k n : Nat) → slice m ws f δ t k n ≡ take n (drop k TB)
  slice-table k n = trans (cong (λ xs → map G (take n xs)) (trans (rows-drop m δ ws k) (cong (drop k) (sym (as-walk m ws δ)))))
    (sym (trans (cong (take n) (drop-map G k (assignments m ws δ))) (take-map G n (drop k (assignments m ws δ)))))

  table-rows : map fst TB ≡ assignments m ws δ
  table-rows = trans (map-map fst G (assignments m ws δ)) (map-id _)

  table-size : size TB ≡ block m δ ws
  table-size = trans (size-map G (assignments m ws δ)) (trans (cong size (as-walk m ws δ)) (walk-size m δ ws))

  -- Full demand gives the whole table, and nothing comes after it.
  slice-all : slice m ws f δ t 0 (block m δ ws) ≡ TB
  slice-all = trans (slice-table 0 (block m δ ws)) (trans (cong (λ n → take n TB) (sym table-size)) (take-all TB))

  slice-past : (k n : Nat) → (k < block m δ ws) ≡ false → slice m ws f δ t k n ≡ []
  slice-past k n e = trans (slice-table k n) (trans (cong (take n) (drop-end TB k (trans (cong (k <_) table-size) e))) (take-nil n))

  slices-join : (k n j : Nat) → slice m ws f δ t k n ++ slice m ws f δ t (k + n) j ≡ slice m ws f δ t k (n + j)
  slices-join k n j = trans (two (slice-table k n) (slice-table (k + n) j)) (trans (take-drop j n k TB) (sym (slice-table k (n + j))))

  -- What a slice shows is a consistent row with its own end.
  shown : (k n : Nat) (ρ : Bits m) (e : End A) → (ρ , e) ∈ slice m ws f δ t k n → Consistent m δ ws ρ × (e ≡ fate (assigned m ws δ ρ) f δ t)
  shown k n ρ e i = let σ , j , q = to (map-in G (assignments m ws δ) (ρ , e)) (from-drop k TB (from-take n (drop k TB) (subst ((ρ , e) ∈_) (slice-table k n) i))) in
    subst (λ p → Consistent m δ ws (fst p) × (snd p ≡ fate (assigned m ws δ (fst p)) f δ t)) q (to (fitting-once m δ ws σ) (subst (σ ∈_) (unguarded m δ ws) j) , refl)

------------------------------------------------------------------------
-- 3. Beside the order of the paths

module _ (m : Nat) (ws : Keys m) (f : Nat) (δ : Decisions) (t : Tree A) (h : Covers m ws δ t) where

  private
    G  = own-place m ws f δ t
    PS = all-places m ws δ (ends f δ t)

  -- The path table has each row's own end, too.
  places-own : PS ≡ map G (by-path m ws δ (ends f δ t))
  places-own = go (ends f δ t) λ _ q → q
    where
    rows-of : (e : End A) → e ∈ ends f δ t → (ρs : List (Bits m)) → ((ρ : Bits m) → ρ ∈ ρs → ρ ∈ completions m ws δ (fst e)) → map (_, e) ρs ≡ map G ρs
    rows-of e q []       c = refl
    rows-of e q (ρ ∷ ρs) c = next (cong (ρ ,_) (own m ws ρ δ f δ t h e q (to (fitting-once m _ ws ρ) (subst (ρ ∈_) (unguarded m (follow δ (fst e)) ws) (c ρ (inl refl))))))
      (rows-of e q ρs λ σ j → c σ (inr j))
    go : (es : List (End A)) → ((e : End A) → e ∈ es → e ∈ ends f δ t) → all-places m ws δ es ≡ map G (by-path m ws δ es)
    go []       i = refl
    go (e ∷ es) i = trans (two (rows-of e (i e (inl refl)) _ λ _ j → j) (go es λ x q → i x (inr q))) (sym (map-++ G (completions m ws δ (fst e)) _))

  -- A one-to-one correspondence of the positions, for rows together with route and end
  permuted : (p : Place m A) → p ∈ table m ws f δ t ≅ p ∈ PS
  permuted p = map-in G (assignments m ws δ) p ∘≅ Σ≅ (λ ρ → ×≅ (back (permutation m ws δ t h f ρ)) id≅) ∘≅ back (map-in G (by-path m ws δ (ends f δ t)) p) ∘≅ listed (sym places-own)

  full-permuted : (p : Place m A) → p ∈ slice m ws f δ t 0 (block m δ ws) ≅ p ∈ PS
  full-permuted p = listed (slice-all m ws f δ t) ∘≅ permuted p

  -- Each row of a slice has a position among the paths, and CA21G's selection there gives
  -- the same row, route and end.
  crossed : (k n : Nat) (ρ : Bits m) (e : End A) → (ρ , e) ∈ slice m ws f δ t k n → Σ Nat λ r → (ranked m ws f δ t ρ ≡ just r) × (selected m ws f δ t r ≡ just (ρ , e))
  crossed k n ρ e i = let c , q = shown m ws f δ t k n ρ e i ; r = has-rank m ws f δ t h ρ c in
    _ , r , trans (rank-select m ws f δ t h ρ _ r) (cong (λ e → just (ρ , e)) (sym q))

  -- The two tables are the same list exactly if each paid split takes the first open key.
  same-list : Paid m ws f δ t → table m ws f δ t ≡ PS
  same-list p = trans (cong (map G) (sym (sufficient m ws f δ t p))) (sym places-own)

  only-if-paid : table m ws f δ t ≡ PS → Paid m ws f δ t
  only-if-paid e = necessary m ws f δ t (trans (sym (its-rows m ws δ (ends f δ t))) (trans (cong (map fst) (sym e)) (table-rows m ws f δ t)))
