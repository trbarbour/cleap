{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA21G, the theorems. Selection is indexing into the actual list, at every position
-- and past its end. Selection and rank are inverse on the positions of the list and on the
-- consistent rows. The request covers the tree: this makes each side a block of known size.
module CA21G.Exact where

open import Kics.Base
open import Agda.Builtin.Nat using (_*_ ; _-_ ; _<_)
open import Kics.Bag using (to ; from ; each ; sym ; trans ; cong ; subst)
open import Kics.Runtime using (ID ; Tree ; Decisions ; ret ; fail ; choice ; decided)
open import CA14C.Program using (Keys ; Bits ; map)
open import CA14C.Order using (each-++)
open import CA14C.Paths using (Fits ; FitsC)
open import CA14C.Project using (size)
open import CA15C.Finite using () renaming (Once to No-repeats)
open import CA18D.Word using (Consistent ; need ; consistent)
open import CA18D.Order using (walk ; walkC ; walk-fitting)
open import CA18D.Paths using (fits← ; fitting-once ; consistent≅)
open import CA19B.Table using (completions ; unguarded ; how-many ; power)
open import CA20C.Ends using (End ; Kind ; won ; lost ; halted ; ends ; endsC ; step)
open import CA20C.Assign using (more ; assigned ; assigned-named ; fate ; fateC ; side)
open import CA20C.Partition using (Covers ; CoversC)
open import CA20C.Order using (assignments ; by-path ; permutation ; by-path-once ; counted ; total)
open import CA21G.Position

private variable
  A B : Set

------------------------------------------------------------------------
-- Numbers and lists

private
  plus : {a a′ b b′ : Nat} → a ≡ a′ → b ≡ b′ → a + b ≡ a′ + b′
  plus refl refl = refl

  +-suc : (a b : Nat) → a + suc b ≡ suc (a + b)
  +-suc zero    b = refl
  +-suc (suc a) b = cong suc (+-suc a b)

  -- Not below: the rest is exact.
  over : (b k : Nat) → (k < b) ≡ false → b + (k - b) ≡ k
  over zero    k       e = refl
  over (suc b) (suc k) e = cong suc (over b k e)

  two : {xs xs′ ys ys′ : List A} → xs ≡ xs′ → ys ≡ ys′ → xs ++ ys ≡ xs′ ++ ys′
  two refl refl = refl

  size-++ : (xs ys : List A) → size (xs ++ ys) ≡ size xs + size ys
  size-++ []       ys = refl
  size-++ (_ ∷ xs) ys = cong suc (size-++ xs ys)

  size-map : (g : A → B) (xs : List A) → size (map g xs) ≡ size xs
  size-map g []       = refl
  size-map g (_ ∷ xs) = cong suc (size-map g xs)

  map-++ : (g : A → B) (xs ys : List A) → map g (xs ++ ys) ≡ map g xs ++ map g ys
  map-++ g []       ys = refl
  map-++ g (x ∷ xs) ys = cong (g x ∷_) (map-++ g xs ys)

  map-map : {C : Set} (g : B → C) (h : A → B) (xs : List A) → map g (map h xs) ≡ map (λ x → g (h x)) xs
  map-map g h []       = refl
  map-map g h (x ∷ xs) = cong (g (h x) ∷_) (map-map g h xs)

  map-same : (xs : List A) → map (λ x → x) xs ≡ xs
  map-same []       = refl
  map-same (x ∷ xs) = cong (x ∷_) (map-same xs)

  nil : (xs : List A) → xs ++ [] ≡ xs
  nil []       = refl
  nil (x ∷ xs) = cong (x ∷_) (nil xs)

-- Zero-based indexing, the specification
infix 6 _!_
_!_ : List A → Nat → Maybe A
[]       ! k     = nothing
(x ∷ xs) ! zero  = just x
(x ∷ xs) ! suc k = xs ! k

mapped : (A → B) → Maybe A → Maybe B
mapped g (just x) = just (g x)
mapped g nothing  = nothing

private
  !-map : (g : A → B) (xs : List A) (k : Nat) → map g xs ! k ≡ mapped g (xs ! k)
  !-map g []       k       = refl
  !-map g (x ∷ xs) zero    = refl
  !-map g (x ∷ xs) (suc k) = !-map g xs k

  !-left : (xs ys : List A) (k : Nat) → (k < size xs) ≡ true → (xs ++ ys) ! k ≡ xs ! k
  !-left (x ∷ xs) ys zero    e = refl
  !-left (x ∷ xs) ys (suc k) e = !-left xs ys k e

  !-right : (xs ys : List A) (k : Nat) → (xs ++ ys) ! (size xs + k) ≡ ys ! k
  !-right []       ys k = refl
  !-right (x ∷ xs) ys k = !-right xs ys k

  !-in : (xs : List A) (k : Nat) {x : A} → xs ! k ≡ just x → (k < size xs) ≡ true
  !-in (_ ∷ xs) zero    e = refl
  !-in (_ ∷ xs) (suc k) e = !-in xs k e

  !-out : (xs : List A) (k : Nat) → (k < size xs) ≡ false → xs ! k ≡ nothing
  !-out []       k       e = refl
  !-out (_ ∷ xs) (suc k) e = !-out xs k e

  below-add : (a b k : Nat) → ((a + k) < (a + b)) ≡ (k < b)
  below-add zero    b k = refl
  below-add (suc a) b k = below-add a b k

  the : A → Maybe A → A
  the _ (just x) = x
  the x nothing  = x

  -- The member at a position, and its position
  hit : (xs : List A) (k : Nat) {x : A} → xs ! k ≡ just x → x ∈ xs
  hit (y ∷ xs) zero    {x} e = inl (cong (the x) e)
  hit (y ∷ xs) (suc k) e = inr (hit xs k e)

  number : (xs : List A) {x : A} → x ∈ xs → Nat
  number (_ ∷ xs) (inl _) = 0
  number (_ ∷ xs) (inr i) = suc (number xs i)

  number-hit : (xs : List A) (k : Nat) {x : A} (e : xs ! k ≡ just x) → number xs (hit xs k e) ≡ k
  number-hit (y ∷ xs) zero    e = refl
  number-hit (y ∷ xs) (suc k) e = cong suc (number-hit xs k e)

  one-place : (xs : List A) → No-repeats xs → (j k : Nat) {x : A} → xs ! j ≡ just x → xs ! k ≡ just x → j ≡ k
  one-place xs o j k p q = trans (sym (number-hit xs j p)) (trans (cong (number xs) (o _ (hit xs j p) (hit xs k q))) (number-hit xs k q))

  or-else : (b : Bool) → (b ≡ true) ⊎ (b ≡ false)
  or-else true  = inl refl
  or-else false = inr refl

two^-power : (k : Nat) → two^ k ≡ power k
two^-power zero    = refl
two^-power (suc k) = trans (double (two^ k)) (plus (two^-power k) (two^-power k))
  where
  double : (n : Nat) → n * 2 ≡ n + n
  double zero    = refl
  double (suc n) = cong suc (trans (cong suc (double n)) (sym (+-suc n n)))

------------------------------------------------------------------------
-- 1. Within one path

as-walk : (m : Nat) (ws : Keys m) (δ : Decisions) → assignments m ws δ ≡ walk m δ ws
as-walk m ws δ = trans (unguarded m δ ws) (sym (walk-fitting m δ ws))

walk-size : (m : Nat) (δ : Decisions) (ws : Keys m) → size (walk m δ ws) ≡ block m δ ws
walk-size m δ ws = trans (cong size (sym (as-walk m ws δ))) (trans (how-many m ws δ []) (sym (two^-power (need m δ ws))))

private
  -- Two blocks, one after the other: how a comparison with the size of the first decides.
  first-block : (xs ys : List A) (s k : Nat) → size xs ≡ s → (k < s) ≡ true → ((xs ++ ys) ! k ≡ xs ! k) × ((k < size xs) ≡ true)
  first-block xs ys s k refl e = !-left xs ys k e , e

  second-block : (xs ys : List A) (s k : Nat) → size xs ≡ s → (k < s) ≡ false → (k < size (xs ++ ys)) ≡ true → ((xs ++ ys) ! k ≡ ys ! (k - s)) × (((k - s) < size ys) ≡ true)
  second-block xs ys s k refl e h = trans (cong ((xs ++ ys) !_) (sym (over s k e))) (!-right xs ys (k - s))
    , trans (sym (below-add s (size ys) (k - s))) (trans (cong (_< (s + size ys)) (over s k e)) (trans (cong (k <_) (sym (size-++ xs ys))) h))

row-found : (m : Nat) (δ : Decisions) (ws : Keys m) (k : Nat) → (k < size (walk m δ ws)) ≡ true → walk m δ ws ! k ≡ just (row-at m δ ws k)
row-found zero    δ _        zero e = refl
row-found (suc m) δ (i , is) k e = go (decided i δ) e
  where
  go : (c : Maybe Bool) → (k < size (walkC c m δ i is)) ≡ true → walkC c m δ i is ! k ≡ just (row-atC c m δ i is k)
  go (just b) e = trans (!-map (b ,_) (walk m δ is) k) (cong (mapped (b ,_)) (row-found m δ is k (trans (cong (k <_) (sym (size-map (b ,_) (walk m δ is)))) e)))
  go nothing  e = by (or-else (k < s))
    where
    s = block m ((i , false) ∷ δ) is
    F = walk m ((i , false) ∷ δ) is
    T = walk m ((i , true) ∷ δ) is
    sF : size (map (false ,_) F) ≡ s
    sF = trans (size-map _ F) (walk-size m _ is)
    by : ((k < s) ≡ true) ⊎ ((k < s) ≡ false) → (map (false ,_) F ++ map (true ,_) T) ! k ≡ just (row-in (k < s) m δ i is s k)
    by (inl h) = let p , q = first-block (map (false ,_) F) (map (true ,_) T) s k sF h in
      trans p (trans (!-map _ F k) (trans (cong (mapped _) (row-found m _ is k (trans (cong (k <_) (sym (size-map _ F))) q))) (cong (λ b → just (row-in b m δ i is s k)) (sym h))))
    by (inr h) = let p , q = second-block (map (false ,_) F) (map (true ,_) T) s k sF h e in
      trans p (trans (!-map _ T (k - s)) (trans (cong (mapped _) (row-found m _ is (k - s) (trans (cong ((k - s) <_) (sym (size-map _ T))) q))) (cong (λ b → just (row-in b m δ i is s k)) (sym h))))

row-back : (m : Nat) (δ : Decisions) (ws : Keys m) (ρ : Bits m) → Fits m δ ws ρ → walk m δ ws ! index m δ ws ρ ≡ just ρ
row-back zero    δ _        _       p = refl
row-back (suc m) δ (i , is) (b , ρ) p = go (decided i δ) b p
  where
  F = walk m ((i , false) ∷ δ) is
  T = walk m ((i , true) ∷ δ) is
  go : (c : Maybe Bool) (b : Bool) → FitsC c m δ i is b ρ → walkC c m δ i is ! indexC c m δ i is b ρ ≡ just (b , ρ)
  go (just c) b     (e , q) = trans (!-map (c ,_) (walk m δ is) _) (trans (cong (mapped (c ,_)) (row-back m δ is ρ q)) (cong (λ c → just (c , ρ)) e))
  go nothing  false q       = let r = trans (!-map (false ,_) F _) (cong (mapped _) (row-back m _ is ρ q)) in trans (!-left (map (false ,_) F) (map (true ,_) T) (index m ((i , false) ∷ δ) is ρ) (!-in (map (false ,_) F) (index m ((i , false) ∷ δ) is ρ) r)) r
  go nothing  true  q       = trans (cong (λ s → (map (false ,_) F ++ map (true ,_) T) ! (s + index m ((i , true) ∷ δ) is ρ)) (sym (trans (size-map (false ,_) F) (walk-size m _ is))))
    (trans (!-right (map (false ,_) F) _ _) (trans (!-map (true ,_) T _) (cong (mapped _) (row-back m _ is ρ q))))

------------------------------------------------------------------------
-- 2. The list with routes and fates. Its rows are CA20C's list.

all-places : (m : Nat) → Keys m → Decisions → List (End A) → List (Place m A)
all-places m ws δ es = each es λ e → map (_, e) (completions m ws δ (fst e))

its-rows : (m : Nat) (ws : Keys m) (δ : Decisions) (es : List (End A)) → map fst (all-places m ws δ es) ≡ by-path m ws δ es
its-rows m ws δ []       = refl
its-rows m ws δ (e ∷ es) = trans (map-++ fst (map (_, e) (completions m ws δ (fst e))) _) (two (trans (map-map fst (_, e) (completions m ws δ (fst e))) (map-same _)) (its-rows m ws δ es))

private
  places-step : (m : Nat) (ws : Keys m) (δ : Decisions) (i : ID) (b : Bool) (es : List (End A)) → all-places m ws δ (map (step i b) es) ≡ map (onto i b) (all-places m ws ((i , b) ∷ δ) es)
  places-step m ws δ i b []       = refl
  places-step m ws δ i b (e ∷ es) = trans (two (sym (map-map (onto i b) (_, e) (completions m ws ((i , b) ∷ δ) (fst e)))) (places-step m ws δ i b es)) (sym (map-++ (onto i b) (map (_, e) (completions m ws ((i , b) ∷ δ) (fst e))) _))

  at-split : (m : Nat) (ws : Keys m) (f : Nat) (δ : Decisions) (i : ID) (l r : Tree A)
           → all-places m ws δ (endsC nothing (suc f) δ i l r) ≡ map (onto i false) (all-places m ws ((i , false) ∷ δ) (ends f ((i , false) ∷ δ) l)) ++ map (onto i true) (all-places m ws ((i , true) ∷ δ) (ends f ((i , true) ∷ δ) r))
  at-split m ws f δ i l r = trans (each-++ _ (map (step i false) (ends f _ l)) _) (two (places-step m ws δ i false (ends f _ l)) (places-step m ws δ i true (ends f _ r)))

-- Under coverage the size depends on the request and the decisions only, not on the tree.
places-size : (m : Nat) (ws : Keys m) (f : Nat) (δ : Decisions) (t : Tree A) → Covers m ws δ t → size (all-places m ws δ (ends f δ t)) ≡ block m δ ws
places-size m ws f δ t h = trans (summed (ends f δ t)) (trans (counted m ws δ t h f) (sym (two^-power (need m δ ws))))
  where
  summed : (es : List _) → size (all-places m ws δ es) ≡ total m ws δ t h f es
  summed []       = refl
  summed (e ∷ es) = trans (size-++ (map (_, e) (completions m ws δ (fst e))) _) (plus (trans (size-map _ (completions m ws δ (fst e))) (how-many m ws δ (fst e))) (summed es))

private
  one-end : (m : Nat) (ws : Keys m) (δ : Decisions) (e : Kind A) (k : Nat) → (k < size (all-places m ws δ (([] , e) ∷ []))) ≡ true
          → all-places m ws δ (([] , e) ∷ []) ! k ≡ just (row-at m δ ws k , [] , e)
  one-end m ws δ e k h = trans (cong (_! k) same) (trans (!-map (_, _) (walk m δ ws) k) (cong (mapped _) (row-found m δ ws k
    (trans (cong (k <_) (sym (trans (cong size same) (size-map _ (walk m δ ws))))) h))))
    where
    same : all-places m ws δ (([] , e) ∷ []) ≡ map (_, ([] , e)) (walk m δ ws)
    same = trans (nil _) (cong (map _) (as-walk m ws δ))

  end-one : (m : Nat) (ws : Keys m) (δ : Decisions) (e : Kind A) (ρ : Bits m) → Consistent m δ ws ρ → all-places m ws δ (([] , e) ∷ []) ! index m δ ws ρ ≡ just (ρ , [] , e)
  end-one m ws δ e ρ c = trans (cong (_! index m δ ws ρ) (trans (nil _) (cong (map _) (as-walk m ws δ)))) (trans (!-map _ (walk m δ ws) _) (cong (mapped _) (row-back m δ ws ρ (fits← m δ ws ρ c))))

place-found : (m : Nat) (ws : Keys m) (f : Nat) (δ : Decisions) (t : Tree A) → Covers m ws δ t → (k : Nat)
            → (k < size (all-places m ws δ (ends f δ t))) ≡ true → all-places m ws δ (ends f δ t) ! k ≡ just (place-at m ws f δ t k)
place-found m ws f δ (ret v)        h k e = one-end m ws δ (won v) k e
place-found m ws f δ fail           h k e = one-end m ws δ lost k e
place-found {A} m ws f δ (choice i l r) h k e = go (decided i δ) f h e
  where
  go : (c : Maybe Bool) (f : Nat) → CoversC c m ws δ i l r → (k < size (all-places m ws δ (endsC c f δ i l r))) ≡ true
     → all-places m ws δ (endsC c f δ i l r) ! k ≡ just (place-atC c m ws f δ i l r k)
  go (just false) f       h           e = place-found m ws f δ l h k e
  go (just true)  f       h           e = place-found m ws f δ r h k e
  go nothing      zero    h           e = one-end m ws δ halted k e
  go nothing      (suc f) (n , g , h) e = trans (cong (_! k) (at-split m ws f δ i l r)) (by (or-else (k < s)))
    where
    s = block m ((i , false) ∷ δ) ws
    F = all-places m ws ((i , false) ∷ δ) (ends f ((i , false) ∷ δ) l)
    T = all-places m ws ((i , true) ∷ δ) (ends f ((i , true) ∷ δ) r)
    sF : size (map (onto i false) F) ≡ s
    sF = trans (size-map _ F) (places-size m ws f _ l g)
    by : ((k < s) ≡ true) ⊎ ((k < s) ≡ false) → (map (onto i false) F ++ map (onto i true) T) ! k ≡ just (place-in (k < s) m ws f δ i l r s k)
    by (inl q) = let a , b = first-block (map (onto i false) F) (map (onto i true) T) s k sF q in
      trans a (trans (!-map _ F k) (trans (cong (mapped _) (place-found m ws f _ l g k (trans (cong (k <_) (sym (size-map _ F))) b))) (cong (λ c → just (place-in c m ws f δ i l r s k)) (sym q))))
    by (inr q) = let a , b = second-block (map (onto i false) F) (map (onto i true) T) s k sF q (trans (cong (λ xs → k < size xs) (sym (at-split m ws f δ i l r))) e) in
      trans a (trans (!-map _ T (k - s)) (trans (cong (mapped _) (place-found m ws f _ r h (k - s) (trans (cong ((k - s) <_) (sym (size-map _ T))) b))) (cong (λ c → just (place-in c m ws f δ i l r s k)) (sym q))))

-- The row stands where its rank says, with its own route and fate.
place-back : (δ₀ : Decisions) (m : Nat) (ws : Keys m) (f : Nat) (δ : Decisions) (t : Tree A) → Covers m ws δ t → (ρ : Bits m) → Consistent m δ ws ρ
           → all-places m ws δ (ends f δ t) ! rank-of (assigned m ws δ₀ ρ) m ws f δ t ρ ≡ just (ρ , fate (assigned m ws δ₀ ρ) f δ t)
place-back δ₀ m ws f δ (ret v)        h ρ c = end-one m ws δ (won v) ρ c
place-back δ₀ m ws f δ fail           h ρ c = end-one m ws δ lost ρ c
place-back {A} δ₀ m ws f δ (choice i l r) h ρ c = go (decided i δ) f h
  where
  α = assigned m ws δ₀ ρ
  go : (d : Maybe Bool) (f : Nat) → CoversC d m ws δ i l r → all-places m ws δ (endsC d f δ i l r) ! rank-ofC α d m ws f δ i l r ρ ≡ just (ρ , fateC α d f δ i l r)
  go (just false) f       h           = place-back δ₀ m ws f δ l h ρ c
  go (just true)  f       h           = place-back δ₀ m ws f δ r h ρ c
  go nothing      zero    h           = end-one m ws δ halted ρ c
  go nothing      (suc f) (n , g , h) = trans (cong (λ xs → xs ! rank-in α (α i) m ws f δ i l r ρ) (at-split m ws f δ i l r)) (by (α i) refl)
    where
    F = all-places m ws ((i , false) ∷ δ) (ends f ((i , false) ∷ δ) l)
    T = all-places m ws ((i , true) ∷ δ) (ends f ((i , true) ∷ δ) r)
    agrees : (b : Bool) → α i ≡ b → Consistent m ((i , b) ∷ δ) ws ρ
    agrees b e = let n′ , q = assigned-named m ws δ₀ ρ i n in more m δ ws ρ i b n′ (trans (sym q) e) c
    by : (b : Bool) → α i ≡ b → (map (onto i false) F ++ map (onto i true) T) ! rank-in α b m ws f δ i l r ρ ≡ just (ρ , step i b (side b (fate α f ((i , false) ∷ δ) l) (fate α f ((i , true) ∷ δ) r)))
    by false e = let q = trans (!-map (onto i false) F _) (cong (mapped _) (place-back δ₀ m ws f _ l g ρ (agrees false e))) in
      trans (!-left (map (onto i false) F) (map (onto i true) T) (rank-of α m ws f ((i , false) ∷ δ) l ρ) (!-in (map (onto i false) F) (rank-of α m ws f ((i , false) ∷ δ) l ρ) q)) q
    by true  e = trans (cong (λ s → (map (onto i false) F ++ map (onto i true) T) ! (s + rank-of α m ws f ((i , true) ∷ δ) r ρ)) (sym (trans (size-map _ F) (places-size m ws f _ l g))))
      (trans (!-right (map (onto i false) F) _ _) (trans (!-map _ T _) (cong (mapped _) (place-back δ₀ m ws f _ r h ρ (agrees true e)))))

------------------------------------------------------------------------
-- 3. What a caller has

private
  given : {X : Set} (b : Bool) (x : X) {y : X} → only-if b x ≡ just y → (b ≡ true) × (x ≡ y)
  given true x {y} e = refl , cong (the y) e

module _ (m : Nat) (ws : Keys m) (f : Nat) (δ : Decisions) (t : Tree A) (h : Covers m ws δ t) where

  private
    PS = all-places m ws δ (ends f δ t)
    R : Bits m → Nat
    R ρ = rank-of (assigned m ws δ ρ) m ws f δ t ρ

  -- Selection is indexing, for every number.
  select-list : (k : Nat) → selected m ws f δ t k ≡ PS ! k
  select-list k = go (k < block m δ ws) refl
    where
    below : (k < size PS) ≡ (k < block m δ ws)
    below = cong (k <_) (places-size m ws f δ t h)
    go : (b : Bool) → (k < block m δ ws) ≡ b → only-if b (place-at m ws f δ t k) ≡ PS ! k
    go true  e = sym (place-found m ws f δ t h k (trans below e))
    go false e = sym (!-out PS k (trans below e))

  -- The rows alone: CA20C's own list
  select-row : (k : Nat) → mapped fst (selected m ws f δ t k) ≡ by-path m ws δ (ends f δ t) ! k
  select-row k = trans (cong (mapped fst) (select-list k)) (trans (sym (!-map fst PS k)) (cong (_! k) (its-rows m ws δ (ends f δ t))))

  -- Each position is served, and nothing past the end.
  served : (k : Nat) → (k < size (by-path m ws δ (ends f δ t))) ≡ true → selected m ws f δ t k ≡ just (place-at m ws f δ t k)
  served k e = cong (λ b → only-if b (place-at m ws f δ t k)) (trans (cong (k <_) (trans (sym (places-size m ws f δ t h)) (trans (sym (size-map fst PS)) (cong size (its-rows m ws δ (ends f δ t)))))) e)

  refused-past : (k : Nat) → (k < size (by-path m ws δ (ends f δ t))) ≡ false → selected m ws f δ t k ≡ nothing
  refused-past k e = cong (λ b → only-if b (place-at m ws f δ t k)) (trans (cong (k <_) (trans (sym (places-size m ws f δ t h)) (trans (sym (size-map fst PS)) (cong size (its-rows m ws δ (ends f δ t)))))) e)

  -- A consistent row has a rank, and selection there gives the row back with its own fate.
  has-rank : (ρ : Bits m) → Consistent m δ ws ρ → ranked m ws f δ t ρ ≡ just (R ρ)
  has-rank ρ c = cong (λ b → only-if b (R ρ)) (from (consistent≅ m δ ws ρ) c)

  rank-select : (ρ : Bits m) (k : Nat) → ranked m ws f δ t ρ ≡ just k → selected m ws f δ t k ≡ just (ρ , fate (assigned m ws δ ρ) f δ t)
  rank-select ρ k e = let c , q = given (consistent m δ ws ρ) (R ρ) e in
    trans (select-list k) (subst (λ k → PS ! k ≡ just (ρ , fate (assigned m ws δ ρ) f δ t)) q (place-back δ m ws f δ t h ρ (to (consistent≅ m δ ws ρ) c)))

  -- What is selected is consistent, and its rank is the position.
  selected-row : (k : Nat) (ρ : Bits m) (e : End A) → selected m ws f δ t k ≡ just (ρ , e) → by-path m ws δ (ends f δ t) ! k ≡ just ρ
  selected-row k ρ e s = trans (sym (select-row k)) (cong (mapped fst) s)

  selected-consistent : (k : Nat) (ρ : Bits m) (e : End A) → selected m ws f δ t k ≡ just (ρ , e) → Consistent m δ ws ρ
  selected-consistent k ρ e s = to (fitting-once m δ ws ρ) (subst (ρ ∈_) (unguarded m δ ws) (to (permutation m ws δ t h f ρ) (hit _ k (selected-row k ρ e s))))

  select-rank : (k : Nat) (ρ : Bits m) (e : End A) → selected m ws f δ t k ≡ just (ρ , e) → ranked m ws f δ t ρ ≡ just k
  select-rank k ρ e s = let c = selected-consistent k ρ e s ; q = has-rank ρ c in
    trans q (cong just (one-place _ (by-path-once m ws δ t h f) (R ρ) k (selected-row (R ρ) ρ _ (rank-select ρ (R ρ) q)) (selected-row k ρ e s)))

  -- The route and the fate that come with a row are the row's own.
  selected-fate : (k : Nat) (ρ : Bits m) (e : End A) → selected m ws f δ t k ≡ just (ρ , e) → e ≡ fate (assigned m ws δ ρ) f δ t
  selected-fate k ρ e s = cong snd (cong (the (ρ , e)) (trans (sym s) (rank-select ρ k (select-rank k ρ e s))))
