{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA24Q, the theorems about the moved page. The pass over the old ends gives what
-- CA23E's `carry` gives row by row, with CA21G's place at the new position. The rows are those
-- of CA23H's old page, in the same order. The request covers the tree.
module CA24Q.Exact where

open import Kics.Base
open import Agda.Builtin.Nat using (_-_ ; _<_)
open import Kics.Bag using (sym ; trans ; cong)
open import Kics.Runtime using (ID ; Tree ; Decisions ; ret ; fail ; choice ; decided)
open import CA14C.Program using (Keys ; map)
open import CA14C.Project using (size)
open import CA18D.Order using (walk)
open import CA20C.Ends using (Kind ; won ; lost ; ends ; Goes-on)
open import CA20C.Assign using (assigned ; fateC)
open import CA20C.Partition using (Covers ; CoversC)
open import CA21G.Position
open import CA21G.Exact using (_!_ ; all-places ; places-size ; place-found ; row-found ; walk-size)
open import CA23E.Block using (end-at ; finished-stays)
open import CA23E.Carry using (carry ; carryC ; carry-in ; renumber)
open import CA23E.Moved using (parts ; carry-below ; forward)
open import CA23E.Numbers using (+-suc ; not-below ; minus)
open import CA23H.Exact using (take ; drop ; one-by-one ; rows-exact ; page-places)
open import CA23H.Page using (page)
open import CA24Q.Refine

private variable
  A B C : Set

------------------------------------------------------------------------
-- Lists

-- 0, 1, ..., n - 1
up-to : Nat → List Nat
up-to zero    = []
up-to (suc n) = 0 ∷ map suc (up-to n)

private
  two : {xs xs′ ys ys′ : List A} → xs ≡ xs′ → ys ≡ ys′ → xs ++ ys ≡ xs′ ++ ys′
  two refl refl = refl

  next : {x y : A} {xs ys : List A} → x ≡ y → xs ≡ ys → x ∷ xs ≡ y ∷ ys
  next refl refl = refl

  the : A → Maybe A → A
  the _ (just x) = x
  the x nothing  = x

  strip : {X : Set} (b : Bool) (x : X) {y : X} → only-if b x ≡ just y → x ≡ y
  strip true x {y} e = cong (the y) e

  map-map : (g : B → C) (h : A → B) (xs : List A) → map g (map h xs) ≡ map (λ x → g (h x)) xs
  map-map g h []       = refl
  map-map g h (x ∷ xs) = cong (g (h x) ∷_) (map-map g h xs)

  map-++ : (g : A → B) (xs ys : List A) → map g (xs ++ ys) ≡ map g xs ++ map g ys
  map-++ g []       ys = refl
  map-++ g (x ∷ xs) ys = cong (g x ∷_) (map-++ g xs ys)

  size-map : (g : A → B) (xs : List A) → size (map g xs) ≡ size xs
  size-map g []       = refl
  size-map g (_ ∷ xs) = cong suc (size-map g xs)

  size-up : (n : Nat) → size (up-to n) ≡ n
  size-up zero    = refl
  size-up (suc n) = cong suc (trans (size-map suc (up-to n)) (size-up n))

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

  begins-left : (n o : Nat) (xs ys : List A) → (o < size xs) ≡ true → take n (drop o (xs ++ ys)) ≡ take n (drop o xs) ++ take (n - (size xs - o)) ys
  begins-left n zero    (x ∷ xs) ys e = take-++ n (x ∷ xs) ys
  begins-left n (suc o) (x ∷ xs) ys e = begins-left n o xs ys e

  begins-right : (o : Nat) (xs ys : List A) → (o < size xs) ≡ false → drop o (xs ++ ys) ≡ drop (o - size xs) ys
  begins-right zero    []       ys e = refl
  begins-right (suc o) []       ys e = refl
  begins-right (suc o) (x ∷ xs) ys e = begins-right o xs ys e

  -- Two functions that agree on the numbers of the list
  same-up : (g h : Nat → A) (n : Nat) → ((k : Nat) → (k < n) ≡ true → g k ≡ h k) → map g (up-to n) ≡ map h (up-to n)
  same-up g h zero    e = refl
  same-up g h (suc n) e = next (e 0 refl) (trans (map-map g suc (up-to n)) (trans (same-up (λ k → g (suc k)) (λ k → h (suc k)) n λ k → e (suc k)) (sym (map-map h suc (up-to n)))))

  up-parts : (h : Nat → A) (a b : Nat) → map h (up-to (a + b)) ≡ map h (up-to a) ++ map (λ k → h (a + k)) (up-to b)
  up-parts h zero    b = refl
  up-parts h (suc a) b = cong (h 0 ∷_) (trans (map-map h suc (up-to (a + b))) (trans (up-parts (λ k → h (suc k)) a b) (two (sym (map-map h suc (up-to a))) refl)))

  -- A list whose members are given number by number
  by-number : (xs : List A) (h : Nat → A) → ((k : Nat) → (k < size xs) ≡ true → xs ! k ≡ just (h k)) → xs ≡ map h (up-to (size xs))
  by-number []       h e = refl
  by-number (x ∷ xs) h e = next (cong (the x) (e 0 refl)) (trans (by-number xs (λ k → h (suc k)) λ k → e (suc k)) (sym (map-map h suc (up-to (size xs)))))

  -- Numbering a window of the list
  number-front : (r : Nat → A) (a len n : Nat) → numbered a (take len (map r (up-to n))) ≡ take len (map (λ k → a + k , r k) (up-to n))
  number-front r a zero      n       = refl
  number-front r a (suc len) zero    = refl
  number-front r a (suc len) (suc n) = next (cong (_, r 0) (sym (+-0 a))) (trans (cong (λ xs → numbered (suc a) (take len xs)) (map-map r suc (up-to n)))
    (trans (number-front (λ k → r (suc k)) (suc a) len n) (cong (take len) (trans (same-up _ _ n λ k _ → cong (_, r (suc k)) (sym (+-suc a k))) (sym (map-map _ suc (up-to n)))))))
    where
    +-0 : (a : Nat) → a + 0 ≡ a
    +-0 zero    = refl
    +-0 (suc a) = cong suc (+-0 a)

  number-window : (r : Nat → A) (a len off n : Nat) → numbered (a + off) (take len (drop off (map r (up-to n)))) ≡ take len (drop off (map (λ k → a + k , r k) (up-to n)))
  number-window r a len zero      n       = trans (cong (λ b → numbered b (take len (map r (up-to n)))) (+-0 a)) (number-front r a len n)
    where
    +-0 : (a : Nat) → a + 0 ≡ a
    +-0 zero    = refl
    +-0 (suc a) = cong suc (+-0 a)
  number-window r a len (suc off) zero    = trans (cong (numbered _) (take-nil len)) (sym (take-nil len))
  number-window r a len (suc off) (suc n) = trans (cong (λ xs → numbered (a + suc off) (take len (drop off xs))) (map-map r suc (up-to n)))
    (trans (cong (λ b → numbered b (take len (drop off (map (λ k → r (suc k)) (up-to n))))) (+-suc a off))
    (trans (number-window (λ k → r (suc k)) (suc a) len off n) (cong (λ xs → take len (drop off xs)) (trans (same-up _ _ n λ k _ → cong (_, r (suc k)) (sym (+-suc a k))) (sym (map-map _ suc (up-to n)))))))

  -- Reading one number after the other
  at-front : (h : Nat → A) (o b : Nat) → (o < b) ≡ true → drop o (map h (up-to b)) ≡ h o ∷ drop (suc o) (map h (up-to b))
  at-front h zero    (suc b) e = refl
  at-front h (suc o) (suc b) e = trans (cong (drop o) (map-map h suc (up-to b))) (trans (at-front (λ k → h (suc k)) o b e) (cong (h (suc o) ∷_) (cong (drop (suc o)) (sym (map-map h suc (up-to b))))))

  at-back : (xs : List A) (o : Nat) → (o < size xs) ≡ false → drop o xs ≡ []
  at-back []       o       e = drop-nil o
  at-back (x ∷ xs) (suc o) e = at-back xs o e

  one-each : (h : Nat → A) (b o len : Nat) → one-by-one (λ k → only-if (k < b) (h k)) o len ≡ take len (drop o (map h (up-to b)))
  one-each h b o zero      = refl
  one-each h b o (suc len) with o < b in e
  ... | true  = trans (cong (h o ∷_) (one-each h b (suc o) len)) (cong (take (suc len)) (sym (at-front h o b e)))
  ... | false = cong (take (suc len)) (sym (at-back (map h (up-to b)) o (trans (cong (o <_) (trans (size-map h (up-to b)) (size-up b))) e)))

------------------------------------------------------------------------
-- 1. What stands at an old position, by recursion

module _ (m : Nat) (ws : Keys m) where

  private
    walk-up : (δ : Decisions) → walk m δ ws ≡ map (row-at m δ ws) (up-to (block m δ ws))
    walk-up δ = trans (by-number (walk m δ ws) (row-at m δ ws) (row-found m δ ws)) (cong (λ n → map (row-at m δ ws) (up-to n)) (walk-size m δ ws))

    rows-up : (len : Nat) (δ : Decisions) (off : Nat) → own-rows len m ws δ off ≡ take len (drop off (map (row-at m δ ws) (up-to (block m δ ws))))
    rows-up len δ off = trans (rows-exact len m δ ws off) (cong (λ xs → take len (drop off xs)) (walk-up δ))

    finished : (len : Nat) (δ : Decisions) (e : Kind A) (off : Nat)
             → map (ended e) (numbered off (own-rows len m ws δ off)) ≡ take len (drop off (map (λ k → k , row-at m δ ws k , [] , e) (up-to (block m δ ws))))
    finished len δ e off = trans (cong (λ xs → map (ended e) (numbered off xs)) (rows-up len δ off)) (trans (cong (map (ended e)) (number-window (row-at m δ ws) 0 len off (block m δ ws)))
      (trans (sym (window-map (ended e) len off _)) (cong (λ xs → take len (drop off xs)) (map-map (ended e) _ (up-to (block m δ ws))))))

    -- Below a halted draw: the new place is the row with the end of its own path.
    at-cut : (g : Nat) (δ : Decisions) (i : ID) (l r : Tree A) {c : Maybe Bool} → decided i δ ≡ c → CoversC c m ws δ i l r → (k : Nat) → (k < block m δ ws) ≡ true
           → let j = carryC c m ws 0 g δ i l r k ; ρ = fst (place-atC c m ws 0 δ i l r k) in place-atC c m ws g δ i l r j ≡ (ρ , fateC (assigned m ws δ ρ) c g δ i l r)
    at-cut g δ i l r refl h k e = strip _ _ (forward m ws 0 g δ (choice i l r) h k _ _ (cong (λ b → only-if b (place-at m ws 0 δ (choice i l r) k)) e))

  Whole : (f g : Nat) → Decisions → Tree A → List (Moved m A)
  Whole f g δ t = map (carried-place m ws f g δ t) (up-to (block m δ ws))

  private
    -- At a paid split the numbers before `s` stay on the false side, and the others on the true side.
    on-false : (f g : Nat) (δ : Decisions) (i : ID) (l r : Tree A) → Covers m ws ((i , false) ∷ δ) l → let s = block m ((i , false) ∷ δ) ws in
               (k : Nat) → (k < s) ≡ true → (carryC nothing m ws (suc f) g δ i l r k , place-atC nothing m ws (suc (f + g)) δ i l r (carryC nothing m ws (suc f) g δ i l r k))
             ≡ side-false i s (carried-place m ws f g ((i , false) ∷ δ) l k)
    on-false f g δ i l r p k e = trans (cong (λ b → pair (carry-in b m ws f g δ i l r s k)) e)
      (cong (λ b → j , place-in b m ws (f + g) δ i l r s j) (carry-below m ws f g ((i , false) ∷ δ) l p k e))
      where
      s = block m ((i , false) ∷ δ) ws
      j = carry m ws f g ((i , false) ∷ δ) l k
      pair : Nat → Moved m _
      pair j = j , place-atC nothing m ws (suc (f + g)) δ i l r j

    on-true : (f g : Nat) (δ : Decisions) (i : ID) (l r : Tree A) → let s = block m ((i , false) ∷ δ) ws in
              (x : Nat) → (carryC nothing m ws (suc f) g δ i l r (s + x) , place-atC nothing m ws (suc (f + g)) δ i l r (carryC nothing m ws (suc f) g δ i l r (s + x)))
            ≡ side-true i s (carried-place m ws f g ((i , true) ∷ δ) r x)
    on-true f g δ i l r x = trans (cong (λ b → pair (carry-in b m ws f g δ i l r s (s + x))) (not-below s x)) (trans (cong (λ y → pair (s + carry m ws f g ((i , true) ∷ δ) r y)) (minus s x))
      (cong (s + j ,_) (trans (cong (λ b → place-in b m ws (f + g) δ i l r s (s + j)) (not-below s j)) (cong (λ y → onto i true (place-at m ws (f + g) ((i , true) ∷ δ) r y)) (minus s j)))))
      where
      s = block m ((i , false) ∷ δ) ws
      j = carry m ws f g ((i , true) ∷ δ) r x
      pair : Nat → Moved m _
      pair j = j , place-atC nothing m ws (suc (f + g)) δ i l r j

  -- The pass over the ends is a window of that list.
  moved-exact : (len f g : Nat) (δ : Decisions) (t : Tree A) → Covers m ws δ t → (off : Nat) → moved len m ws f g δ t off ≡ take len (drop off (Whole f g δ t))
  moved-exact zero      f g δ t       h off = refl
  moved-exact (suc len) f g δ (ret v) h off = finished (suc len) δ (won v) off
  moved-exact (suc len) f g δ fail    h off = finished (suc len) δ lost off
  moved-exact {A} (suc len) f g δ (choice i l r) h off = go (decided i δ) refl f h
    where
    n = suc len
    go : (c : Maybe Bool) → decided i δ ≡ c → (f : Nat) → CoversC c m ws δ i l r
       → movedC c n m ws f g δ i l r off ≡ take n (drop off (map (λ k → carryC c m ws f g δ i l r k , place-atC c m ws (f + g) δ i l r (carryC c m ws f g δ i l r k)) (up-to (block m δ ws))))
    go (just false) u f       h           = moved-exact n f g δ l h off
    go (just true)  u f       h           = moved-exact n f g δ r h off
    go nothing      u zero    h           = trans (cong (map (follow-on m ws g δ i l r)) (rows-up n δ off)) (trans (sym (window-map _ n off _)) (cong (λ xs → take n (drop off xs))
      (trans (map-map _ (row-at m δ ws) (up-to (block m δ ws))) (same-up _ _ (block m δ ws) λ k e → cong (renumber m ws g δ i l r (row-at m δ ws k) ,_) (sym (at-cut g δ i l r u h k e))))))
    go nothing      u (suc f) (q , p , h) = trans (by (off < s) refl) (cong (λ xs → take n (drop off xs)) (sym at-split))
      where
      s = block m ((i , false) ∷ δ) ws
      F = Whole f g ((i , false) ∷ δ) l
      T = Whole f g ((i , true) ∷ δ) r
      new : Nat → Moved m A
      new k = carryC nothing m ws (suc f) g δ i l r k , place-atC nothing m ws (suc (f + g)) δ i l r (carryC nothing m ws (suc f) g δ i l r k)
      at-split : map new (up-to (block m δ ws)) ≡ map (side-false i s) F ++ map (side-true i s) T
      at-split = trans (cong (λ b → map new (up-to b)) (parts m ws δ i u q)) (trans (up-parts new s (block m ((i , true) ∷ δ) ws))
        (two (trans (same-up new _ s (on-false f g δ i l r p)) (sym (map-map _ _ (up-to s)))) (trans (same-up (λ x → new (s + x)) _ _ λ x _ → on-true f g δ i l r x) (sym (map-map _ _ (up-to (block m ((i , true) ∷ δ) ws)))))))
      sF : size (map (side-false i s) F) ≡ s
      sF = trans (size-map _ F) (trans (size-map _ (up-to s)) (size-up s))
      right : (k o : Nat) → map (side-true i s) (moved k m ws f g ((i , true) ∷ δ) r o) ≡ take k (drop o (map (side-true i s) T))
      right k o = trans (cong (map _) (moved-exact k f g _ r h o)) (sym (window-map _ k o T))
      by : (b : Bool) → (off < s) ≡ b → moved-in b n m ws f g δ i l r s off ≡ take n (drop off (map (side-false i s) F ++ map (side-true i s) T))
      by true  e = trans (two (trans (cong (map _) (moved-exact n f g _ l p off)) (sym (window-map _ n off F))) (trans (right (n - (s - off)) 0) (cong (λ s′ → take (n - (s′ - off)) (map (side-true i s) T)) (sym sF))))
        (sym (begins-left n off (map _ F) (map _ T) (trans (cong (off <_) sF) e)))
      by false e = trans (right n (off - s)) (trans (cong (λ s′ → take n (drop (off - s′) (map (side-true i s) T))) (sym sF)) (cong (take n) (sym (begins-right off (map _ F) (map _ T) (trans (cong (off <_) sF) e)))))

------------------------------------------------------------------------
-- 2. What a caller has

module _ (m : Nat) (ws : Keys m) (f g : Nat) (δ : Decisions) (t : Tree A) (h : Covers m ws δ t) where

  private
    here : (k : Nat) → (k < block m δ ws) ≡ true → selected m ws f δ t k ≡ just (place-at m ws f δ t k)
    here k e = cong (λ b → only-if b (place-at m ws f δ t k)) e

  -- Batching by old end and following each row on its own give the same list.
  batched : (off len : Nat) → refined m ws f g δ t off len ≡ row-by-row m ws f g δ t off len
  batched off len = trans (moved-exact m ws len f g δ t h off) (sym (one-each (carried-place m ws f g δ t) (block m δ ws) off len))

  -- A row keeps its assignment.
  same-row : (k : Nat) → (k < block m δ ws) ≡ true → fst (snd (carried-place m ws f g δ t k)) ≡ fst (place-at m ws f δ t k)
  same-row k e = cong fst (strip _ _ (forward m ws f g δ t h k _ _ (here k e)))

  -- So the rows of the moved page are the rows of CA23H's page, in the old order.
  same-rows : (off len : Nat) → map (λ p → fst (snd p)) (refined m ws f g δ t off len) ≡ map fst (page m ws f δ t off len)
  same-rows off len = trans (cong (map _) (moved-exact m ws len f g δ t h off)) (trans (sym (window-map _ len off _)) (trans (cong (λ xs → take len (drop off xs)) (trans
    (map-map _ _ (up-to b)) (trans (same-up _ _ b same-row) (trans (sym (map-map fst (place-at m ws f δ t) (up-to b))) (cong (map fst) (sym places-up))))))
    (trans (window-map fst len off _) (cong (map fst) (sym (page-places m ws f δ t h off len))))))
    where
    b = block m δ ws
    PS = all-places m ws δ (ends f δ t)
    places-up : PS ≡ map (place-at m ws f δ t) (up-to b)
    places-up = trans (by-number PS (place-at m ws f δ t) (place-found m ws f δ t h)) (cong (λ n → map (place-at m ws f δ t) (up-to n)) (places-size m ws f δ t h))

-- A row of a finished end keeps its number, its route and its end. No coverage is needed.
finished-place : (m : Nat) (ws : Keys m) (f g : Nat) (δ : Decisions) (t : Tree A) (k : Nat) → Goes-on (snd (end-at m ws f δ t k)) → place-at m ws (f + g) δ t k ≡ place-at m ws f δ t k
finished-place m ws f g δ (ret _) k o = refl
finished-place m ws f g δ fail    k o = refl
finished-place m ws f g δ (choice i l r) k o = go (decided i δ) f o
  where
  go : (c : Maybe Bool) (f : Nat) → Goes-on (snd (snd (place-atC c m ws f δ i l r k))) → place-atC c m ws (f + g) δ i l r k ≡ place-atC c m ws f δ i l r k
  go (just false) f       o = finished-place m ws f g δ l k o
  go (just true)  f       o = finished-place m ws f g δ r k o
  go nothing      (suc f) o = by (k < s) o
    where
    s = block m ((i , false) ∷ δ) ws
    by : (b : Bool) → Goes-on (snd (snd (place-in b m ws f δ i l r s k))) → place-in b m ws (f + g) δ i l r s k ≡ place-in b m ws f δ i l r s k
    by true  o = cong (onto i false) (finished-place m ws f g _ l k o)
    by false o = cong (onto i true) (finished-place m ws f g _ r (k - s) o)

finished-unchanged : (m : Nat) (ws : Keys m) (f g : Nat) (δ : Decisions) (t : Tree A) (k : Nat) → Goes-on (snd (end-at m ws f δ t k)) → carried-place m ws f g δ t k ≡ (k , place-at m ws f δ t k)
finished-unchanged m ws f g δ t k o = trans (cong (λ j → j , place-at m ws (f + g) δ t j) (finished-stays m ws f g δ t k o)) (cong (k ,_) (finished-place m ws f g δ t k o))
