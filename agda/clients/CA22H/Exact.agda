{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA22H, the theorems. The number at the root is CA18D's `need`: at the start, and after
-- every draw, whether the key is requested, repeated, decided already, or none of these.
module CA22H.Exact where

open import Kics.Base
open import Kics.Bag using (sym ; trans ; cong)
open import Kics.Runtime using (ID ; Tree ; Decisions ; ret ; fail ; choice ; sameID ; decided)
open import CA14C.Program using (Keys ; map)
open import CA18D.Word using (need ; length ; open-keys ; open-keysC ; shut ; shut-more ; sameID-self ; sameID-sound)
open import CA19B.Table using (follow)
open import CA20C.Ends using (End ; Kind ; ends ; endsC ; step)
open import CA22H.Index

private variable
  A : Set

------------------------------------------------------------------------
-- Which keys are open, and whether the numbers in the index are right

member : ID → Index → Bool
member i           none           = false
member []          (node h _ _ _) = h
member (false ∷ i) (node _ _ l _) = member i l
member (true ∷ i)  (node _ _ _ r) = member i r

one-if : Bool → Nat
one-if true  = 1
one-if false = 0

Right : Index → Set
Right none           = ⊤
Right (node h n l r) = (n ≡ one-if h + (count l + count r)) × (Right l × Right r)

private
  if : Bool → Bool → Bool → Bool
  if true  a b = a
  if false a b = b

  right-joined : (h : Bool) (l r : Index) → Right l → Right r → Right (joined h l r)
  right-joined true  l r p q = refl , p , q
  right-joined false l r p q = refl , p , q

  count-joined : (h : Bool) (l r : Index) → count (joined h l r) ≡ one-if h + (count l + count r)
  count-joined true  l r = refl
  count-joined false l r = refl

  joined-here : (h : Bool) (l r : Index) → member [] (joined h l r) ≡ h
  joined-here true  l r = refl
  joined-here false l r = refl

  joined-left : (h : Bool) (l r : Index) (j : ID) → member (false ∷ j) (joined h l r) ≡ member j l
  joined-left true  l r j = refl
  joined-left false l r j = refl

  joined-right : (h : Bool) (l r : Index) (j : ID) → member (true ∷ j) (joined h l r) ≡ member j r
  joined-right true  l r j = refl
  joined-right false l r j = refl

  same-either : (b c : Bool) → c ≡ if b c c
  same-either true  c = refl
  same-either false c = refl

put-right : (i : ID) (b : Bool) (t : Index) → Right t → Right (put i b t)
put-right []          false none           p           = tt
put-right (false ∷ i) false none           p           = tt
put-right (true ∷ i)  false none           p           = tt
put-right []          true  none           p           = refl , tt , tt
put-right (false ∷ i) true  none           p           = refl , put-right i true none tt , tt
put-right (true ∷ i)  true  none           p           = refl , tt , put-right i true none tt
put-right []          b     (node h n l r) (_ , p , q) = right-joined b l r p q
put-right (false ∷ i) b     (node h n l r) (_ , p , q) = right-joined h _ r (put-right i b l p) q
put-right (true ∷ i)  b     (node h n l r) (_ , p , q) = right-joined h l _ p (put-right i b r q)

-- Only the key itself is changed.
put-member : (i j : ID) (b : Bool) (t : Index) → member j (put i b t) ≡ if (sameID j i) b (member j t)
put-member []          j           false none           = same-either (sameID j []) false
put-member (false ∷ i) j           false none           = same-either (sameID j (false ∷ i)) false
put-member (true ∷ i)  j           false none           = same-either (sameID j (true ∷ i)) false
put-member []          []          true  none           = refl
put-member []          (false ∷ j) true  none           = refl
put-member []          (true ∷ j)  true  none           = refl
put-member (false ∷ i) []          true  none           = refl
put-member (false ∷ i) (false ∷ j) true  none           = put-member i j true none
put-member (false ∷ i) (true ∷ j)  true  none           = refl
put-member (true ∷ i)  []          true  none           = refl
put-member (true ∷ i)  (false ∷ j) true  none           = refl
put-member (true ∷ i)  (true ∷ j)  true  none           = put-member i j true none
put-member []          []          b     (node h _ l r) = joined-here b l r
put-member []          (false ∷ j) b     (node h _ l r) = joined-left b l r j
put-member []          (true ∷ j)  b     (node h _ l r) = joined-right b l r j
put-member (false ∷ i) []          b     (node h _ l r) = joined-here h _ r
put-member (false ∷ i) (false ∷ j) b     (node h _ l r) = trans (joined-left h _ r j) (put-member i j b l)
put-member (false ∷ i) (true ∷ j)  b     (node h _ l r) = joined-right h (put i b l) r j
put-member (true ∷ i)  []          b     (node h _ l r) = joined-here h l _
put-member (true ∷ i)  (false ∷ j) b     (node h _ l r) = joined-left h l (put i b r) j
put-member (true ∷ i)  (true ∷ j)  b     (node h _ l r) = trans (joined-right h l _ j) (put-member i j b r)

-- To close an open key takes one off the number.
private
  +-suc : (a b : Nat) → a + suc b ≡ suc (a + b)
  +-suc zero    b = refl
  +-suc (suc a) b = cong suc (+-suc a b)

put-count : (i : ID) (t : Index) → Right t → member i t ≡ true → count t ≡ suc (count (put i false t))
put-count []          (node h n l r)    (e , _)     m = trans e (cong (λ b → one-if b + (count l + count r)) m)
put-count []          none              _           ()
put-count (false ∷ i) none              _           ()
put-count (true ∷ i)  none              _           ()
put-count (false ∷ i) (node h n l r)    (e , p , q) m = trans e (trans (cong (λ a → one-if h + (a + count r)) (put-count i l p m)) (trans (+-suc (one-if h) _) (cong suc (sym (count-joined h (put i false l) r)))))
put-count (true ∷ i)  (node h n l r)    (e , p , q) m = trans e (trans (cong (λ a → one-if h + (count l + a)) (put-count i r q m)) (trans (cong (one-if h +_) (+-suc (count l) _)) (trans (+-suc (one-if h) _) (cong suc (sym (count-joined h l (put i false r)))))))

------------------------------------------------------------------------
-- What an index stands for: the requested keys outside a set

requested : (m : Nat) → Keys m → ID → Bool
requested zero    _        j = false
requested (suc m) (i , is) j = sameID j i || requested m is j

without : Bool → Bool → Bool
without a true  = false
without a false = a

Stands : (m : Nat) → Keys m → (ID → Bool) → Index → Set
Stands m ws s t = Right t × ((j : ID) → member j t ≡ without (requested m ws j) (s j))

private
  true≢false : true ≡ false → ⊥
  true≢false ()

  no-member : (t : Index) → Right t → ((j : ID) → member j t ≡ false) → count t ≡ 0
  no-member none           p           h = refl
  no-member (node h n l r) (e , p , q) f = trans e (trans (cong (λ b → one-if b + (count l + count r)) (f [])) (sum (no-member l p λ j → f (false ∷ j)) (no-member r q λ j → f (true ∷ j))))
    where
    sum : {a b : Nat} → a ≡ 0 → b ≡ 0 → a + b ≡ 0
    sum refl refl = refl

  -- A key that is shut already may be left out of the request.
  drop-shut : (c a s : Bool) → (c ≡ true → s ≡ true) → without (c || a) s ≡ without a s
  drop-shut true  a true  h = refl
  drop-shut true  a false h = ⊥-elim (true≢false (sym (h refl)))
  drop-shut false a s     h = refl

  drop-new : (c a s : Bool) → if c false (without (c || a) s) ≡ without a (c || s)
  drop-new true  a s = refl
  drop-new false a s = refl

-- The number depends on the set only, not on how the index was made.
stands-count : (m : Nat) (ws : Keys m) (s : ID → Bool) (t : Index) → Stands m ws s t → count t ≡ length (open-keys m s ws)
stands-count zero    _        s t (p , h) = no-member t p λ j → trans (h j) (nothing-left (s j))
  where
  nothing-left : (b : Bool) → without false b ≡ false
  nothing-left true  = refl
  nothing-left false = refl
stands-count (suc m) (i , is) s t (p , h) = go (s i) refl
  where
  go : (b : Bool) → s i ≡ b → count t ≡ length (open-keysC b m s i is)
  go true  e = stands-count m is s t (p , λ j → trans (h j) (drop-shut (sameID j i) (requested m is j) (s j) λ q → trans (cong s (sameID-sound j i q)) e))
  go false e = trans (put-count i t p (trans (h i) (trans (cong (without _) e) (cong (_|| requested m is i) (sameID-self i)))))
    (cong suc (stands-count m is (λ j → sameID j i || s j) (put i false t) (put-right i false t p
      , λ j → trans (put-member i j false t) (trans (cong (if (sameID j i) false) (h j)) (drop-new (sameID j i) (requested m is j) (s j))))))

------------------------------------------------------------------------
-- 1. The start

private
  name-right : (m : Nat) (ws : Keys m) → Right (name m ws none)
  name-right zero    _        = tt
  name-right (suc m) (i , is) = put-right i true _ (name-right m is)

  name-member : (m : Nat) (ws : Keys m) (j : ID) → member j (name m ws none) ≡ requested m ws j
  name-member zero    _        j = refl
  name-member (suc m) (i , is) j = trans (put-member i j true (name m is none)) (trans (cong (if (sameID j i) true) (name-member m is j)) (or-is (sameID j i) (requested m is j)))
    where
    or-is : (a b : Bool) → if a true b ≡ (a || b)
    or-is true  b = refl
    or-is false b = refl

  more-shut : (c a s : Bool) → if c false (without a s) ≡ without a (c || s)
  more-shut true  a s = refl
  more-shut false a s = refl

-- One draw, of any key and with either bit
Tracks : (m : Nat) → Keys m → Decisions → Index → Set
Tracks m ws δ t = Stands m ws (shut δ) t

draw : (m : Nat) (ws : Keys m) (δ : Decisions) (i : ID) (b : Bool) (t : Index) → Tracks m ws δ t → Tracks m ws ((i , b) ∷ δ) (put i false t)
draw m ws δ i b t (p , h) = put-right i false t p , λ j →
  trans (put-member i j false t) (trans (cong (if (sameID j i) false) (h j)) (trans (more-shut (sameID j i) (requested m ws j) (shut δ j)) (cong (without (requested m ws j)) (sym (shut-more i b δ j)))))

tracks-start : (m : Nat) (ws : Keys m) (δ : Decisions) → Tracks m ws δ (start m ws δ)
tracks-start m ws []            = name-right m ws , name-member m ws
tracks-start m ws ((i , b) ∷ δ) = draw m ws δ i b (start m ws δ) (tracks-start m ws δ)

tracks-need : (m : Nat) (ws : Keys m) (δ : Decisions) (t : Index) → Tracks m ws δ t → count t ≡ need m δ ws
tracks-need m ws δ t = stands-count m ws (shut δ) t

start-need : (m : Nat) (ws : Keys m) (δ : Decisions) → count (start m ws δ) ≡ need m δ ws
start-need m ws δ = tracks-need m ws δ (start m ws δ) (tracks-start m ws δ)

------------------------------------------------------------------------
-- 2. Along CA20C's routes: each end with the open keys that its route left

along : (δ : Decisions) → List (End A) → (m : Nat) → Keys m → List (Kind A × Nat)
along δ es m ws = map (λ e → snd e , need m (follow δ (fst e)) ws) es

private
  two : {xs xs′ ys ys′ : List A} → xs ≡ xs′ → ys ≡ ys′ → xs ++ ys ≡ xs′ ++ ys′
  two refl refl = refl

  along-split : (m : Nat) (ws : Keys m) (δ : Decisions) (i : ID) (es fs : List (End A))
              → along δ (map (step i false) es ++ map (step i true) fs) m ws ≡ along ((i , false) ∷ δ) es m ws ++ along ((i , true) ∷ δ) fs m ws
  along-split m ws δ i []       []       = refl
  along-split m ws δ i []       (f ∷ fs) = cong ((snd f , need m (follow ((i , true) ∷ δ) (fst f)) ws) ∷_) (along-split m ws δ i [] fs)
  along-split m ws δ i (e ∷ es) fs       = cong ((snd e , need m (follow ((i , false) ∷ δ) (fst e)) ws) ∷_) (along-split m ws δ i es fs)

  one : (m : Nat) (ws : Keys m) (δ : Decisions) (t : Index) → Tracks m ws δ t → (k : Kind A) → _≡_ {A = List (Kind A × Nat)} ((k , count t) ∷ []) ((k , need m δ ws) ∷ [])
  one m ws δ t h k = cong (λ n → (k , n) ∷ []) (tracks-need m ws δ t h)

left-open-is : (m : Nat) (ws : Keys m) (f : Nat) (δ : Decisions) (t : Index) (p : Tree A) → Tracks m ws δ t → left-open f δ t p ≡ along δ (ends f δ p) m ws
left-open-is m ws f δ t (ret v)        h = one m ws δ t h _
left-open-is m ws f δ t fail           h = one m ws δ t h _
left-open-is {A} m ws f δ t (choice i l r) h = go (decided i δ) f
  where
  go : (c : Maybe Bool) (f : Nat) → left-openC c f δ t i l r ≡ along δ (endsC c f δ i l r) m ws
  go (just false) f       = left-open-is m ws f δ t l h
  go (just true)  f       = left-open-is m ws f δ t r h
  go nothing      zero    = one m ws δ t h _
  go nothing      (suc f) = trans (two (left-open-is m ws f _ _ l (draw m ws δ i false t h)) (left-open-is m ws f _ _ r (draw m ws δ i true t h)))
    (sym (along-split m ws δ i (ends f _ l) (ends f _ r)))

-- From the request on
weighed : (m : Nat) (ws : Keys m) (f : Nat) (δ : Decisions) (p : Tree A) → left-open f δ (start m ws δ) p ≡ along δ (ends f δ p) m ws
weighed m ws f δ p = left-open-is m ws f δ (start m ws δ) p (tracks-start m ws δ)
