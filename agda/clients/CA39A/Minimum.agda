{-# OPTIONS --safe --cubical-compatible #-}

module CA39A.Minimum where

open import Agda.Builtin.Nat using (_-_; _==_)
open import Kics.Base
open import Kics.Bag using (sym; trans; cong; subst)
open import Kics.Runtime using (_≤_)
open import CA35B.Depths
open import CA35B.Language using (Condition; Fits; Named; names?; less; back; ≤-self)
open import CA39A.Depth
open import CA39A.Count

record Minimum (H : Condition) (b : Nat) : Set where
  constructor result
  field
    superset : Condition
    names : Named superset b
    guards : Guards
    correct : On b (apply guards superset) H
    least : (M : Condition) (f d : Draw) → Fits M b f d → (gs : Guards) →
      On b (apply gs M) H → len guards ≤ len gs
open Minimum public

name : (P : Condition) (b : Nat) (f d : Draw) → Fits P b f d → Named P b
name P b f d fit with names? P b
... | inl n = n
... | inr no = ⊥-elim (no f d fit)

first : (P : Nat → Bool) (b x : Nat) → x ≤ b → P x ≡ true →
  Σ Draw λ f → (i : Nat) → i ≤ b → row f b i ≡ P i
first P b x l h = let f , g = one-draw (λ j → P (b - j)) b (b - x) (less b x)
                       (trans (cong P (back b x l)) h)
  in f , λ i r → trans (g (b - i) (less b i)) (cong P (back b i r))

closure : Nat → Condition → Condition
closure b H x y = active H x && row (best b H) x y

contains : (b : Nat) (H : Condition) → Contains b (closure b H) H
contains b H x y l r h = both-true (hit H x y r h) (covers b H x l y r h)

-- An arbitrary covering draw may retain inactive branches too.
lower : (b : Nat) (H M : Condition) (f d : Draw) → Fits M b f d → Contains b M H →
  total b (closure b H) ≤ total b M
lower b H M f d fit h = mono b (λ x → mass (closure b H x) x) (λ x → mass (M x) x) compare
  where
  both : (x y : Nat) → x ≤ b → y ≤ x → H x y ≡ true → (row f b x && row d x y) ≡ true
  both x y l r e = trans (fit x y l r) (h x y l r e)

  family : Covers b H d
  family x l y r e = and-right (row f b x) _ (both x y l r e)

  compare : (x : Nat) → x ≤ b → mass (closure b H x) x ≤ mass (M x) x
  compare x l with active H x in a
  ... | false rewrite zeroes x = tt
  ... | true = subst (size (best b H) x ≤_) equality (minimum-row b H d family x l)
    where
    present : row f b x ≡ true
    present = let y , r , e = witness H x a in and-left (row f b x) _ (both x y l r e)
    equality : size d x ≡ mass (M x) x
    equality = same x _ _ λ y r → cong bit
      (trans (cong (_&& row d x y) (sym present)) (fit x y l r))

nonempty : (H : Condition) (b x : Nat) → x ≤ b → active H x ≡ true → Minimum H b
nonempty H b x l e = result P (name P b f (best b H) fit) gs (exactly b P H incl) minimal
  where
  P = closure b H
  incl = contains b H
  gs = list-of b (extra P H)
  draw = first (active H) b x l e
  f = fst draw
  fit : Fits P b f (best b H)
  fit i j r s = cong (_&& row (best b H) i j) (snd draw i r)

  minimal : (M : Condition) (u d : Draw) → Fits M b u d → (ts : Guards) →
    On b (apply ts M) H → len gs ≤ len ts
  minimal M u d m ts h rewrite length-of b (extra P H) = cancel (total b (extra P H)) (len ts) (total b H)
    (subst (_≤ (len ts + total b H)) (partition b P H incl)
      (below (total b P) (total b M) (len ts + total b H) (lower b H M u d m sub) (many b M H ts h)))
    where
    sub : Contains b M H
    sub i j r s p = fst (kept ts M i j (trans (h i j r s) p))

empty : (H : Condition) (b : Nat) → ((x : Nat) → x ≤ b → active H x ≡ false) → Minimum H b
empty H b none = result P (name P b f f fit) ((0 , 0) ∷ []) ok minimal
  where
  P : Condition
  P x y = x == 0
  draw = first (_== 0) b 0 tt refl
  f = fst draw
  fit : Fits P b f f
  fit zero zero l r rewrite snd draw 0 l = refl
  fit (suc i) j l r rewrite snd draw (suc i) l = refl

  absent : (x y : Nat) → x ≤ b → y ≤ x → H x y ≡ false
  absent x y l r with H x y in a
  ... | false = refl
  ... | true = never (hit H x y r a) (none x l)

  ok : On b (cut (0 , 0) P) H
  ok zero zero l r = sym (absent 0 0 l r)
  ok (suc i) j l r = sym (absent (suc i) j l r)

  minimal : (M : Condition) (u d : Draw) → Fits M b u d → (ts : Guards) →
    On b (apply ts M) H → 1 ≤ len ts
  minimal M u d m (_ ∷ ts) h = tt
  minimal M u d m [] h = never (both-true a c) (trans (m i j l r) (trans (h i j l r) (absent i j l r)))
    where
    give : (v : Draw) (n : Nat) → Σ Nat λ i → (i ≤ n) × (row v n i ≡ true)
    give v n = let k , p , q = gives v n in n - k , less n k , trans (cong (keeps v n) (back n k p)) q
    i = fst (give u b)
    l = fst (snd (give u b))
    a = snd (snd (give u b))
    j = fst (give d i)
    r = fst (snd (give d i))
    c = snd (snd (give d i))

minimum : (H : Condition) (b : Nat) → Minimum H b
minimum H b with some b (active H)
... | inl (x , l , h) = nonempty H b x l h
... | inr none = empty H b none
