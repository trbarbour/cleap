{-# OPTIONS --safe --cubical-compatible #-}

module CA39D.Right where

open import Kics.Base
open import Kics.Bag using (sym ; trans ; cong ; subst)
open import CA13H.Language using (Val ; Var ; _⇔_)
open import CA27F.Union using (Block ; joint ; tuples)
open import CA27F.Exact using (Shows ; joint-exact ; tuples-right ; shown ; shown-lists)
open import CA29D.Forest using (Family ; at)
open import CA37G.OfBlocks using (as-shown)
open import CA39D.Store

private variable
  j n : Nat

Same : Block j → Block j → Set
Same {j} x y = (v : Val j) → Shows x v ⇔ Shows y v

-- As in CA37G.OfBlocks.laws, use one listing for both images.
size-same : (x y : Block j) → Same x y → tuples x ≡ tuples y
size-same x y h = trans (sym (tuples-right x (shown x) (shown-lists x)))
  (tuples-right y (shown x) (fst (shown-lists x) , λ v →
    (λ m → fst (h v) (fst (snd (shown-lists x) v) m)) ,
    λ s → snd (snd (shown-lists x) v) (snd (h v) s)))

next : (x y z : Block j) → Same x y → Same (joint x z) (joint y z)
next x y z h v =
  (λ s → let a , b = fst (joint-exact x z v) s in snd (joint-exact y z v) (fst (h v) a , b)) ,
  λ s → let a , b = fst (joint-exact y z v) s in snd (joint-exact x z v) (snd (h v) a , b)

module _ (xs : Family (Block j) n) where
  open For xs

  record Valid (a b : Var n) (c : Pair) : Set where
    constructor valid
    field
      image : Same (fst c) (joint (at xs a) (at xs b))
      amount : snd c ≡ tuples (joint (at xs a) (at xs b))
    later : (z : Block j) → Same (joint (fst c) z) (joint (joint (at xs a) (at xs b)) z)
    later z = next _ _ z image
    later-count : (z : Block j) → tuples (joint (fst c) z) ≡ tuples (joint (joint (at xs a) (at xs b)) z)
    later-count z = size-same _ _ (later z)

  Good : (a b : Var n) → Hit a b → Set
  Good a b miss = ⊤
  Good a b (forward c _) = Valid a b c
  Good a b (backward c _) = Valid a b c

  sound : (a b : Var n) (h : Hit a b) → Good a b h
  sound a b miss = tt
  sound a b (forward c e) = valid (fst s) (snd s)
    where s = as-shown (joint (at xs a) (at xs b)) c e
  sound a b (backward c e) = valid same (trans (snd s) (size-same (joint y x) (joint x y) swap))
    where
    x = at xs a
    y = at xs b
    s = as-shown (joint y x) c e
    swap : Same (joint y x) (joint x y)
    swap v =
      (λ p → let r , l = fst (joint-exact y x v) p in snd (joint-exact x y v) (l , r)) ,
      λ p → let l , r = fst (joint-exact x y v) p in snd (joint-exact y x v) (r , l)
    same : Same (fst c) (joint x y)
    same v = (λ p → fst (swap v) (fst (fst s v) p)) , λ p → snd (fst s v) (snd (swap v) p)

  lookup-right : (a b : Var n) (es : List Entry) → Good a b (find a b es)
  lookup-right a b es = sound a b (find a b es)

-- Change representatives on both sides of a joint.
transport-joint : (x y z w : Block j) → Same x z → Same y w → Same (joint x y) (joint z w)
transport-joint x y z w l r v =
  (λ s → let a , b = fst (joint-exact x y v) s in snd (joint-exact z w v) (fst (l v) a , fst (r v) b)) ,
  λ s → let a , b = fst (joint-exact z w v) s in snd (joint-exact x y v) (snd (l v) a , snd (r v) b)

open import CA35F.Solved using (solve-block)
open import CA37G.Packed using (counted)
open import CA39D.Direct using (module Direct)

module Packed (xs : Family (Block j) n) (es : List (For.Entry xs)) where
  open For xs
  open Direct xs es using (use)
  record Supplies (x y : Block j) (c : Pair) : Set where
    constructor supplies
    field
      visible : Same (fst c) (joint x y)
      number : snd c ≡ tuples (joint x y)
    more : (z : Block j) → Same (joint (fst c) z) (joint (joint x y) z)
    more z = next _ _ z visible
    how-many : (z : Block j) → tuples (joint (fst c) z) ≡ tuples (joint (joint x y) z)
    how-many z = size-same _ _ (more z)

  module _ (a b : Var n) (c d : Pair)
           (l : counted (solve-block (at xs a)) ≡ just c)
           (r : counted (solve-block (at xs b)) ≡ just d) where
    private
      x = fst c
      y = fst d
      old = joint (at xs a) (at xs b)
      new = joint x y
      equiv : Same new old
      equiv = transport-joint x y _ _ (fst (as-shown (at xs a) c l)) (fst (as-shown (at xs b) d r))

      reuse : (z : Pair) → Valid xs a b z → Supplies x y z
      reuse z h = supplies
        (λ v → (λ p → snd (equiv v) (fst (Valid.image h v) p)) ,
          λ p → snd (Valid.image h v) (fst (equiv v) p))
        (trans (Valid.amount h) (sym (size-same new old equiv)))

    inject : {u v : Pair} → just u ≡ just v → u ≡ v
    inject {u} e = cong (λ { nothing → u ; (just z) → z }) e

    correct-use : (h : Hit a b) (z : Pair) → use h x y ≡ just z → Supplies x y z
    correct-use miss z e = supplies (fst s) (snd s)
      where s = as-shown new z e
    correct-use (forward z e) w eq = subst (Supplies x y) (inject eq) (reuse z (sound xs a b (forward z e)))
    correct-use (backward z e) w eq = subst (Supplies x y) (inject eq) (reuse z (sound xs a b (backward z e)))

    correct-find : (z : Pair) → use (find a b es) x y ≡ just z → Supplies x y z
    correct-find = correct-use (find a b es)
