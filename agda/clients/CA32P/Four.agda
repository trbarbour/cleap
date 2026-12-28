{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA32P, the theorem about numbers. For any four members that each show finitely many things:
--
--   the union, the six pairs and the four together  =  the four singles and the four triples.
--
-- Nothing is subtracted in it. Each side is a sum, so no step can fall below zero. For three
-- members it is CA28P's theorem, which is proved here for any members, because it is used twice:
-- for the first three, and for what these three share with the fourth.

module CA32P.Four where

open import Kics.Base
open import Kics.Bag using (Discrete ; sym ; trans ; cong)
open import CA13D.Arithmetic using (# ; _⊕_ ; arrange)
open import CA13H.Language using (_⇔_)
open import CA15C.Finite using (size)
open import CA28P.Lists using (Listing ; united ; either-and-both ; as-long)
open import CA29D.Exact using (in-common ; listing-as)

module General {A X : Set} (d : Discrete A) (Shows : X → A → Set) (listed : (x : X) → Σ (List A) (Listing d (Shows x)))
               (meet : X → X → X) (meet-exact : (x y : X) (a : A) → Shows (meet x y) a ⇔ (Shows x a × Shows y a))
               (number : X → Nat) (number-right : (x : X) (xs : List A) → Listing d (Shows x) xs → size xs ≡ number x) where

  private
    counted : (x : X) → size (fst (listed x)) ≡ number x
    counted x = number-right x (fst (listed x)) (snd (listed x))

    into : (x y : X) (v : A) → Shows x v → Shows y v → Shows (meet x y) v
    into x y v p q = snd (meet-exact x y v) (p , q)

    out : (x y : X) (v : A) → Shows (meet x y) v → Shows x v × Shows y v
    out x y v = fst (meet-exact x y v)

    plus : {a b c e : Nat} → a ≡ b → c ≡ e → a + c ≡ b + e
    plus refl refl = refl

  same-number : (x y : X) → ((v : A) → Shows x v ⇔ Shows y v) → number x ≡ number y
  same-number x y h = trans (sym (counted x)) (trans (as-long d (fst (listed x)) (fst (listed y)) (snd (listed x)) (snd (listed y)) h) (counted y))

  Any-of-three : X → X → X → A → Set
  Any-of-three x y z v = (Shows x v ⊎ Shows y v) ⊎ Shows z v

  three : (x y z : X) (us : List A) → Listing d (Any-of-three x y z) us →
          size us + ((number (meet x y) + number (meet x z)) + number (meet y z)) ≡ ((number x + number y) + number z) + number (meet (meet x y) z)
  three x y z us U = sums (size us) (size (fst V)) (size (fst W)) (number x) (number y) (number z) (number xy) (number xz) (number yz) (number t)
      (trans (either-and-both d (fst V) (fst L) us (fst W) (snd V) (snd L) U (snd W)) (cong (size (fst V) +_) (counted z)))
      (trans (cong (size (fst W) +_) (sym (counted t)))
        (trans (either-and-both d (fst (listed xz)) (fst (listed yz)) (fst W) (fst (listed t)) (snd (listed xz)) (snd (listed yz)) (listing-as d (fst W) parts (snd W)) (listing-as d (fst (listed t)) all-three (snd (listed t))))
          (plus (counted xz) (counted yz))))
      (trans (cong (size (fst V) +_) (sym (counted xy)))
        (trans (either-and-both d (fst (listed x)) (fst (listed y)) (fst V) (fst (listed xy)) (snd (listed x)) (snd (listed y)) (snd V) (listing-as d (fst (listed xy)) (meet-exact x y) (snd (listed xy)))) (plus (counted x) (counted y))))
    where
    xy = meet x y
    xz = meet x z
    yz = meet y z
    t  = meet xy z
    L  = listed z
    V : Σ (List A) (Listing d (λ v → Shows x v ⊎ Shows y v))
    V = united d (fst (listed x)) (fst (listed y)) (snd (listed x)) (snd (listed y))
    W : Σ (List A) (Listing d (λ v → (Shows x v ⊎ Shows y v) × Shows z v))
    W = in-common d (fst V) (fst L) (snd V) (snd L)

    parts : (v : A) → ((Shows x v ⊎ Shows y v) × Shows z v) ⇔ (Shows xz v ⊎ Shows yz v)
    parts v = (λ { (inl p , r) → inl (into x z v p r) ; (inr q , r) → inr (into y z v q r) })
            , λ { (inl s) → let p , r = out x z v s in inl p , r ; (inr s) → let q , r = out y z v s in inr q , r }

    all-three : (v : A) → Shows t v ⇔ (Shows xz v × Shows yz v)
    all-three v = (λ s → let s′ , r = out xy z v s ; p , q = out x y v s′ in into x z v p r , into y z v q r)
                , λ (s , s′) → let p , r = out x z v s ; q , _ = out y z v s′ in into xy z v (into x y v p q) r

    sums : (u v w a b c ab ac bc t : Nat) → u + w ≡ v + c → w + t ≡ ac + bc → v + ab ≡ a + b → u + ((ab + ac) + bc) ≡ ((a + b) + c) + t
    sums u v w a b c ab ac bc t e f g =
      trans (arrange (u ∷ ab ∷ ac ∷ bc ∷ []) (# 0 ⊕ ((# 1 ⊕ # 2) ⊕ # 3)) ((# 0 ⊕ # 1) ⊕ (# 2 ⊕ # 3)) refl)
      (trans (cong ((u + ab) +_) (sym f))
      (trans (arrange (u ∷ ab ∷ w ∷ t ∷ []) ((# 0 ⊕ # 1) ⊕ (# 2 ⊕ # 3)) ((# 0 ⊕ # 2) ⊕ (# 1 ⊕ # 3)) refl)
      (trans (cong (_+ (ab + t)) e)
      (trans (arrange (v ∷ c ∷ ab ∷ t ∷ []) ((# 0 ⊕ # 1) ⊕ (# 2 ⊕ # 3)) ((# 0 ⊕ # 2) ⊕ (# 1 ⊕ # 3)) refl)
      (trans (cong (_+ (c + t)) g)
             (arrange (a ∷ b ∷ c ∷ t ∷ []) ((# 0 ⊕ # 1) ⊕ (# 2 ⊕ # 3)) (((# 0 ⊕ # 1) ⊕ # 2) ⊕ # 3) refl))))))

  Any-of-four : X → X → X → X → A → Set
  Any-of-four w x y z v = Any-of-three w x y v ⊎ Shows z v

  -- In the order in which Escape.agda asks: pairs wx wy wz xy xz yz, triples wxy wxz wyz xyz
  four : (w x y z : X) (us : List A) → Listing d (Any-of-four w x y z) us →
         size us + ((number (meet w x) + (number (meet w y) + (number (meet w z) + (number (meet x y) + (number (meet x z) + number (meet y z)))))) + number (meet (meet (meet w x) y) z))
         ≡ (number w + (number x + (number y + number z))) + (number (meet (meet w x) y) + (number (meet (meet w x) z) + (number (meet (meet w y) z) + number (meet (meet x y) z))))
  four w x y z us U = sums (size us) (size (fst V)) (size (fst S))
      (number w) (number x) (number y) (number z) (number (meet w x)) (number (meet w y)) (number wz) (number (meet x y)) (number xz) (number yz)
      (number (meet (meet w x) y)) (number (meet (meet w x) z)) (number (meet (meet w y) z)) (number (meet (meet x y) z)) (number (meet (meet (meet w x) y) z))
      (trans (either-and-both d (fst V) (fst (listed z)) us (fst S) (snd V) (snd (listed z)) U (snd S)) (cong (size (fst V) +_) (counted z)))
      (three w x y (fst V) (snd V))
      (trans (cong (size (fst S) +_) (sym (plus (plus (with-z w x) (with-z w y)) (with-z x y))))
        (trans (three wz xz yz (fst S) (listing-as d (fst S) parts (snd S))) (cong (((number wz + number xz) + number yz) +_) all-of)))
    where
    wz = meet w z
    xz = meet x z
    yz = meet y z
    V : Σ (List A) (Listing d (Any-of-three w x y))
    V = united d (fst first-two) (fst (listed y)) (snd first-two) (snd (listed y))
      where
      first-two = united d (fst (listed w)) (fst (listed x)) (snd (listed w)) (snd (listed x))
    S : Σ (List A) (Listing d (λ v → Any-of-three w x y v × Shows z v))
    S = in-common d (fst V) (fst (listed z)) (snd V) (snd (listed z))

    parts : (v : A) → (Any-of-three w x y v × Shows z v) ⇔ Any-of-three wz xz yz v
    parts v = (λ { (inl (inl p) , r) → inl (inl (into w z v p r)) ; (inl (inr p) , r) → inl (inr (into x z v p r)) ; (inr p , r) → inr (into y z v p r) })
            , λ { (inl (inl s)) → let p , r = out w z v s in inl (inl p) , r ; (inl (inr s)) → let p , r = out x z v s in inl (inr p) , r ; (inr s) → let p , r = out y z v s in inr p , r }

    with-z : (x y : X) → number (meet (meet x z) (meet y z)) ≡ number (meet (meet x y) z)
    with-z x y = same-number (meet (meet x z) (meet y z)) (meet (meet x y) z) λ v →
        (λ s → let s′ , t = out (meet x z) (meet y z) v s ; p , r = out x z v s′ ; q , _ = out y z v t in into (meet x y) z v (into x y v p q) r)
      , λ s → let s′ , r = out (meet x y) z v s ; p , q = out x y v s′ in into (meet x z) (meet y z) v (into x z v p r) (into y z v q r)

    all-of : number (meet (meet wz xz) yz) ≡ number (meet (meet (meet w x) y) z)
    all-of = same-number (meet (meet wz xz) yz) (meet (meet (meet w x) y) z) λ v →
        (λ s → let s′ , t = out (meet wz xz) yz v s ; a , b = out wz xz v s′ ; p , r = out w z v a ; q , _ = out x z v b ; o , _ = out y z v t
               in into (meet (meet w x) y) z v (into (meet w x) y v (into w x v p q) o) r)
      , λ s → let s′ , r = out (meet (meet w x) y) z v s ; t , o = out (meet w x) y v s′ ; p , q = out w x v t
              in into (meet wz xz) yz v (into wz xz v (into w z v p r) (into x z v q r)) (into y z v o r)

    sums : (u v s w x y z wx wy wz xy xz yz wxy wxz wyz xyz f : Nat) →
           u + s ≡ v + z → v + ((wx + wy) + xy) ≡ ((w + x) + y) + wxy → s + ((wxz + wyz) + xyz) ≡ ((wz + xz) + yz) + f →
           u + ((wx + (wy + (wz + (xy + (xz + yz))))) + f) ≡ (w + (x + (y + z))) + (wxy + (wxz + (wyz + xyz)))
    sums u v s w x y z wx wy wz xy xz yz wxy wxz wyz xyz f e g h =
      trans (arrange (u ∷ wx ∷ wy ∷ wz ∷ xy ∷ xz ∷ yz ∷ f ∷ []) (# 0 ⊕ ((# 1 ⊕ (# 2 ⊕ (# 3 ⊕ (# 4 ⊕ (# 5 ⊕ # 6))))) ⊕ # 7)) ((# 0 ⊕ ((# 1 ⊕ # 2) ⊕ # 4)) ⊕ (((# 3 ⊕ # 5) ⊕ # 6) ⊕ # 7)) refl)
      (trans (cong ((u + ((wx + wy) + xy)) +_) (sym h))
      (trans (arrange (u ∷ (wx + wy) + xy ∷ s ∷ (wxz + wyz) + xyz ∷ []) ((# 0 ⊕ # 1) ⊕ (# 2 ⊕ # 3)) ((# 0 ⊕ # 2) ⊕ (# 1 ⊕ # 3)) refl)
      (trans (cong (_+ (((wx + wy) + xy) + ((wxz + wyz) + xyz))) e)
      (trans (arrange (v ∷ z ∷ (wx + wy) + xy ∷ (wxz + wyz) + xyz ∷ []) ((# 0 ⊕ # 1) ⊕ (# 2 ⊕ # 3)) ((# 0 ⊕ # 2) ⊕ (# 1 ⊕ # 3)) refl)
      (trans (cong (_+ (z + ((wxz + wyz) + xyz))) g)
             (arrange (w ∷ x ∷ y ∷ wxy ∷ z ∷ wxz ∷ wyz ∷ xyz ∷ []) ((((# 0 ⊕ # 1) ⊕ # 2) ⊕ # 3) ⊕ (# 4 ⊕ ((# 5 ⊕ # 6) ⊕ # 7))) ((# 0 ⊕ (# 1 ⊕ (# 2 ⊕ # 4))) ⊕ (# 3 ⊕ (# 5 ⊕ (# 6 ⊕ # 7)))) refl))))))
