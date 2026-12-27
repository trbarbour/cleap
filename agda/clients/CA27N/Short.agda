{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA27N, a short history: only the decisions on names of the second tree, sorted by name. The
-- making of a record gets this one in the place of the whole history. So the names that it reads are
-- looked up in a short list. Two histories with the same decisions on these names have the same
-- short one, in whatever order the decisions came.
module CA27N.Short where

open import Kics.Base
open import Kics.Bag using (sym ; trans ; cong ; subst)
open import Kics.Runtime
open import Link.States using (sameID-true)
open import CA10D.Agreement using (newest ; decided-newest)
open import CA13I.Keys using (keys ; Agree ; both-extended)
open import CA22K.Condition using (unseen)
open import CA24N.Reuse using (Notes)

private variable
  B : Set

------------------------------------------------------------------------
-- An order of names. A name comes before itself.

before : ID → ID → Bool
before []          j           = true
before (_ ∷ _)     []          = false
before (false ∷ i) (false ∷ j) = before i j
before (false ∷ i) (true ∷ j)  = true
before (true ∷ i)  (false ∷ j) = false
before (true ∷ i)  (true ∷ j)  = before i j

private
  not-both : {c : Bool} → c ≡ true → c ≡ false → ⊥
  not-both refl ()

  before-itself : (i j : ID) → sameID i j ≡ true → before i j ≡ true
  before-itself []          j           e = refl
  before-itself (false ∷ i) []          ()
  before-itself (true ∷ i)  []          ()
  before-itself (false ∷ i) (false ∷ j) e = before-itself i j e
  before-itself (false ∷ i) (true ∷ j)  e = refl
  before-itself (true ∷ i)  (false ∷ j) ()
  before-itself (true ∷ i)  (true ∷ j)  e = before-itself i j e

  one-of-them : (i j : ID) → before i j ≡ false → before j i ≡ true
  one-of-them []          j           ()
  one-of-them (_ ∷ _)     []          e = refl
  one-of-them (false ∷ i) (false ∷ j) e = one-of-them i j e
  one-of-them (false ∷ i) (true ∷ j)  ()
  one-of-them (true ∷ i)  (false ∷ j) e = refl
  one-of-them (true ∷ i)  (true ∷ j)  e = one-of-them i j e

  only-itself : (i j : ID) → before i j ≡ true → before j i ≡ true → sameID i j ≡ true
  only-itself []          []          p q = refl
  only-itself []          (_ ∷ _)     p ()
  only-itself (_ ∷ _)     []          ()
  only-itself (false ∷ i) (false ∷ j) p q = only-itself i j p q
  only-itself (false ∷ i) (true ∷ j)  p ()
  only-itself (true ∷ i)  (false ∷ j) ()
  only-itself (true ∷ i)  (true ∷ j)  p q = only-itself i j p q

  in-between : (i j k : ID) → before i j ≡ true → before j k ≡ true → before i k ≡ true
  in-between []          j           k           p q = refl
  in-between (_ ∷ _)     []          k           ()
  in-between (_ ∷ _)     (_ ∷ _)     []          p ()
  in-between (false ∷ i) (false ∷ j) (false ∷ k) p q = in-between i j k p q
  in-between (false ∷ i) (false ∷ j) (true ∷ k)  p q = refl
  in-between (false ∷ i) (true ∷ j)  (false ∷ k) p ()
  in-between (false ∷ i) (true ∷ j)  (true ∷ k)  p q = refl
  in-between (true ∷ i)  (false ∷ j) (_ ∷ k)     ()
  in-between (true ∷ i)  (true ∷ j)  (false ∷ k) p ()
  in-between (true ∷ i)  (true ∷ j)  (true ∷ k)  p q = in-between i j k p q

------------------------------------------------------------------------
-- One more decision goes to its place.

put-in  : ID → Bool → Decisions → Decisions
put-inB : Bool → ID → Bool → ID → Bool → Decisions → Decisions
put-in i b []            = (i , b) ∷ []
put-in i b ((j , c) ∷ σ) = put-inB (before i j) i b j c σ
put-inB true  i b j c σ = (i , b) ∷ (j , c) ∷ σ
put-inB false i b j c σ = (j , c) ∷ put-in i b σ

-- It answers as if the decision stood in front.
put-in-right : (i : ID) (b : Bool) (σ : Decisions) (k : ID) → decided k (put-in i b σ) ≡ decided k ((i , b) ∷ σ)
put-in-right i b []            k = refl
put-in-right i b ((j , c) ∷ σ) k = by (before i j) refl
  where
  swap : (s t : Bool) (m : Maybe Bool) → (s ≡ true → t ≡ true → ⊥) → newest s c (newest t b m) ≡ newest t b (newest s c m)
  swap true  true  m no = ⊥-elim (no refl refl)
  swap true  false m no = refl
  swap false true  m no = refl
  swap false false m no = refl
  by : (d : Bool) → before i j ≡ d → decided k (put-inB d i b j c σ) ≡ decided k ((i , b) ∷ (j , c) ∷ σ)
  by true  _ = refl
  by false e = trans (decided-newest j c (put-in i b σ) k) (trans (cong (newest (sameID k j) c) (trans (put-in-right i b σ k) (decided-newest i b σ k)))
    (trans (swap (sameID k j) (sameID k i) (decided k σ) λ p q → not-both (before-itself i j (subst (λ x → sameID x j ≡ true) (sameID-true k i q) p)) e)
      (sym (trans (decided-newest i b ((j , c) ∷ σ) k) (cong (newest (sameID k i) b) (decided-newest j c σ k))))))

-- TWO NAMES IN EITHER ORDER give the same list.
either-order : (i j : ID) (b c : Bool) (σ : Decisions) → sameID i j ≡ false → put-in i b (put-in j c σ) ≡ put-in j c (put-in i b σ)
either-order i j b c [] no = by (before i j) refl (before j i) refl
  where
  by : (d : Bool) → before i j ≡ d → (e : Bool) → before j i ≡ e → put-inB d i b j c [] ≡ put-inB e j c i b []
  by true  p true  q with not-both (only-itself i j p q) no
  ... | ()
  by true  p false q = refl
  by false p true  q = refl
  by false p false q with not-both (one-of-them i j p) q
  ... | ()
either-order i j b c ((k , a) ∷ σ) no = by (before i k) refl (before j k) refl
  where
  first-two : (d : Bool) → before i j ≡ d → (e : Bool) → before j i ≡ e → before i k ≡ true → before j k ≡ true
            → put-inB d i b j c ((k , a) ∷ σ) ≡ put-inB e j c i b ((k , a) ∷ σ)
  first-two true  p true  q _ _ with not-both (only-itself i j p q) no
  ... | ()
  first-two true  p false q _ y = cong ((i , b) ∷_) (cong (λ d → put-inB d j c k a σ) (sym y))
  first-two false p true  q x _ = cong ((j , c) ∷_) (cong (λ d → put-inB d i b k a σ) x)
  first-two false p false q _ _ with not-both (one-of-them i j p) q
  ... | ()
  behind : (x y : ID) → before x k ≡ true → before y k ≡ false → before y x ≡ false
  behind x y p q = go (before y x) refl
    where
    go : (d : Bool) → before y x ≡ d → d ≡ false
    go true  r with not-both (in-between y x k r p) q
    ... | ()
    go false r = refl
  by : (d : Bool) → before i k ≡ d → (e : Bool) → before j k ≡ e → put-in i b (put-inB e j c k a σ) ≡ put-in j c (put-inB d i b k a σ)
  by true  p true  q = first-two (before i j) refl (before j i) refl p q
  by true  p false q = trans (cong (λ d → put-inB d i b k a (put-in j c σ)) p)
    (sym (trans (cong (λ d → put-inB d j c i b ((k , a) ∷ σ)) (behind i j p q)) (cong ((i , b) ∷_) (cong (λ d → put-inB d j c k a σ) q))))
  by false p true  q = trans (cong (λ d → put-inB d i b j c ((k , a) ∷ σ)) (behind j i q p))
    (trans (cong ((j , c) ∷_) (cong (λ d → put-inB d i b k a σ) p)) (sym (cong (λ d → put-inB d j c k a (put-in i b σ)) q)))
  by false p false q = trans (cong (λ d → put-inB d i b k a (put-in j c σ)) p)
    (trans (cong ((k , a) ∷_) (either-order i j b c σ no)) (sym (cong (λ d → put-inB d j c k a (put-in i b σ)) q)))

------------------------------------------------------------------------
-- The short history answers for the whole one on the names of the second tree.

put-if : Bool → ID → Bool → Decisions → Decisions
put-if true  i b σ = put-in i b σ
put-if false i b σ = σ

private
  through-agree : (ks : List ID) {δ ε ζ : Decisions} → ((k : ID) → decided k δ ≡ decided k ε) → Agree ks ε ζ → Agree ks δ ζ
  through-agree []       e a       = tt
  through-agree (k ∷ ks) e (p , a) = trans (e k) p , through-agree ks e a

one-more : (u : Tree B) (relevant : ID → Bool) → Notes relevant u → (i : ID) (b : Bool) {σ ε : Decisions} → Agree (keys u) σ ε
         → Agree (keys u) (put-if (relevant i) i b σ) ((i , b) ∷ ε)
one-more u relevant all i b {σ} {ε} a = by (relevant i) refl
  where
  by : (c : Bool) → relevant i ≡ c → Agree (keys u) (put-if c i b σ) ((i , b) ∷ ε)
  by true  _ = through-agree (keys u) (put-in-right i b σ) (both-extended (keys u) i b a)
  by false q = unseen σ u i b (λ o → not-both (all i o) q) a

-- The caller's decisions, from the oldest one on
short : (ID → Bool) → Decisions → Decisions
short relevant []            = []
short relevant ((i , b) ∷ δ) = put-if (relevant i) i b (short relevant δ)

short-right : (u : Tree B) (relevant : ID → Bool) → Notes relevant u → (δ : Decisions) → Agree (keys u) (short relevant δ) δ
short-right u relevant all []            = none (keys u)
  where
  none : (ks : List ID) → Agree ks [] []
  none []       = tt
  none (_ ∷ ks) = refl , none ks
short-right u relevant all ((i , b) ∷ δ) = one-more u relevant all i b (short-right u relevant all δ)
