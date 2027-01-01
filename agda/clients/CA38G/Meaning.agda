{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA38G, what the choices say about the blocks that the work began with, for any members that obey the laws of `CA37G.Right`. `shown k v`: the block
-- with number k shows v. A member with the choice p shows what all blocks of p show. The tagged solve obeys the same laws with that addition (`laws-tagged`),
-- so the theorems of CA37G carry it through the whole work, and each number in the log is right for its choice (`log-numbers`).
module CA38G.Meaning where

open import Kics.Base
open import Kics.Bag using (sym ; trans ; cong ; subst)
open import CA23F.Numbers using (+-zero ; +-suc)
open import CA37G.Right
open import CA37G.Walk
open import CA38G.Labelled
open import CA38G.Labels

module Meaning {A : Set} (shown : Nat → A → Bool) where

  if-in : Bool → Bool → Bool
  if-in true  q = q
  if-in false q = true

  -- From block k on, all blocks of the choice show v.
  from-on : Nat → Choice → A → Bool
  from-on k []       v = true
  from-on k (b ∷ bs) v = and (if-in b (shown k v)) (from-on (suc k) bs v)

  all-show : Choice → A → Bool
  all-show = from-on 0

  private
    and-true : (p : Bool) → p ≡ and p true
    and-true true  = refl
    and-true false = refl

    both-here : (b c s p q : Bool) → and (if-in (b || c) s) (and q p) ≡ and (and (if-in c s) q) (and (if-in b s) p)
    both-here true  true  true  p q = refl
    both-here true  true  false p q = refl
    both-here true  false true  p q = refl
    both-here true  false false p true  = refl
    both-here true  false false p false = refl
    both-here false true  true  p q = refl
    both-here false true  false p q = refl
    both-here false false s     p q = refl

  show-both : (k : Nat) (p q : Choice) (v : A) → from-on k (both p q) v ≡ and (from-on k q v) (from-on k p v)
  show-both k []      q       v = and-true (from-on k q v)
  show-both k (b ∷ p) []      v = refl
  show-both k (b ∷ p) (c ∷ q) v = trans (cong (and (if-in (b || c) (shown k v))) (show-both (suc k) p q v)) (both-here b c (shown k v) (from-on (suc k) p v) (from-on (suc k) q v))

  show-only : (k i : Nat) (v : A) → from-on k (only i) v ≡ shown (k + i) v
  show-only k zero    v = trans (sym (and-true (shown k v))) (cong (λ n → shown n v) (sym (+-zero k)))
  show-only k (suc i) v = trans (show-only (suc k) i v) (cong (λ n → shown n v) (sym (+-suc k i)))

  -- What `all-show` says, in words
  all-show-means : (p : Choice) (v : A) → all-show p v ≡ true → (i : Nat) → at i p ≡ true → shown i v ≡ true
  all-show-means p v = along 0 p
    where
    along : (k : Nat) (p : Choice) → from-on k p v ≡ true → (i : Nat) → at i p ≡ true → shown (k + i) v ≡ true
    along k []         e i       ()
    along k (true ∷ p) e zero    _ = trans (cong (λ n → shown n v) (+-zero k)) (fst (both-true (shown k v) _ e))
    along k (b ∷ p)    e (suc i) m = trans (cong (λ n → shown n v) (+-suc k i)) (along (suc k) p (snd (both-true (if-in b (shown k v)) _ e)) i m)

  means-all-show : (p : Choice) (v : A) → ((i : Nat) → at i p ≡ true → shown i v ≡ true) → all-show p v ≡ true
  means-all-show p v = along 0 p
    where
    here : (b s : Bool) → (b ≡ true → s ≡ true) → if-in b s ≡ true
    here true  s h = h refl
    here false s h = refl
    two : {p q : Bool} → p ≡ true → q ≡ true → and p q ≡ true
    two refl refl = refl
    along : (k : Nat) (p : Choice) → ((i : Nat) → at i p ≡ true → shown (k + i) v ≡ true) → from-on k p v ≡ true
    along k []      h = refl
    along k (b ∷ p) h = two (here b (shown k v) λ e → trans (cong (λ n → shown n v) (sym (+-zero k))) (h 0 e)) (along (suc k) p λ i m → trans (cong (λ n → shown n v) (sym (+-suc k i))) (h (suc i) m))

  module _ {X : Set} (all : List A) (χ : X → A → Bool) (meet : X → X → Maybe (X × Nat)) {Fine : X × Nat → Set} (laws : Laws all χ meet Fine) where
    open Tagged meet
    open Counting all χ
    open Laws laws

    χ-tagged : X × Tag → A → Bool
    χ-tagged (x , t) = χ x

    Right-choice : T.Member → Set
    Right-choice m = Fine (bare m) × ((v : A) → χ-tagged (fst m) v ≡ all-show (made (tag-of m)) v)

    private
      solved : (a b : T.Member) → Right-choice a → Right-choice b → (c : T.Member) → tagged-meet (fst a) (fst b) ≡ just c →
               Right-choice c × ((v : A) → χ-tagged (fst c) v ≡ and (χ-tagged (fst b) v) (χ-tagged (fst a) v))
      solved a@((x , p) , _) b@((y , q) , _) (ga , ca) (gb , cb) c e = by (meet x y) refl e
        where
        by : (r : Maybe (X × Nat)) → meet x y ≡ r → with-tag (join-tags p q) r ≡ just c → Right-choice c × ((v : A) → χ-tagged (fst c) v ≡ and (χ y v) (χ x v))
        by nothing  i ()
        by (just z) i f = subst (λ c → Right-choice c × ((v : A) → χ-tagged (fst c) v ≡ and (χ y v) (χ x v))) (just-same f)
          ((fst S , λ v → trans (snd S v) (trans (two (cb v) (ca v)) (sym (show-both 0 (made p) (made q) v)))) , snd S)
          where
          S = in-both (bare a) (bare b) z ga gb i
          two : {p q r s : Bool} → p ≡ r → q ≡ s → and p q ≡ and r s
          two refl refl = refl
          just-same : {B : Set} {x y : B} → just x ≡ just y → x ≡ y
          just-same {x = x} e = cong (λ { (just z) → z ; nothing → x }) e

      unsolved : (a b : T.Member) → Right-choice a → Right-choice b → tagged-meet (fst a) (fst b) ≡ nothing → (v : A) → and (χ-tagged (fst b) v) (χ-tagged (fst a) v) ≡ false
      unsolved a@((x , p) , _) b@((y , q) , _) (ga , _) (gb , _) e = by (meet x y) refl e
        where
        by : (r : Maybe (X × Nat)) → meet x y ≡ r → with-tag (join-tags p q) r ≡ nothing → (v : A) → and (χ y v) (χ x v) ≡ false
        by nothing  i f = nothing-in-both (bare a) (bare b) ga gb i
        by (just z) i ()

    laws-tagged : Laws all χ-tagged tagged-meet Right-choice
    laws-tagged = record { number = λ m (g , _) → number (bare m) g ; nothing-in-both = unsolved ; in-both = λ a b c ga gb e → solved a b ga gb c e }

    open Theorems all χ-tagged tagged-meet laws-tagged public using () renaming (Holds to Holds-tagged ; Holds-open to Holds-tagged-open ; Each to Each-tagged ; next-holds to next-holds-tagged ; union to union-tagged)
    private
      module H = Theorems all χ-tagged tagged-meet laws-tagged

    Right-number : Entry → Set
    Right-number (p , n) = n ≡ count (all-show p)

    entry-number : (W : T.Open) (u : Nat) → Holds-tagged-open W u → Right-number (entry W)
    entry-number (T.within s a W rest)       u (_ , (_ , h)) = entry-number W _ h
    entry-number (T.meeting s a m ms d rest) u ((ga , ((gm , _) , _)) , _) = by (tagged-meet (fst a) (fst m)) refl
      where
      p = choice-of a m
      by : (r : Maybe T.Member) → tagged-meet (fst a) (fst m) ≡ r → amount r ≡ count (all-show p)
      by nothing  e = sym (count-none (all-show p) λ v → trans (show-both 0 (made (tag-of a)) (made (tag-of m)) v) (trans (sym (two (snd gm v) (snd ga v))) (unsolved a m ga gm e v)))
        where
        two : {p q r s : Bool} → p ≡ r → q ≡ s → and p q ≡ and r s
        two refl refl = refl
      by (just c) e = trans (number (bare c) (fst gc)) (count-same (χ-tagged (fst c)) (all-show p) λ v → trans (snd gc v) (cong (λ t → all-show (made t) v) (tag-is-joined a m c e)))
        where gc = fst (solved a m ga gm c e)

    -- Each number in the log is the number of tuples that all blocks of its choice show.
    log-numbers : (g : Nat) (V : T.Work) (u : Nat) → Holds-tagged V u → (e : Entry) → e ∈ log g V → Right-number e
    log-numbers zero    V           u h e ()
    log-numbers (suc g) (T.done s)  u h e ()
    log-numbers (suc g) (T.still W) u h e (inl refl) = entry-number W u h
    log-numbers (suc g) (T.still W) u h e (inr i)    = log-numbers g (after-step W) u (subst (λ V → Holds-tagged V u) (same (T.step W)) (H.step-holds W u h)) e i
      where
      same : (r : T.Solved-one) → H.left-over r ≡ left r
      same (T.solved-one _ V) = refl
