{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA30E, when a forest is one of the heaviest. No edge is exchanged for another one here.
--
-- * Links. If every edge of G joins two members that F joins too, then G has at most as many
--   edges as F. For from each member without a parent in F one comes, along G, to a member
--   without a parent in G, and never to the same one from two.
-- * Weights. The weight of a forest is the number of its edges above 0, and those above 1, and
--   so on. So F is at least as heavy as G if the first statement holds for each of these.
module CA30E.Fewest where

open import Kics.Base
open import Agda.Builtin.Nat using (_<_)
open import Kics.Bag using (Dec ; yes ; no ; Discrete ; sym ; trans ; cong ; subst)
open import Kics.Runtime using (_≤_ ; ≤-refl)
open import CA10E.Budgets using (≤-trans)
open import CA13D.Arithmetic using (+-zero ; +-suc ; +-comm ; +-assoc ; +-mono ; ≤-cancel ; arrange ; # ; _⊕_ ; more)
open import CA13H.Language using (Var)
open import CA15C.Finite using (Once ; size ; inl≢inr ; inr-same)
open import CA23S.Lists using (no-longer)
open import CA29D.Exact using (one-more)
open import CA29D.Forest using (Family ; Forest)
open import CA30E.Plan

private variable
  n : Nat
  A B : Set

var-discrete : (n : Nat) → Discrete (Var n)
var-discrete zero    ()
var-discrete (suc n) (inl _) (inl _) = yes refl
var-discrete (suc n) (inl _) (inr _) = no inl≢inr
var-discrete (suc n) (inr _) (inl _) = no λ e → inl≢inr (sym e)
var-discrete (suc n) (inr i) (inr j) = by (var-discrete n i j)
  where
  by : Dec (i ≡ j) → Dec (_≡_ {A = Var (suc n)} (inr i) (inr j))
  by (yes e) = yes (cong inr e)
  by (no k)  = no λ e → k (inr-same e)

just-same : {i j : A} → just i ≡ just j → i ≡ j
just-same {i = i} e = cong (λ { (just k) → k ; nothing → i }) e

just≢nothing : {i : A} → just i ≡ nothing → ⊥
just≢nothing e = subst (λ { (just _) → ⊤ ; nothing → ⊥ }) e tt

------------------------------------------------------------------------
-- 1. Lists of images

images : (A → B) → List A → List B
images f []       = []
images f (x ∷ xs) = f x ∷ images f xs

size-images : (f : A → B) (xs : List A) → size (images f xs) ≡ size xs
size-images f []       = refl
size-images f (x ∷ xs) = cong suc (size-images f xs)

image-in : (f : A → B) (xs : List A) {x : A} → x ∈ xs → f x ∈ images f xs
image-in f (x ∷ xs) (inl p) = inl (cong f p)
image-in f (x ∷ xs) (inr m) = inr (image-in f xs m)

image-of : (f : A → B) (xs : List A) (b : B) → b ∈ images f xs → Σ A λ x → (x ∈ xs) × (f x ≡ b)
image-of f (x ∷ xs) b (inl p) = x , inl refl , p
image-of f (x ∷ xs) b (inr m) = let y , l , q = image-of f xs b m in y , inr l , q

images-once : Discrete B → (f : A → B) (xs : List A) → ((x y : A) → x ∈ xs → y ∈ xs → f x ≡ f y → x ≡ y) → Once xs → Once (images f xs)
images-once d f []       i o = λ a ()
images-once d f (x ∷ xs) i o = one-more d (f x) (images f xs) new (images-once d f xs (λ y z l m → i y z (inr l) (inr m)) λ a p q → inr-same (o a (inr p) (inr q)))
  where
  new : f x ∈ images f xs → ⊥
  new m = let y , l , q = image-of f xs (f x) m in inl≢inr (o y (inl (i x y (inl refl) (inr l) (sym q))) (inr l))

------------------------------------------------------------------------
-- 2. Members without a parent

links : Forest n → Nat
links {zero}  _             = 0
links {suc n} (F , nothing) = links F
links {suc n} (F , just _)  = suc (links F)

tops : Forest n → List (Var n)
tops {zero}  _             = []
tops {suc n} (F , nothing) = inl tt ∷ images inr (tops F)
tops {suc n} (F , just _)  = images inr (tops F)

tops-links : (F : Forest n) → size (tops F) + links F ≡ n
tops-links {zero}  _             = refl
tops-links {suc n} (F , nothing) = cong suc (trans (cong (_+ links F) (size-images inr (tops F))) (tops-links F))
tops-links {suc n} (F , just _)  = trans (cong (_+ suc (links F)) (size-images inr (tops F))) (trans (+-suc (size (tops F)) (links F)) (cong suc (tops-links F)))

root-top : (F : Forest n) (i : Var n) → root F i ∈ tops F
root-top {suc n} (F , nothing) (inl _) = inl refl
root-top {suc n} (F , just i)  (inl _) = image-in inr (tops F) (root-top F i)
root-top {suc n} (F , nothing) (inr i) = inr (image-in inr (tops F) (root-top F i))
root-top {suc n} (F , just _)  (inr i) = image-in inr (tops F) (root-top F i)

top-root : (F : Forest n) (i : Var n) → i ∈ tops F → root F i ≡ i
top-root {suc n} (F , nothing) (inl _) m       = refl
top-root {suc n} (F , nothing) (inr i) (inl ())
top-root {suc n} (F , nothing) (inr i) (inr m) = let j , l , q = image-of inr (tops F) (inr i) m in cong inr (top-root F i (subst (_∈ tops F) (inr-same q) l))
top-root {suc n} (F , just j)  (inl _) m       = let k , l , q = image-of inr (tops F) (inl tt) m in ⊥-elim (inl≢inr (sym q))
top-root {suc n} (F , just j)  (inr i) m       = let k , l , q = image-of inr (tops F) (inr i) m in cong inr (top-root F i (subst (_∈ tops F) (inr-same q) l))

tops-once : (F : Forest n) → Once (tops F)
tops-once {zero}  _             = λ a ()
tops-once {suc n} (F , nothing) = one-more (var-discrete (suc n)) (inl tt) (images inr (tops F)) (λ m → let k , l , q = image-of inr (tops F) (inl tt) m in inl≢inr (sym q))
  (images-once (var-discrete (suc n)) inr (tops F) (λ x y _ _ → inr-same) (tops-once F))
tops-once {suc n} (F , just _)  = images-once (var-discrete (suc n)) inr (tops F) (λ x y _ _ → inr-same) (tops-once F)

------------------------------------------------------------------------
-- 3. What is the same at both ends of each edge is the same at the root.

Kept : (Var n → B) → Forest n → Set
Kept {n = zero}  c _       = ⊤
Kept {n = suc n} c (F , o) = Kept (λ i → c (inr i)) F × ((i : Var n) → o ≡ just i → c (inl tt) ≡ c (inr i))

root-kept : (c : Var n → B) (F : Forest n) → Kept c F → (i : Var n) → c (root F i) ≡ c i
root-kept {n = suc n} c (F , o)       (h , t) (inr i) = root-kept (λ i → c (inr i)) F h i
root-kept {n = suc n} c (F , nothing) (h , t) (inl _) = refl
root-kept {n = suc n} c (F , just i)  (h , t) (inl _) = trans (root-kept (λ i → c (inr i)) F h i) (sym (t i refl))

kept-after : {C : Set} (g : B → C) (c : Var n → B) (F : Forest n) → Kept c F → Kept (λ i → g (c i)) F
kept-after {n = zero}  g c F       h       = tt
kept-after {n = suc n} g c (F , o) (h , t) = kept-after g (λ i → c (inr i)) F h , λ i e → cong g (t i e)

-- G may have the members in another order: f takes those of F to those of G, and g back.
no-more-links : (F G : Forest n) (f g : Var n → Var n) → ((i : Var n) → g (f i) ≡ i) → Kept (λ k → root F (g k)) G → links G ≤ links F
no-more-links {n} F G f g back h = ≤-cancel (size (tops F)) (links G) (links F)
  (subst (size (tops F) + links G ≤_) (trans (tops-links G) (sym (tops-links F))) (+-mono (size (tops F)) (size (tops G)) (links G) (links G) fewer (≤-refl (links G))))
  where
  to : Var n → Var n
  to i = root G (f i)
  home : (i : Var n) → i ∈ tops F → root F (g (to i)) ≡ i
  home i m = trans (root-kept (λ k → root F (g k)) G h (f i)) (trans (cong (root F) (back i)) (top-root F i m))
  fewer : size (tops F) ≤ size (tops G)
  fewer = subst (_≤ size (tops G)) (size-images to (tops F)) (no-longer (images to (tops F)) (tops G)
    (images-once (var-discrete n) to (tops F) (λ x y l m e → trans (sym (home x l)) (trans (cong (λ k → root F (g k)) e) (home y m))) (tops-once F))
    λ a m → let i , l , q = image-of to (tops F) a m in subst (_∈ tops G) q (root-top G (f i)))

------------------------------------------------------------------------
-- 4. The weight of a forest from its edges above each limit

spent : Forest n → Family Nat n → Nat
spent {zero}  _             _        = 0
spent {suc n} (F , nothing) (ws , w) = spent F ws
spent {suc n} (F , just _)  (ws , w) = spent F ws + w

upto : Nat → (Nat → Nat) → Nat
upto zero    f = 0
upto (suc T) f = f 0 + upto T (λ t → f (suc t))

private
  one-if : Bool → Nat
  one-if true  = 1
  one-if false = 0

  upto-≤ : (T : Nat) (f g : Nat → Nat) → ((t : Nat) → f t ≤ g t) → upto T f ≤ upto T g
  upto-≤ zero    f g h = tt
  upto-≤ (suc T) f g h = +-mono (f 0) (g 0) (upto T (λ t → f (suc t))) (upto T (λ t → g (suc t))) (h 0) (upto-≤ T (λ t → f (suc t)) (λ t → g (suc t)) λ t → h (suc t))

  upto-same : (T : Nat) (f g : Nat → Nat) → ((t : Nat) → f t ≡ g t) → upto T f ≡ upto T g
  upto-same zero    f g h = refl
  upto-same (suc T) f g h = trans (cong (_+ upto T (λ t → f (suc t))) (h 0)) (cong (g 0 +_) (upto-same T (λ t → f (suc t)) (λ t → g (suc t)) λ t → h (suc t)))

  upto-+ : (T : Nat) (f g : Nat → Nat) → upto T (λ t → f t + g t) ≡ upto T f + upto T g
  upto-+ zero    f g = refl
  upto-+ (suc T) f g = trans (cong ((f 0 + g 0) +_) (upto-+ T (λ t → f (suc t)) (λ t → g (suc t))))
    (arrange (f 0 ∷ g 0 ∷ upto T (λ t → f (suc t)) ∷ upto T (λ t → g (suc t)) ∷ []) ((# 0 ⊕ # 1) ⊕ (# 2 ⊕ # 3)) ((# 0 ⊕ # 2) ⊕ (# 1 ⊕ # 3)) refl)

  upto-none : (T : Nat) → upto T (λ _ → 0) ≡ 0
  upto-none zero    = refl
  upto-none (suc T) = upto-none T

  -- A number is as large as the number of numbers below it.
  below : (T w : Nat) → upto T (λ t → one-if (t < w)) ≤ w
  below zero    w       = tt
  below (suc T) zero    = subst (_≤ 0) (sym (upto-none T)) tt
  below (suc T) (suc w) = below T w

  below-all : (T w : Nat) → w ≤ T → upto T (λ t → one-if (t < w)) ≡ w
  below-all zero    zero    l = refl
  below-all (suc T) zero    l = upto-none T
  below-all (suc T) (suc w) l = cong suc (below-all T w l)

  one-link : (F : Forest n) (i : Var n) (t w : Nat) → links {suc n} (F , maybe-if (t < w) (just i)) ≡ links F + one-if (t < w)
  one-link F i t w = by (t < w)
    where
    by : (d : Bool) → links {suc _} (F , maybe-if d (just i)) ≡ links F + one-if d
    by true  = sym (+-comm (links F) 1)
    by false = sym (+-zero (links F))

  no-link : (F : Forest n) (d : Bool) → links {suc n} (F , maybe-if d nothing) ≡ links F
  no-link F true  = refl
  no-link F false = refl

  levels-≤ : (T : Nat) (F : Forest n) (ws : Family Nat n) → upto T (λ t → links (heavier t F ws)) ≤ spent F ws
  levels-≤ {zero}  T _             _        = subst (_≤ 0) (sym (upto-none T)) tt
  levels-≤ {suc n} T (F , nothing) (ws , w) = subst (_≤ spent F ws) (sym (upto-same T _ _ λ t → no-link (heavier t F ws) (t < w))) (levels-≤ T F ws)
  levels-≤ {suc n} T (F , just i)  (ws , w) = subst (_≤ spent F ws + w) (sym (trans (upto-same T _ _ λ t → one-link (heavier t F ws) i t w) (upto-+ T (λ t → links (heavier t F ws)) λ t → one-if (t < w))))
    (+-mono (upto T λ t → links (heavier t F ws)) (spent F ws) (upto T λ t → one-if (t < w)) w (levels-≤ T F ws) (below T w))

  levels : (T : Nat) (F : Forest n) (ws : Family Nat n) → spent F ws ≤ T → upto T (λ t → links (heavier t F ws)) ≡ spent F ws
  levels {zero}  T _             _        l = upto-none T
  levels {suc n} T (F , nothing) (ws , w) l = trans (upto-same T _ _ λ t → no-link (heavier t F ws) (t < w)) (levels T F ws l)
  levels {suc n} T (F , just i)  (ws , w) l = trans (upto-same T _ _ λ t → one-link (heavier t F ws) i t w) (trans (upto-+ T (λ t → links (heavier t F ws)) λ t → one-if (t < w))
    (trans (cong (_+ upto T λ t → one-if (t < w)) (levels T F ws (≤-trans (spent F ws) (spent F ws + w) T (subst (spent F ws ≤_) (+-comm w (spent F ws)) (more w (spent F ws))) l)))
           (cong (spent F ws +_) (below-all T w (≤-trans w (spent F ws + w) T (more (spent F ws) w) l)))))

lighter : (F G : Forest n) (ws vs : Family Nat n) → ((t : Nat) → links (heavier t G vs) ≤ links (heavier t F ws)) → spent G vs ≤ spent F ws
lighter F G ws vs h = subst (_≤ spent F ws) (levels T G vs (≤-refl T)) (≤-trans (upto T λ t → links (heavier t G vs)) (upto T λ t → links (heavier t F ws)) (spent F ws)
    (upto-≤ T _ _ h) (levels-≤ T F ws))
  where T = spent G vs

------------------------------------------------------------------------
-- 5. What heavy edges join, lighter ones join as well.

private
  <-less : (s t w : Nat) → s ≤ t → (t < w) ≡ true → (s < w) ≡ true
  <-less s       t       zero    l ()
  <-less zero    t       (suc w) l e = refl
  <-less (suc s) zero    (suc w) () e
  <-less (suc s) (suc t) (suc w) l e = <-less s t w l e

joined-lower : (s t : Nat) → s ≤ t → (F : Forest n) (ws : Family Nat n) (i j : Var n) → root (heavier t F ws) i ≡ root (heavier t F ws) j → root (heavier s F ws) i ≡ root (heavier s F ws) j
joined-lower s t l F ws i j e = trans (sym (up F ws i)) (trans (cong (root (heavier s F ws)) e) (up F ws j))
  where
  kept : {n : Nat} (F : Forest n) (ws : Family Nat n) → Kept (root (heavier s F ws)) (heavier t F ws)
  kept {zero}  _       _        = tt
  kept {suc n} (F , o) (ws , w) = kept-after inr (root (heavier s F ws)) (heavier t F ws) (kept F ws) , λ i → by (t < w) refl o i
    where
    by : (d : Bool) → (t < w) ≡ d → (o : Maybe (Var n)) (i : Var n) → maybe-if d o ≡ just i → root {suc n} (heavier s F ws , maybe-if (s < w) o) (inl tt) ≡ inr (root (heavier s F ws) i)
    by true  q (just k) i e = trans (cong (λ d → root {suc n} (heavier s F ws , maybe-if d (just k)) (inl tt)) (<-less s t w l q)) (cong (λ k → inr (root (heavier s F ws) k)) (just-same e))
    by true  q nothing  i ()
    by false q o        i ()
  up : {n : Nat} (F : Forest n) (ws : Family Nat n) (i : Var n) → root (heavier s F ws) (root (heavier t F ws) i) ≡ root (heavier s F ws) i
  up F ws = root-kept (root (heavier s F ws)) (heavier t F ws) (kept F ws)
