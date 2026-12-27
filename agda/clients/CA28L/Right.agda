{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA28L, the theorem: for all worths above 0, every target, both bounds and every k,
-- `least` is the least fuel at which CA25L's two draws return k solutions, or says that none
-- does. The last solution comes at b + c or before, and only there the search ends.
module CA28L.Right where

open import Kics.Base
open import Kics.Bag using (sym; trans; cong; subst)
open import Kics.Runtime using (Outcome; outcome; answers; status; Status; exhausted; cut; _≤_; ≤-refl)
open import CA10E.Budgets using (≤-trans)
open import CA13D.Arithmetic hiding (at)
open import CA13D.Draws using (sign; ended)
open import CA13D.General using (size)
open import CA24G.Price using (toll; price)
open import CA24G.Runs using (sift; within)
open import CA25L.Draws using (amount; request₂; Solves₂; toll-whole)
open import CA25L.Direction using (*-plus; dearer; cheaper)
open import CA25L.Enumerate using (line₂)
open import CA25L.Right using (any-worths; line₂-lists)
open import CA26S.Line using (Found; none; found; prepare; point; stretch; points; number)
open import CA26S.Points using (points-are; Fits; fits)
open import CA28L.Least
open import CA28L.Count

private
  just-is : {m n : Nat} → just m ≡ just n → m ≡ n
  just-is {m} q = cong (λ { (just n) → n ; nothing → m }) q

  just-not : {n : Nat} → just n ≡ nothing → ⊥
  just-not ()

  nothing-not : {n : Nat} → nothing ≡ just n → ⊥
  nothing-not ()

  same-worth : (e m n : Nat) → m * suc e ≡ n * suc e → m ≡ n
  same-worth e zero    zero    q = refl
  same-worth e zero    (suc n) ()
  same-worth e (suc m) zero    ()
  same-worth e (suc m) (suc n) q = cong suc (same-worth e m n (+-cancel (suc e) q))

  signs : (u v : Nat) → sign u + sign v ≤ 2
  signs zero    zero    = tt
  signs zero    (suc v) = tt
  signs (suc u) zero    = tt
  signs (suc u) (suc v) = tt

  sign-under : (u : Nat) → sign u ≤ u
  sign-under zero    = tt
  sign-under (suc u) = tt

  positive : (n : Nat) → 1 ≤ n → sign n ≡ 1
  positive (suc n) l = refl

-- Two numbers within their bounds, and what they cost
paid-with : (b c u v : Nat) → u ≤ b → v ≤ c → price b c (u , v) + (u + v) ≡ (b + c) + (sign u + sign v)
paid-with b c u v l k = trans (arrange (toll b u ∷ toll c v ∷ u ∷ v ∷ []) ((# 0 ⊕ # 1) ⊕ (# 2 ⊕ # 3)) ((# 2 ⊕ # 0) ⊕ (# 3 ⊕ # 1)) refl)
  (trans (cong (_+ (v + toll c v)) (toll-whole b u l)) (trans (cong ((b + sign u) +_) (toll-whole c v k))
    (arrange (b ∷ sign u ∷ c ∷ sign v ∷ []) ((# 0 ⊕ # 1) ⊕ (# 2 ⊕ # 3)) ((# 0 ⊕ # 2) ⊕ (# 1 ⊕ # 3)) refl)))

-- Everything within the bounds costs b + c at most.
price-most : (b c u v : Nat) → u ≤ b → v ≤ c → price b c (u , v) ≤ b + c
price-most b c u v l k = ≤-cancel (u + v) (price b c (u , v)) (b + c) (subst (_≤ (u + v) + (b + c)) (trans (sym (paid-with b c u v l k)) (+-comm (price b c (u , v)) (u + v)))
  (subst ((b + c) + (sign u + sign v) ≤_) (+-comm (b + c) (u + v)) (+-mono (b + c) (b + c) (sign u + sign v) (u + v) (≤-refl (b + c)) (+-mono (sign u) u (sign v) v (sign-under u) (sign-under v)))))

------------------------------------------------------------------------
-- One line of points

private
  in-stretch : (x y k j a n i : Nat) → a ≤ i → suc i ≤ a + n → point x y k j i ∈ stretch x y k j a n
  in-stretch x y k j a zero    i l u = ⊥-elim (never i (≤-trans (suc i) a i (subst (suc i ≤_) (+-zero a) u) l))
  in-stretch x y k j a (suc n) i l u = by (splits a i l)
    where
    by : (a ≡ i) ⊎ (suc a ≤ i) → point x y k j i ∈ stretch x y k j a (suc n)
    by (inl q) = inl (cong (point x y k j) q)
    by (inr h) = inr (in-stretch x y k j (suc a) n i h (subst (suc i ≤_) (+-suc a n) u))

  -- The solutions within g, counted by their number on the line
  counted-under : (b c x y k j g a n : Nat) → size (sift (within (price b c) g) (stretch x y k j a n)) ≡ under (λ i → price b c (point x y k j i)) g a n
  counted-under b c x y k j g a zero    = refl
  counted-under b c x y k j g a (suc n) = trans (by (price b c (point x y k j a) ≤ᵇ g)) (cong (choose (price b c (point x y k j a) ≤ᵇ g) 1 0 +_) (counted-under b c x y k j g (suc a) n))
    where
    others : List (Nat × Nat)
    others = sift (within (price b c) g) (stretch x y k j (suc a) n)
    by : (d : Bool) → size (choose d (point x y k j a ∷ others) others) ≡ choose d 1 0 + size others
    by true  = refl
    by false = refl

module _ (e m t b c : Nat) where

  -- How many solutions a fuel gives
  given : (fuel : Nat) → Nat
  given fuel = size (answers (request₂ e m t b c fuel))

  -- f is enough for k solutions, and no smaller fuel is.
  Least : (k f : Nat) → Set
  Least k f = (g : Nat) → (f ≤ g → k ≤ given g) × (suc g ≤ f → suc (given g) ≤ k)

  private
    Found-ok : Found → Set
    Found-ok l = (g : Nat) → given g ≡ size (sift (within (price b c) g) (points l))

    found-ok : Found-ok (prepare e m t b c)
    found-ok g = trans (cong (λ o → size (answers o)) (any-worths e m t b c g)) (cong (λ vs → size (sift (within (price b c) g) vs)) (sym (points-are e m t b c)))

    Solved : Found → Set
    Solved l = (v : Nat × Nat) → v ∈ points l → Solves₂ e m t b c v

    solved : Solved (prepare e m t b c)
    solved v i = fst (snd (line₂-lists e m t b c)) v (subst (v ∈_) (points-are e m t b c) i)

    module _ (x y k j n : Nat) (h : Solved (found x y k j n)) (fit : Fits e m t b c (found x y k j n)) where

      sol : (i : Nat) → i ≤ n → Solves₂ e m t b c (point x y k j i)
      sol i l = h (point x y k j i) (in-stretch x y k j 0 (suc n) i tt l)

      -- Further on there are fewer of the first coin.
      fewer : (u v : Nat) → u ≤ v → x - v * suc k ≤ x - u * suc k
      fewer u v l = difference-least x (v * suc k) (x - u * suc k) (≤-trans x (u * suc k + (x - u * suc k)) (v * suc k + (x - u * suc k))
        (difference-covers x (u * suc k) (x - u * suc k) (≤-refl (x - u * suc k))) (+-mono (u * suc k) (v * suc k) (x - u * suc k) (x - u * suc k) (*-mono (suc k) u v l) (≤-refl (x - u * suc k))))

      rises : suc e ≤ m → (u v : Nat) → u ≤ v → v ≤ n → cost e m b c x y k j u ≤ cost e m b c x y k j v
      rises w u v l r = dearer e m t b c w (fst (point x y k j u)) (snd (point x y k j u)) (fst (point x y k j v)) (snd (point x y k j v)) (sol u (≤-trans u v n l r)) (sol v r) (fewer u v l)

      falls : suc m ≤ e → (u v : Nat) → u ≤ v → v ≤ n → cost e m b c x y k j v ≤ cost e m b c x y k j u
      falls w u v l r = cheaper e m t b c w (fst (point x y k j u)) (snd (point x y k j u)) (fst (point x y k j v)) (snd (point x y k j v)) (sol u (≤-trans u v n l r)) (sol v r) (fewer u v l)

    -- Equal worths: x + y is the same for all, so only the zeros make a difference.
    even : (x y k j n : Nat) → Solved (found x y k j n) → Fits e m t b c (found x y k j n) → e ≡ m → (i : Nat) → i ≤ n → Cut (cost e m b c x y k j) (suc n) (suc i) (by-ends (cost e m b c x y k j) n i)
    even x y k j zero    h fit q zero    l = by-ends-one (cost e m b c x y k j)
    even x y k j zero    h fit q (suc i) ()
    even x y k j (suc n) h fit q i       l = by-ends-cut p n q′ same (low 0 tt) (low (suc n) (≤-refl n)) i l
      where
      p : Nat → Nat
      p = cost e m b c x y k j
      u v : Nat → Nat
      u i = fst (point x y k j i)
      v i = snd (point x y k j i)
      at : (i : Nat) → i ≤ suc n → Solves₂ e m t b c (u i , v i)
      at = sol x y k j (suc n) h fit
      total : (i : Nat) → i ≤ suc n → u i + v i ≡ u 0 + v 0
      total i r = same-worth e (u i + v i) (u 0 + v 0) (trans (worth i r) (sym (worth 0 tt)))
        where
        worth : (i : Nat) → i ≤ suc n → (u i + v i) * suc e ≡ t
        worth i r = trans (*-plus (u i) (v i) (suc e)) (trans (cong (λ z → u i * suc e + v i * suc z) q) (snd (snd (at i r))))
      whole : (i : Nat) → i ≤ suc n → p i + (u 0 + v 0) ≡ (b + c) + (sign (u i) + sign (v i))
      whole i r = trans (cong (p i +_) (sym (total i r))) (paid-with b c (u i) (v i) (fst (at i r)) (fst (snd (at i r))))
      -- Between the ends both numbers are above 0.
      full : (i : Nat) → 1 ≤ i → i ≤ n → p i + (u 0 + v 0) ≡ (b + c) + 2
      full i f r = trans (whole i (≤-trans i n (suc n) r (more 1 n))) (cong ((b + c) +_) (trans (cong (_+ sign (v i)) (positive (u i) some-left)) (cong suc (positive (v i) some-right))))
        where
        some-left : 1 ≤ u i
        some-left = ≤-cancel (i * suc k) 1 (u i) (≤-trans (i * suc k + 1) (suc i * suc k) (i * suc k + u i) (subst (i * suc k + 1 ≤_) (+-comm (i * suc k) (suc k)) (+-mono (i * suc k) (i * suc k) 1 (suc k) (≤-refl (i * suc k)) tt))
          (≤-trans (suc i * suc k) x (i * suc k + u i) (≤-trans (suc i * suc k) (suc n * suc k) x (*-mono (suc k) (suc i) (suc n) r) (fst (snd fit))) (difference-covers x (i * suc k) (u i) (≤-refl (u i)))))
        some-right : 1 ≤ v i
        some-right = ≤-trans 1 (i * suc j) (v i) (≤-trans 1 (1 * suc j) (i * suc j) tt (*-mono (suc j) 1 i f)) (more y (i * suc j))
      -- What a point between the ends costs, even if there is none
      q′ : Nat
      q′ = ((b + c) + 2) - (u 0 + v 0)
      q-is : (u 0 + v 0) + q′ ≡ (b + c) + 2
      q-is = restores ((b + c) + 2) (u 0 + v 0) (≤-trans (u 0 + v 0) (b + c) ((b + c) + 2) (+-mono (u 0) b (v 0) c (fst (at 0 tt)) (fst (snd (at 0 tt)))) (subst (b + c ≤_) (+-comm 2 (b + c)) (more 2 (b + c))))
      same : (i : Nat) → 1 ≤ i → i ≤ n → p i ≡ q′
      same i f r = +-cancel (u 0 + v 0) (trans (+-comm (u 0 + v 0) (p i)) (trans (full i f r) (sym q-is)))
      low : (i : Nat) → i ≤ suc n → p i ≤ q′
      low i r = ≤-cancel (u 0 + v 0) (p i) q′ (subst (_≤ (u 0 + v 0) + q′) (trans (sym (whole i r)) (+-comm (p i) (u 0 + v 0)))
        (subst ((b + c) + (sign (u i) + sign (v i)) ≤_) (sym q-is) (+-mono (b + c) (b + c) (sign (u i) + sign (v i)) 2 (≤-refl (b + c)) (signs (u i) (v i)))))

    cases : (l : Found) → Found-ok l → Solved l → Fits e m t b c l → (k f : Nat) → least e m b c l k ≡ just f → Least k f
    cases l ok h fit zero f q g = (λ _ → tt) , λ r → ⊥-elim (never g (≤-trans (suc g) 0 g (subst (suc g ≤_) (sym (just-is q)) r) tt))
    cases none ok h fit (suc i) f q = ⊥-elim (nothing-not q)
    cases (found x y k j n) ok h fit (suc i) f q = by (i ≤ᵇ n) (tested i n) q
      where
      p : Nat → Nat
      p = cost e m b c x y k j
      moved : Cut p (suc n) (suc i) f → Least (suc i) f
      moved w g = subst (λ z → (f ≤ g → suc i ≤ z) × (suc g ≤ f → suc z ≤ suc i)) (sym (trans (ok g) (counted-under b c x y k j g 0 (suc n)))) (w g)
      by : (d : Bool) → Means i n d → choose d (just (cheapest e m b c p n i)) nothing ≡ just f → Least (suc i) f
      by false l r = ⊥-elim (nothing-not r)
      by true  l r = moved (subst (Cut p (suc n) (suc i)) (just-is r) (first (suc e ≤ᵇ m) (tested (suc e) m)))
        where
        second : (d : Bool) → Means (suc m) e d → m ≤ e → Cut p (suc n) (suc i) (choose d (from-end p n i) (by-ends p n i))
        second true  w _ = from-end-cut p n i l (falls x y k j n h fit w)
        second false w u = even x y k j n h fit (one-of e m w u) i l
          where
          one-of : (e m : Nat) → e ≤ m → m ≤ e → e ≡ m
          one-of zero    zero    a b = refl
          one-of zero    (suc m) a ()
          one-of (suc e) zero    ()
          one-of (suc e) (suc m) a b = cong suc (one-of e m a b)
        first : (d : Bool) → Means (suc e) m d → Cut p (suc n) (suc i) (choose d (in-order p n i) (choose (suc m ≤ᵇ e) (from-end p n i) (by-ends p n i)))
        first true  w = in-order-cut p n i l (rises x y k j n h fit w)
        first false w = second (suc m ≤ᵇ e) (tested (suc m) e) w

    fails : (l : Found) → Found-ok l → (k : Nat) → least e m b c l k ≡ nothing → (g : Nat) → suc (given g) ≤ k
    fails l                   ok zero    q g = ⊥-elim (just-not q)
    fails none                ok (suc i) q g = subst (_≤ i) (sym (ok g)) tt
    fails (found x y k j n) ok (suc i) q g = by (i ≤ᵇ n) (tested i n) q
      where
      by : (d : Bool) → Means i n d → choose d (just (cheapest e m b c (cost e m b c x y k j) n i)) nothing ≡ nothing → given g ≤ i
      by true  l r = ⊥-elim (just-not r)
      by false l r = ≤-trans (given g) (suc n) i (subst (_≤ suc n) (sym (trans (ok g) (counted-under b c x y k j g 0 (suc n)))) (under-few (cost e m b c x y k j) g 0 (suc n))) l

    in-line : (l : Found) → Fits e m t b c l → Solved l → (g : Nat) → b + c ≤ g → size (sift (within (price b c) g) (points l)) ≡ number l
    in-line none                fit h g r = refl
    in-line (found x y k j n) fit h g r = trans (counted-under b c x y k j g 0 (suc n)) (all-under (cost e m b c x y k j) g 0 (suc n) λ i _ u →
      let s = sol x y k j n h fit i u in ≤-trans (cost e m b c x y k j i) (b + c) g (price-most b c (fst (point x y k j i)) (snd (point x y k j i)) (fst s) (fst (snd s))) r)

  ----------------------------------------------------------------------
  -- The results

  line : Found
  line = prepare e m t b c

  least-right : (k f : Nat) → least e m b c line k ≡ just f → Least k f
  least-right = cases line found-ok solved (fits e m t b c)

  -- No fuel gives k solutions.
  impossible : (k : Nat) → least e m b c line k ≡ nothing → (g : Nat) → suc (given g) ≤ k
  impossible = fails line found-ok

  -- A fuel that gives k solutions is the least one or more.
  least-under : (k f : Nat) → least e m b c line k ≡ just f → (g : Nat) → k ≤ given g → f ≤ g
  least-under k f q g l = by (f ≤ᵇ g) (tested f g)
    where
    by : (d : Bool) → Means f g d → f ≤ g
    by true  r = r
    by false r = ⊥-elim (never (given g) (≤-trans (suc (given g)) k (given g) (snd (least-right k f q g) r) l))

  ----------------------------------------------------------------------
  -- The last solution, and the end of the search

  -- At b + c all solutions are there, and no further fuel adds one.
  all-there : (g : Nat) → finish b c ≤ g → given g ≡ number line
  all-there g r = trans (found-ok g) (in-line line (fits e m t b c) solved g r)

  before-end : (k f : Nat) → least e m b c line k ≡ just f → f ≤ finish b c
  before-end k f q = least-under k f q (finish b c) (by (k ≤ᵇ given (finish b c)) (tested k (given (finish b c))))
    where
    by : (d : Bool) → Means k (given (finish b c)) d → k ≤ given (finish b c)
    by true  l = l
    by false l = ⊥-elim (never (given f) (≤-trans (suc (given f)) k (given f)
      (≤-trans (suc (given f)) (suc (number line)) k (all-few f) (subst (λ z → suc z ≤ k) (all-there (finish b c) (≤-refl (b + c))) l))
      (fst (least-right k f q f) (≤-refl f))))
      where
      few : (l : Found) → Found-ok l → (g : Nat) → given g ≤ number l
      few none                ok g = reflexive (ok g)
      few (found x y k j n) ok g = subst (_≤ suc n) (sym (trans (ok g) (counted-under b c x y k j g 0 (suc n)))) (under-few (cost e m b c x y k j) g 0 (suc n))
      all-few : (g : Nat) → given g ≤ number line
      all-few = few line found-ok

  -- The status is about b + c alone.
  status-at : (g : Nat) → status (request₂ e m t b c g) ≡ ended (finish b c ≤ᵇ g)
  status-at g = cong status (any-worths e m t b c g)
