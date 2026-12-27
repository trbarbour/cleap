{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA28E, the theorems. The cursor after `k` steps is the one that is opened at `k`, for any
-- store. So each page is CA26F's page, and pages served one after the other are one page of
-- all their lengths.
module CA28E.Exact where

open import Kics.Base
open import Agda.Builtin.Nat using (div-helper)
open import Kics.Bag using (each ; sym ; trans ; cong)
open import Kics.Runtime using (Decisions)
open import CA13H.Language using (Val)
open import CA13H.Store using (Form ; Store ; val)
open import CA14C.Program using (Keys ; Bits ; Guards ; map)
open import CA15A.Translate using (row)
open import CA22G.Exact using (_!_)
open import CA24L.Exact using (drop)
open import CA24L.Slice using (take)
open import CA26F.Block
open import CA26F.Digits
open import CA26F.Exact using (winners ; row-winner ; page-winners)
open import CA28E.Cursor

------------------------------------------------------------------------
-- 1. Adding one to a number, by its last binary digit

private
  half-step : (k : Nat) → half (suc (suc k)) ≡ suc (half k)
  half-step k = more 0 k 1
    where
    more : (a k j : Nat) → div-helper (suc a) 1 k j ≡ suc (div-helper a 1 k j)
    more a zero    j       = refl
    more a (suc k) zero    = more (suc a) k 1
    more a (suc k) (suc j) = more a k j

  -- After 0 comes 1, with the same digits in front. After 1 comes 0, and the digits in front count one more.
  up : Bool → Nat → Nat
  up false r = r
  up true  r = suc r

  flipped : Bool → Bool
  flipped false = true
  flipped true  = false

  last-digit : (k : Nat) → odd (suc k) ≡ flipped (odd k)
  last-digit zero          = refl
  last-digit (suc zero)    = refl
  last-digit (suc (suc k)) = last-digit k

  in-front : (k : Nat) → half (suc k) ≡ up (odd k) (half k)
  in-front zero          = refl
  in-front (suc zero)    = refl
  in-front (suc (suc k)) = trans (half-step (suc k)) (trans (cong suc (in-front k)) (trans (one (odd k) (half k)) (cong (up (odd k)) (sym (half-step k)))))
    where
    one : (b : Bool) (r : Nat) → suc (up b r) ≡ up b (suc r)
    one false r = refl
    one true  r = refl

------------------------------------------------------------------------
-- 2. The invariant: the cursor at `k`, advanced, is the cursor at `suc k`. This holds past the end, too.

advance-is : (n : Nat) (σ : Store n) (k : Nat) → advance n σ (unrank n σ k) ≡ unrank n σ (suc k)
advance-is zero    σ             zero    = refl
advance-is zero    σ             (suc k) = refl
advance-is (suc n) (σ , nothing) k       = trans (by (odd k) (unrank n σ (half k)) refl) (sym (trans (cong (λ b → with-bit b (unrank n σ (half (suc k)))) (last-digit k)) (cong (λ r → with-bit (flipped (odd k)) (unrank n σ r)) (in-front k))))
  where
  by : (b : Bool) (o : Maybe (Val n)) → unrank n σ (half k) ≡ o → advance (suc n) (σ , nothing) (with-bit b o) ≡ with-bit (flipped b) (unrank n σ (up b (half k)))
  by false nothing  e = cong (with-bit true) (sym e)
  by false (just ρ) e = cong (with-bit true) (sym e)
  by true  nothing  e = cong (with-bit false) (trans (cong (advance n σ) (sym e)) (advance-is n σ (half k)))
  by true  (just ρ) e = cong (with-bit false) (trans (cong (advance n σ) (sym e)) (advance-is n σ (half k)))
advance-is (suc n) (σ , just h) k = trans (by (unrank n σ k)) (cong (with-form n h) (advance-is n σ k))
  where
  same : (o : Maybe (Val n)) → copy n h o ≡ with-form n h o
  same nothing  = refl
  same (just ρ) = refl
  by : (o : Maybe (Val n)) → advance (suc n) (σ , just h) (with-form n h o) ≡ with-form n h (advance n σ o)
  by nothing  = refl
  by (just ρ) = same (next n σ ρ)

------------------------------------------------------------------------
-- 3. Pages, for any store or none

module _ (m : Nat) where

  private
    +-suc : (a b : Nat) → a + suc b ≡ suc (a + b)
    +-suc zero    b = refl
    +-suc (suc a) b = cong suc (+-suc a b)

    plus-zero : (n : Nat) → n + 0 ≡ n
    plus-zero zero    = refl
    plus-zero (suc n) = cong suc (plus-zero n)

    both : {ρs ρs′ : List (Bits m)} {c c′ : Cursor m} → ρs ≡ ρs′ → c ≡ c′ → page-of ρs c ≡ page-of ρs′ c′
    both refl refl = refl

    -- Past the end there is nothing further on.
    past : (σ : Store m) (k n : Nat) → unrank m σ k ≡ nothing → unrank m σ (k + n) ≡ nothing
    past σ k zero    e = trans (cong (unrank m σ) (plus-zero k)) e
    past σ k (suc n) e = trans (cong (unrank m σ) (+-suc k n)) (trans (sym (advance-is m σ (k + n))) (cong (advance m σ) (past σ k n e)))

  -- A page, and the cursor behind it
  serve-is : (s : Maybe (Store m)) (k n : Nat) → serve m s n (open-at m s k) ≡ page-of (page m s k n) (open-at m s (k + n))
  serve-is nothing  k zero    = refl
  serve-is nothing  k (suc n) = refl
  serve-is (just σ) k zero    = both refl (sym (cong (unrank m σ) (plus-zero k)))
  serve-is (just σ) k (suc n) = go (unrank m σ k) refl
    where
    go : (o : Maybe (Val m)) → unrank m σ k ≡ o → serve-from m σ (suc n) o ≡ page-of (page-from m (just σ) k n (row-shown m o)) (unrank m σ (k + suc n))
    go nothing  e = both refl (sym (past σ k (suc n) e))
    go (just ρ) e = trans (cong (λ c → front (row m ρ) (serve-from m σ n c)) (trans (cong (advance m σ) (sym e)) (advance-is m σ k)))
      (trans (cong (front (row m ρ)) (serve-is (just σ) (suc k) n)) (both refl (cong (unrank m σ) (sym (+-suc k n)))))

  -- One page is cut in two anywhere.
  page-cut : (s : Maybe (Store m)) (k a b : Nat) → page m s k a ++ page m s (k + a) b ≡ page m s k (a + b)
  page-cut s        k zero    b = cong (λ k → page m s k b) (plus-zero k)
  page-cut nothing  k (suc a) b = none b
    where
    none : (b : Nat) → page m nothing (k + suc a) b ≡ []
    none zero    = refl
    none (suc b) = refl
  page-cut (just σ) k (suc a) b = go (unrank m σ k) refl
    where
    ended : (b : Nat) (j : Nat) → unrank m σ j ≡ nothing → page m (just σ) j b ≡ []
    ended zero    j e = refl
    ended (suc b) j e = cong (λ o → page-from m (just σ) j b (row-shown m o)) e
    go : (o : Maybe (Val m)) → unrank m σ k ≡ o → page-from m (just σ) k a (row-shown m o) ++ page m (just σ) (k + suc a) b ≡ page-from m (just σ) k (a + b) (row-shown m o)
    go nothing  e = ended b (k + suc a) (past σ k (suc a) e)
    go (just ρ) e = cong (row m ρ ∷_) (trans (cong (λ j → page m (just σ) (suc k) a ++ page m (just σ) j b) (+-suc k a)) (page-cut (just σ) (suc k) a b))

  total : List Nat → Nat
  total []       = 0
  total (n ∷ ns) = n + total ns

  -- What CA26F gives for the same pages, each from its number
  by-number : Maybe (Store m) → List Nat → Nat → List (List (Bits m))
  by-number s []       k = []
  by-number s (n ∷ ns) k = page m s k n ∷ by-number s ns (k + n)

  pages-are : (s : Maybe (Store m)) (ns : List Nat) (k : Nat) → pages m s ns (open-at m s k) ≡ by-number s ns k
  pages-are s []       k = refl
  pages-are s (n ∷ ns) k = trans (cong (λ p → rows p ∷ pages m s ns (rest p)) (serve-is s k n)) (cong (page m s k n ∷_) (pages-are s ns (k + n)))

  -- All pages together are one fresh page.
  pages-joined : (s : Maybe (Store m)) (ns : List Nat) (k : Nat) → each (pages m s ns (open-at m s k)) (λ ρs → ρs) ≡ page m s k (total ns)
  pages-joined s ns k = trans (cong (λ ps → each ps (λ ρs → ρs)) (pages-are s ns k)) (joined ns k)
    where
    joined : (ns : List Nat) (k : Nat) → each (by-number s ns k) (λ ρs → ρs) ≡ page m s k (total ns)
    joined []       k = refl
    joined (n ∷ ns) k = trans (cong (page m s k n ++_) (joined ns (k + n))) (page-cut s k n (total ns))

------------------------------------------------------------------------
-- 4. For a block and a request: the cursor stands before the winners that haven't been served.
-- `winners` tests every assignment of the request, and knows no digit.

module _ (m : Nat) (ws : Keys m) (δ : Decisions) (n : Nat) (ks : Keys n) (gs : Guards n) where

  private
    s = solutions m ws δ n ks gs
    W = winners m ws δ n ks gs

  stands-at : (k : Nat) → row-shown m (open-at m s k) ≡ W ! k
  stands-at k = trans (shown s) (row-winner m ws δ n ks gs k)
    where
    shown : (s : Maybe (Store m)) → row-shown m (open-at m s k) ≡ row-of m s k
    shown nothing  = refl
    shown (just σ) = refl

  serve-winners : (k a : Nat) → (rows (serve m s a (open-at m s k)) ≡ take a (drop k W)) × (rest (serve m s a (open-at m s k)) ≡ open-at m s (k + a))
  serve-winners k a = trans (cong rows (serve-is m s k a)) (page-winners m ws δ n ks gs k a) , cong rest (serve-is m s k a)

  pages-winners : (as : List Nat) (k : Nat) → each (pages m s as (open-at m s k)) (λ ρs → ρs) ≡ take (total m as) (drop k W)
  pages-winners as k = trans (pages-joined m s as k) (page-winners m ws δ n ks gs k (total m as))
