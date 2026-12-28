{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA32R, two clients that differ in their limits only, for any ledger and any questions. If
-- the limits read off a ledger are never wider for the second one, and it asks the same questions as
-- long as the first one has any, then with the same solves it is never behind.

module CA32R.Behind where

open import Kics.Base
open import Kics.Bag using (sym ; subst)
open import Kics.Runtime using (_≤_ ; ≤-refl)
open import CA10E.Budgets using (≤-trans)
open import CA13D.Arithmetic using (_≤ᵇ_ ; Means ; tested ; choose ; smaller ; smaller-fits ; smaller-greatest)
open import CA30R.Ledger using (Limits ; from-to ; lowest ; highest ; larger)
open import CA31E.Resume using (meets)
open import CA31E.Splits using (_⊒_ ; ⊒-trans)
open import CA31R.Client
open import CA31R.Splits

private
  larger-least : (a b z : Nat) → a ≤ z → b ≤ z → larger a b ≤ z
  larger-least a b z p q = by (a ≤ᵇ b)
    where
    by : (d : Bool) → choose d b a ≤ z
    by true  = q
    by false = p

  larger-first : (a b : Nat) → a ≤ larger a b
  larger-first a b = fst (narrower-is (from-to a 0) (from-to b 0))

  larger-second : (a b : Nat) → b ≤ larger a b
  larger-second a b = by (a ≤ᵇ b) (tested a b)
    where
    weaker : (b a : Nat) → suc b ≤ a → b ≤ a
    weaker zero    a       _ = tt
    weaker (suc b) zero    ()
    weaker (suc b) (suc a) p = weaker b a p

    by : (d : Bool) → Means a b d → b ≤ choose d b a
    by true  _ = ≤-refl b
    by false p = weaker b a p

  if-true : (a b : Nat) → (a ≤ᵇ b) ≡ true → a ≤ b
  if-true zero    b       e = tt
  if-true (suc a) zero    ()
  if-true (suc a) (suc b) e = if-true a b e

  narrower-both : (k k′ m m′ : Limits) → k ⊒ k′ → m ⊒ m′ → narrower k m ⊒ narrower k′ m′
  narrower-both (from-to l h) (from-to l′ h′) (from-to e g) (from-to e′ g′) (p , q) (r , s) =
      larger-least l e (larger l′ e′) (≤-trans l l′ (larger l′ e′) p (larger-first l′ e′)) (≤-trans e e′ (larger l′ e′) r (larger-second l′ e′))
    , smaller-greatest h g w (≤-trans w h′ h (fst both) q) (≤-trans w g′ g (snd both) s)
    where
    w = smaller h′ g′
    both = smaller-fits h′ g′ w (≤-refl w)

module _ {L Q R : Set} (ask : L → Q → Bool) (questions : R → L → List Q) (period : Maybe Nat)
         (bounds bounds′ : L → Limits) (closer : (t : L) → bounds t ⊒ bounds′ t)
         (last last′ : L → List Q) (follows : (t : L) → (last′ t ≡ last t) ⊎ (last t ≡ [])) where

  open Clients R ask
  private
    module Old = Between bounds  questions last  period
    module New = Between bounds′ questions last′ period

  -- Both wait with the same question and the same ledger.
  InStep : Client → Client → Set
  InStep (done _ _)                 _                                  = ⊥
  InStep (waiting _ _ _ _ _ _ _ _)  (done _ _)                         = ⊥
  InStep (waiting t k d q qs rs _ _) (waiting t′ k′ d′ q′ qs′ rs′ _ _) = (t ≡ t′) × ((k ⊒ k′) × ((d ≡ d′) × ((q ≡ q′) × ((qs ≡ qs′) × (rs ≡ rs′)))))

  Over : Client → Client → Set
  Over (done _ k)                c = k ⊒ best c
  Over (waiting _ _ _ _ _ _ _ _) c = ⊥

  -- Or the first one is done, or the second one knows the number.
  Beside : Client → Client → Set
  Beside c c′ = InStep c c′ ⊎ (Over c c′ ⊎ (meets (best c′) ≡ true))

  private
    module Keep (k : Limits) = Keeps ask bounds′ questions last′ period (λ _ k′ → k ⊒ k′)
                                 (λ t k′ p → ⊒-trans k k′ (narrower k′ (bounds′ t)) p (narrower-is k′ (bounds′ t)))

    checkpoint : (t : L) (k k′ : Limits) → k ⊒ k′ → narrower k (bounds t) ⊒ narrower k′ (bounds′ t)
    checkpoint t k k′ p = narrower-both k k′ (bounds t) (bounds′ t) p (closer t)

    finish-same : (t : L) (k k′ : Limits) → k ⊒ k′ → (u : meets k ≡ false) (u′ : meets k′ ≡ false) (s : Next t) → Beside (Old.finish t k u s) (New.finish t k′ u′ s)
    finish-same t k k′ p u u′ none           = inr (inl p)
    finish-same t k k′ p u u′ (found q qs o) = inl (refl , p , refl , refl , refl , refl)

    finish-beside : (t : L) (k k′ : Limits) → k ⊒ k′ → (u : meets k ≡ false) (u′ : meets k′ ≡ false) → Beside (Old.finish t k u (search t (last t))) (New.finish t k′ u′ (search t (last′ t)))
    finish-beside t k k′ p u u′ = by (follows t)
      where
      by : (last′ t ≡ last t) ⊎ (last t ≡ []) → Beside (Old.finish t k u (search t (last t))) (New.finish t k′ u′ (search t (last′ t)))
      by (inl e) = subst (λ qs → Beside (Old.finish t k u (search t (last t))) (New.finish t k′ u′ (search t qs))) (sym e) (finish-same t k k′ p u u′ (search t (last t)))
      by (inr e) = subst (λ qs → Beside (Old.finish t k u (search t qs)) (New.finish t k′ u′ (search t (last′ t)))) (sym e)
        (inr (inl (Keep.finish-keeps k t k′ u′ (search t (last′ t)) p)))

    mutual

      next-beside : (rs : List R) (t : L) (k k′ : Limits) → k ⊒ k′ → (b b′ : Bool) (u : meets k ≡ b) (u′ : meets k′ ≡ b′) → Beside (Old.next-if rs t k b u) (New.next-if rs t k′ b′ u′)
      next-beside rs       t k k′ p true  b′    u u′ = inr (inl (Keep.next-if-keeps k rs t k′ b′ u′ p))
      next-beside rs       t k k′ p false true  u u′ = inr (inr u′)
      next-beside []       t k k′ p false false u u′ = finish-beside t k k′ p u u′
      next-beside (r ∷ rs) t k k′ p false false u u′ = go-beside rs t k k′ p period u u′ (search t (questions r t))

      go-beside : (rs : List R) (t : L) (k k′ : Limits) → k ⊒ k′ → (d : Maybe Nat) (u : meets k ≡ false) (u′ : meets k′ ≡ false) (s : Next t) → Beside (Old.go rs t k d u s) (New.go rs t k′ d u′ s)
      go-beside rs t k k′ p d u u′ none           = next-beside rs t (narrower k (bounds t)) (narrower k′ (bounds′ t)) (checkpoint t k k′ p) _ _ refl refl
      go-beside rs t k k′ p d u u′ (found q qs o) = inl (refl , p , refl , refl , refl , refl)

    check-beside : (rs : List R) (qs : List Q) (t : L) (k k′ : Limits) → k ⊒ k′ → (b b′ : Bool) (u : meets k ≡ b) (u′ : meets k′ ≡ b′) → Beside (Old.check-if rs qs t k b u) (New.check-if rs qs t k′ b′ u′)
    check-beside rs qs t k k′ p true  b′    u u′ = inr (inl (Keep.check-keeps k rs qs t k′ b′ u′ p))
    check-beside rs qs t k k′ p false true  u u′ = inr (inr u′)
    check-beside rs qs t k k′ p false false u u′ = go-beside rs t k k′ p period u u′ (search t qs)

    onward-beside : (rs : List R) (qs : List Q) (t : L) (k k′ : Limits) → k ⊒ k′ → (d : Maybe Nat) (u : meets k ≡ false) (u′ : meets k′ ≡ false) → Beside (Old.onward rs qs t k d u) (New.onward rs qs t k′ d u′)
    onward-beside rs qs t k k′ p nothing        u u′ = go-beside rs t k k′ p nothing u u′ (search t qs)
    onward-beside rs qs t k k′ p (just (suc d)) u u′ = go-beside rs t k k′ p (just d) u u′ (search t qs)
    onward-beside rs qs t k k′ p (just zero)    u u′ = check-beside rs qs t (narrower k (bounds t)) (narrower k′ (bounds′ t)) (checkpoint t k k′ p) _ _ refl refl

  opened-beside : (rs : List R) (t : L) → Beside (Old.opened rs t) (New.opened rs t)
  opened-beside rs t = next-beside rs t (bounds t) (bounds′ t) (closer t) _ _ refl refl

  module _ (solve : L → Q → L) where
    private
      module O = Old.Given solve
      module N = New.Given solve

      -- What is over stays so, and a known number too.
      settled : (a : Nat) (c c′ : Client) → Over c c′ ⊎ (meets (best c′) ≡ true) → Beside (fst (O.resume a c)) (fst (N.resume a c′))
      settled a (done t k)                c′ (inl p) = inr (inl (⊒-trans k (best c′) (best (fst (N.resume a c′))) p (nested ask bounds′ questions last′ period solve a c′)))
      settled a (waiting _ _ _ _ _ _ _ _) c′ (inl ())
      settled a c                         c′ (inr m) = inr (inr (subst (λ w → meets (best (fst w)) ≡ true) (sym (done-if-known ask bounds′ questions last′ period solve c′ m a)) m))

    stays-beside : (a : Nat) (c c′ : Client) → Beside c c′ → Beside (fst (O.resume a c)) (fst (N.resume a c′))
    stays-beside a       c                          c′                               (inr r)  = settled a c c′ r
    stays-beside a       (done _ _)                 c′                               (inl ())
    stays-beside a       (waiting _ _ _ _ _ _ _ _)  (done _ _)                       (inl ())
    stays-beside zero    (waiting _ _ _ _ _ _ _ _)  (waiting _ _ _ _ _ _ _ _)        (inl r) = inl r
    stays-beside (suc a) (waiting t k d q qs rs u o) (waiting .t k′ .d .q .qs .rs u′ o′) (inl (refl , p , refl , refl , refl , refl)) =
      stays-beside a (Old.onward rs qs (solve t q) k d u) (New.onward rs qs (solve t q) k′ d u′) (onward-beside rs qs (solve t q) k k′ p d u u′)

    -- With the same solves. If the second client knows the number, that lies within the first limits.
    never-behind : (rs : List R) (t : L) (a u : Nat) → let k = best (fst (O.resume a (Old.opened rs t))) ; k′ = best (fst (N.resume a (New.opened rs t))) in
                   (lowest k ≤ u) × (u ≤ highest k) → (lowest k′ ≤ u) × (u ≤ highest k′) → k ⊒ k′
    never-behind rs t a u (l , h) (l′ , h′) = by (fst (O.resume a (Old.opened rs t))) (fst (N.resume a (New.opened rs t))) (stays-beside a (Old.opened rs t) (New.opened rs t) (opened-beside rs t)) l h l′ h′
      where
      by : (c c′ : Client) → Beside c c′ → lowest (best c) ≤ u → u ≤ highest (best c) → lowest (best c′) ≤ u → u ≤ highest (best c′) → best c ⊒ best c′
      by (done _ _)                (done _ _)                (inl ())
      by (done _ _)                (waiting _ _ _ _ _ _ _ _) (inl ())
      by (waiting _ _ _ _ _ _ _ _) (done _ _)                (inl ())
      by (waiting _ _ _ _ _ _ _ _) (waiting _ _ _ _ _ _ _ _) (inl (_ , p , _)) l h l′ h′ = p
      by (done _ _)                c′ (inr (inl p)) l h l′ h′ = p
      by (waiting _ _ _ _ _ _ _ _) c′ (inr (inl ()))
      by c c′ (inr (inr m)) l h l′ h′ = ≤-trans (lowest k) u (lowest k′) l (≤-trans u (highest k′) (lowest k′) h′ meet)
                                      , ≤-trans (highest k′) (lowest k′) (highest k) meet (≤-trans (lowest k′) u (highest k) l′ h)
        where
        k    = best c
        k′   = best c′
        meet = if-true (highest k′) (lowest k′) m
