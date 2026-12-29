{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA33F, a client whose ledger and questions carry something more. If it is asked plain
-- questions only, and nobody looks at what is added, it does what the client without it does.

module CA33F.Plain where

open import Kics.Base
open import Kics.Bag using (sym ; trans ; cong)
open import CA30R.Ledger using (Limits)
open import CA31E.Resume using (meets)
open import CA31R.Client
open import CA33F.Tail using (every)

module _ {L Q L′ Q′ R : Set} (ask : L → Q → Bool) (ask′ : L′ → Q′ → Bool) (bare : L′ → L) (plain : Q → Q′) (asks-same : (t : L′) (q : Q) → ask′ t (plain q) ≡ ask (bare t) q)
         (bounds : L → Limits) (questions : R → L → List Q) (last : L → List Q) (period : Maybe Nat) where

  private
    module C  = Clients R ask
    module C′ = Clients R ask′
    module Old = C.Between bounds questions last period
    module New = C′.Between (λ t → bounds (bare t)) (λ r t → every plain (questions r (bare t))) (λ t → every plain (last (bare t))) period

    differ : {A : Set} → true ≡ false → A
    differ ()

  Same : C.Client → C′.Client → Set
  Same (C.done t k)                 (C′.done t′ k′)                       = (bare t′ ≡ t) × (k ≡ k′)
  Same (C.done _ _)                 (C′.waiting _ _ _ _ _ _ _ _)           = ⊥
  Same (C.waiting _ _ _ _ _ _ _ _)  (C′.done _ _)                         = ⊥
  Same (C.waiting t k d q qs rs _ _) (C′.waiting t′ k′ d′ q′ qs′ rs′ _ _) = (bare t′ ≡ t) × ((k ≡ k′) × ((d ≡ d′) × ((plain q ≡ q′) × ((every plain qs ≡ qs′) × (rs ≡ rs′)))))

  best-same : (c : C.Client) (c′ : C′.Client) → Same c c′ → C.best c ≡ C′.best c′
  best-same (C.done _ _)                (C′.done _ _)                (_ , e)     = e
  best-same (C.done _ _)                (C′.waiting _ _ _ _ _ _ _ _) ()
  best-same (C.waiting _ _ _ _ _ _ _ _) (C′.done _ _)                ()
  best-same (C.waiting _ _ _ _ _ _ _ _) (C′.waiting _ _ _ _ _ _ _ _) (_ , e , _) = e

  private
    Alike : (t : L′) → C.Next (bare t) → C′.Next t → Set
    Alike t C.none           C′.none             = ⊤
    Alike t C.none           (C′.found _ _ _)    = ⊥
    Alike t (C.found _ _ _)  C′.none             = ⊥
    Alike t (C.found q qs _) (C′.found q′ qs′ _) = (plain q ≡ q′) × (every plain qs ≡ qs′)

    mutual

      search-same : (t : L′) (qs : List Q) → Alike t (C.search (bare t) qs) (C′.search t (every plain qs))
      search-same t []       = tt
      search-same t (q ∷ qs) = search-if-same t q qs _ _ refl refl

      search-if-same : (t : L′) (q : Q) (qs : List Q) (b b′ : Bool) (o : ask (bare t) q ≡ b) (o′ : ask′ t (plain q) ≡ b′) →
                       Alike t (C.search-if (bare t) q qs b o) (C′.search-if t (plain q) (every plain qs) b′ o′)
      search-if-same t q qs true  true  o o′ = refl , refl
      search-if-same t q qs false false o o′ = search-same t qs
      search-if-same t q qs true  false o o′ = differ (trans (sym o) (trans (sym (asks-same t q)) o′))
      search-if-same t q qs false true  o o′ = differ (trans (sym o′) (trans (asks-same t q) o))

    finish-same : (t : L′) (k : Limits) (u u′ : meets k ≡ false) (s : C.Next (bare t)) (s′ : C′.Next t) → Alike t s s′ → Same (Old.finish (bare t) k u s) (New.finish t k u′ s′)
    finish-same t k u u′ C.none          C′.none          h       = refl , refl
    finish-same t k u u′ C.none          (C′.found _ _ _) ()
    finish-same t k u u′ (C.found _ _ _) C′.none          ()
    finish-same t k u u′ (C.found _ _ _) (C′.found _ _ _) (e , f) = refl , refl , refl , e , f , refl

    mutual

      next-same : (rs : List R) (t : L′) (k : Limits) (b b′ : Bool) (u : meets k ≡ b) (u′ : meets k ≡ b′) → Same (Old.next-if rs (bare t) k b u) (New.next-if rs t k b′ u′)
      next-same rs       t k true  true  u u′ = refl , refl
      next-same rs       t k true  false u u′ = differ (trans (sym u) u′)
      next-same rs       t k false true  u u′ = differ (trans (sym u′) u)
      next-same []       t k false false u u′ = finish-same t k u u′ _ _ (search-same t (last (bare t)))
      next-same (r ∷ rs) t k false false u u′ = go-same rs t k period u u′ _ _ (search-same t (questions r (bare t)))

      go-same : (rs : List R) (t : L′) (k : Limits) (d : Maybe Nat) (u u′ : meets k ≡ false) (s : C.Next (bare t)) (s′ : C′.Next t) → Alike t s s′ →
                Same (Old.go rs (bare t) k d u s) (New.go rs t k d u′ s′)
      go-same rs t k d u u′ C.none          C′.none          h       = next-same rs t (narrower k (bounds (bare t))) _ _ refl refl
      go-same rs t k d u u′ C.none          (C′.found _ _ _) ()
      go-same rs t k d u u′ (C.found _ _ _) C′.none          ()
      go-same rs t k d u u′ (C.found _ _ _) (C′.found _ _ _) (e , f) = refl , refl , refl , e , f , refl

    check-same : (rs : List R) (qs : List Q) (t : L′) (k : Limits) (b b′ : Bool) (u : meets k ≡ b) (u′ : meets k ≡ b′) →
                 Same (Old.check-if rs qs (bare t) k b u) (New.check-if rs (every plain qs) t k b′ u′)
    check-same rs qs t k true  true  u u′ = refl , refl
    check-same rs qs t k true  false u u′ = differ (trans (sym u) u′)
    check-same rs qs t k false true  u u′ = differ (trans (sym u′) u)
    check-same rs qs t k false false u u′ = go-same rs t k period u u′ _ _ (search-same t qs)

    onward-same : (rs : List R) (qs : List Q) (t : L) (t′ : L′) → bare t′ ≡ t → (k : Limits) (d : Maybe Nat) (u u′ : meets k ≡ false) →
                  Same (Old.onward rs qs t k d u) (New.onward rs (every plain qs) t′ k d u′)
    onward-same rs qs _ t refl k nothing        u u′ = go-same rs t k nothing u u′ _ _ (search-same t qs)
    onward-same rs qs _ t refl k (just (suc d)) u u′ = go-same rs t k (just d) u u′ _ _ (search-same t qs)
    onward-same rs qs _ t refl k (just zero)    u u′ = check-same rs qs t (narrower k (bounds (bare t))) _ _ refl refl

  opened-same : (rs : List R) (t : L′) → Same (Old.opened rs (bare t)) (New.opened rs t)
  opened-same rs t = next-same rs t (bounds (bare t)) _ _ refl refl

  module _ (solve : L → Q → L) (solve′ : L′ → Q′ → L′) (learns-same : (t : L′) (q : Q) → bare (solve′ t (plain q)) ≡ solve (bare t) q) where
    private
      module O = Old.Given solve
      module N = New.Given solve′

    resume-same : (a : Nat) (c : C.Client) (c′ : C′.Client) → Same c c′ → Same (fst (O.resume a c)) (fst (N.resume a c′))
    resume-same a       (C.done _ _)                 (C′.done _ _)                 h  = h
    resume-same a       (C.done _ _)                 (C′.waiting _ _ _ _ _ _ _ _)  ()
    resume-same a       (C.waiting _ _ _ _ _ _ _ _)  (C′.done _ _)                 ()
    resume-same zero    (C.waiting _ _ _ _ _ _ _ _)  (C′.waiting _ _ _ _ _ _ _ _)  h  = h
    resume-same (suc a) (C.waiting _ k d q qs rs u _) (C′.waiting t .k .d _ _ .rs u′ _) (refl , refl , refl , refl , refl , refl) =
      resume-same a (Old.onward rs qs (solve (bare t) q) k d u) (New.onward rs (every plain qs) (solve′ t (plain q)) k d u′)
        (onward-same rs qs (solve (bare t) q) (solve′ t (plain q)) (learns-same t q) k d u u′)

    same-limits : (rs : List R) (t : L′) (a : Nat) → C.best (fst (O.resume a (Old.opened rs (bare t)))) ≡ C′.best (fst (N.resume a (New.opened rs t)))
    same-limits rs t a = best-same _ _ (resume-same a (Old.opened rs (bare t)) (New.opened rs t) (opened-same rs t))
