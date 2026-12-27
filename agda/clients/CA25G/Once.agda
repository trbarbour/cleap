{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA25G. Without the marks, the marked session is CA24I's, request by request. The
-- marks that a schedule notes, and then those that are still open, are together the marks
-- that were open before, in their order. So one line of sessions prices no block twice.
module CA25G.Once where

open import Kics.Base
open import Kics.Bag using (sym ; trans ; cong ; subst)
open import Kics.Runtime using (Decisions ; Status ; exhausted ; cut)
open import CA13H.Language using (Val)
open import CA13H.Store using (Store)
open import CA14C.Program using (map)
open import CA19B.Plan
open import CA23G.Cursor using (first-in ; next-in)
open import CA24I.Session
open import CA25G.Marked

private
  ++-assoc : {B : Set} (xs ys zs : List B) → (xs ++ ys) ++ zs ≡ xs ++ (ys ++ zs)
  ++-assoc []       ys zs = refl
  ++-assoc (x ∷ xs) ys zs = cong (x ∷_) (++-assoc xs ys zs)

  forget-next : {M A : Set} → Onward {M} {A} → Next {A}
  forget-next (gone S)   = gone (forget S)
  forget-next (gave x S) = gave x (forget S)

  left-next : {M A : Set} → Onward {M} {A} → List M
  left-next (gone S)   = open-marks S
  left-next (gave x S) = open-marks S

  forget-prices : {M A : Set} → Prices {M} {A} → Priced {A}
  forget-prices (prices s rs βs) = priced s rs (map snd βs)

  left-prices : {M A : Set} → Prices {M} {A} → List M
  left-prices (prices s rs βs) = map fst βs

module _ {M A : Set} (f : Nat) (δ : Decisions) where

  -- What one step has to satisfy: `n` is CA24I's, and `is` are the marks that were open.
  private
    Agrees : List M → Next {A} → List M × Onward {M} {A} → Set
    Agrees is n (js , o) = (forget-next o ≡ n) × (js ++ left-next o ≡ is)

    seek-agrees : (s : Status) (βs : List (M × Branch A)) → Agrees (map fst βs) (seek f δ s (map snd βs)) (seek′ f δ s βs)
    seek-agrees s []             = refl , refl
    seek-agrees s ((i , β) ∷ βs) = noting (by (judged f δ β))
      where
      noting : {n : Next} {r : List M × Onward {M} {A}} → Agrees (map fst βs) n r → Agrees (i ∷ map fst βs) n (note i r)
      noting (e , l) = e , cong (i ∷_) l
      by : (j : Judged) → Agrees (map fst βs) (judge f δ β j s (map snd βs)) (judge′ f δ β j s βs)
      by passed   = seek-agrees s βs
      by unpaid   = seek-agrees cut βs
      by (paid ε) = open-it (solve β ε)
        where
        open-it : (m : Maybe (Store (width β))) → Agrees (map fst βs) (opened f δ β m s (map snd βs)) (opened′ f δ β m s βs)
        open-it nothing  = seek-agrees s βs
        open-it (just σ) = refl , refl

    ready-agrees : (s : Status) (rs : List Ready) (βs : List (M × Branch A)) → Agrees (map fst βs) (seek-ready f δ s rs (map snd βs)) (seek-ready′ f δ s rs βs)
    ready-agrees s []               βs = seek-agrees s βs
    ready-agrees s (ready β ε ∷ rs) βs = open-it (solve β ε)
      where
      open-it : (m : Maybe (Store (width β))) → Agrees (map fst βs) (opened-ready f δ β m s rs (map snd βs)) (opened-ready′ f δ β m s rs βs)
      open-it nothing  = ready-agrees s rs βs
      open-it (just σ) = refl , refl

    next-agrees : (S : Marked) → Agrees (open-marks S) (next f δ (forget S)) (next′ f δ S)
    next-agrees (marked before     s rs βs) = ready-agrees s rs βs
    next-agrees (marked (on β σ ρ) s rs βs) = by (next-in (width β) σ ρ)
      where
      by : (m : Maybe (Val (width β))) → Agrees (map fst βs) (moved f δ β σ m s rs (map snd βs)) (moved′ f δ β σ m s rs βs)
      by nothing   = ready-agrees s rs βs
      by (just ρ′) = refl , refl

  -- The same for a whole request
  Follows : {B : Set} → Marked {M} {A} → B × Session {A} → List M × (B × Marked {M} {A}) → Set
  Follows S (b , T) (is , b′ , S′) = ((b′ ≡ b) × (forget S′ ≡ T)) × (is ++ open-marks S′ ≡ open-marks S)

  page-follows : (q : Nat) (S : Marked) → Follows S (page f δ q (forget S)) (page′ f δ q S)
  page-follows zero    S = (refl , refl) , refl
  page-follows (suc q) S = by (next′ f δ S) (next f δ (forget S)) (next-agrees S)
    where
    by : (r : List M × Onward) (n : Next) → Agrees (open-marks S) n r → Follows S (behind f δ q n) (behind′ f δ q r)
    by (is , gone S′)   _ (refl , l) = (refl , refl) , l
    by (is , gave x S′) _ (refl , l) = finish (page′ f δ q S′) (page f δ q (forget S′)) (page-follows q S′)
      where
      finish : (r : List M × (List A × Marked)) (p : List A × Session) → Follows S′ p r → Follows S (shown-first x p) (noted f δ is (also f δ x r))
      finish (js , xs , S″) _ ((refl , refl) , l′) = (refl , refl) , trans (++-assoc is js (open-marks S″)) (trans (cong (is ++_) l′) l)

  private
    AgreesOn : List M → Priced {A} → List M × Prices {M} {A} → Set
    AgreesOn is p (js , o) = (forget-prices o ≡ p) × (js ++ left-prices o ≡ is)

    prices-agree : (βs : List (M × Branch A)) → AgreesOn (map fst βs) (price-on f δ (map snd βs)) (price-on′ f δ βs)
    prices-agree []             = refl , refl
    prices-agree ((i , β) ∷ βs) = noting (by (judged f δ β))
      where
      noting : {p : Priced} {r : List M × Prices {M} {A}} → AgreesOn (map fst βs) p r → AgreesOn (i ∷ map fst βs) p (note i r)
      noting (e , l) = e , cong (i ∷_) l
      by : (j : Judged) → AgreesOn (map fst βs) (add f δ β j (map snd βs)) (add′ f δ β j βs)
      by passed   = prices-agree βs
      by unpaid   = refl , refl
      by (paid ε) = finish (price-on′ f δ βs) (prices-agree βs)
        where
        finish : (r : List M × Prices) {p : Priced} → AgreesOn (map fst βs) p r → AgreesOn (map fst βs) (keep (ready β ε) p) (keep′ f δ (ready β ε) r)
        finish (js , prices s rs βs′) (refl , l) = refl , l

  status-follows : (S : Marked) → Follows S (ask-status f δ (forget S)) (ask-status′ f δ S)
  status-follows (marked p cut       rs βs)       = (refl , refl) , refl
  status-follows (marked p exhausted rs [])       = (refl , refl) , refl
  status-follows (marked p exhausted rs (β ∷ βs)) = finish (price-on′ f δ (β ∷ βs)) (prices-agree (β ∷ βs))
    where
    finish : (r : List M × Prices) {q : Priced} → AgreesOn (map fst (β ∷ βs)) q r → Follows (marked p exhausted rs (β ∷ βs)) (settled f δ p rs q) (settled′ f δ p rs r)
    finish (js , prices s rs′ βs′) (refl , l) = (refl , refl) , l

  answer-follows : (r : Request) (S : Marked) → Follows S (answer f δ r (forget S)) (answer′ f δ r S)
  answer-follows (a-page q) S = finish (page′ f δ q S) (page f δ q (forget S)) (page-follows q S)
    where
    finish : (r : List M × (List A × Marked)) (p : List A × Session) → Follows S p r → ((these (fst (snd r)) ≡ these (fst p)) × (forget (snd (snd r)) ≡ snd p)) × (fst r ++ open-marks (snd (snd r)) ≡ open-marks S)
    finish r p ((e , e′) , l) = (cong these e , e′) , l
  answer-follows the-status S = finish (ask-status′ f δ S) (ask-status f δ (forget S)) (status-follows S)
    where
    finish : (r : List M × (Status × Marked)) (p : Status × Session) → Follows S p r → ((it-is (fst (snd r)) ≡ it-is {A} (fst p)) × (forget (snd (snd r)) ≡ snd p)) × (fst r ++ open-marks (snd (snd r)) ≡ open-marks S)
    finish r p ((e , e′) , l) = (cong it-is e , e′) , l

  ----------------------------------------------------------------------
  -- Any schedule on one line of sessions

  final : List Request → Session {A} → Session {A}
  final []       S = S
  final (r ∷ rs) S = final rs (snd (answer f δ r S))

  erased : (rs : List Request) (S : Marked) → (all-replies (run f δ rs S) ≡ replies f δ rs (forget S)) × (forget (left (run f δ rs S)) ≡ final rs (forget S))
  erased []       S = refl , refl
  erased (r ∷ rs) S = finish (answer′ f δ r S) (answer f δ r (forget S)) (fst (answer-follows r S))
    where
    finish : (d : List M × (Reply A × Marked)) (a : Reply A × Session) → (fst (snd d) ≡ fst a) × (forget (snd (snd d)) ≡ snd a)
       → (all-replies (then f δ rs d) ≡ fst a ∷ replies f δ rs (snd a)) × (forget (left (then f δ rs d)) ≡ final rs (snd a))
    finish (is , a , S′) _ (refl , refl) = cong (a ∷_) (fst (erased rs S′)) , snd (erased rs S′)

  -- What is noted, and then what is open, is what was open.
  parted : (rs : List Request) (S : Marked) → all-notes (run f δ rs S) ++ open-marks (left (run f δ rs S)) ≡ open-marks S
  parted []       S = refl
  parted (r ∷ rs) S = finish (answer′ f δ r S) (snd (answer-follows r S))
    where
    finish : (d : List M × (Reply A × Marked)) → fst d ++ open-marks (snd (snd d)) ≡ open-marks S
       → all-notes (then f δ rs d) ++ open-marks (left (then f δ rs d)) ≡ open-marks S
    finish (is , a , S′) l = trans (++-assoc is (all-notes (run f δ rs S′)) _) (trans (cong (is ++_) (parted rs S′)) l)

  ----------------------------------------------------------------------
  -- Once the status is known it stays so, and a question for it prices nothing.

  Known : Marked {M} {A} → Set
  Known (marked p cut       rs βs)       = ⊤
  Known (marked p exhausted rs [])       = ⊤
  Known (marked p exhausted rs (β ∷ βs)) = ⊥

  known-quiet : (S : Marked) → Known S → (fst (ask-status′ f δ S) ≡ []) × (snd (snd (ask-status′ f δ S)) ≡ S)
  known-quiet (marked p cut       rs βs) k = refl , refl
  known-quiet (marked p exhausted rs []) k = refl , refl

  status-known : (S : Marked) → Known (snd (snd (ask-status′ f δ S)))
  status-known (marked p cut       rs βs)       = tt
  status-known (marked p exhausted rs [])       = tt
  status-known (marked p exhausted rs (β ∷ βs)) = finish (price-on′ f δ (β ∷ βs)) (at-end (β ∷ βs))
    where
    AtEnd : Prices {M} {A} → Set
    AtEnd (prices cut       rs βs)       = ⊤
    AtEnd (prices exhausted rs [])       = ⊤
    AtEnd (prices exhausted rs (β ∷ βs)) = ⊥
    kept : (r : List M × Prices) (x : Ready) → AtEnd (snd r) → AtEnd (snd (keep′ f δ x r))
    kept (_ , prices cut       rs βs) x k = tt
    kept (_ , prices exhausted rs []) x k = tt
    at-end : (βs : List (M × Branch A)) → AtEnd (snd (price-on′ f δ βs))
    at-end []             = tt
    at-end ((i , β) ∷ βs) = by (judged f δ β)
      where
      by : (j : Judged) → AtEnd (snd (add′ f δ β j βs))
      by passed   = at-end βs
      by unpaid   = tt
      by (paid ε) = kept (price-on′ f δ βs) (ready β ε) (at-end βs)
    finish : (r : List M × Prices) → AtEnd (snd r) → Known (snd (snd (settled′ f δ p rs r)))
    finish (_ , prices cut       rs βs) k = tt
    finish (_ , prices exhausted rs []) k = tt

  private
    Known-next : Onward {M} {A} → Set
    Known-next (gone S)   = Known S
    Known-next (gave x S) = Known S

    seek-cut : (βs : List (M × Branch A)) → Known-next (snd (seek′ f δ cut βs))
    seek-cut []             = tt
    seek-cut ((i , β) ∷ βs) = by (judged f δ β)
      where
      by : (j : Judged) → Known-next (snd (judge′ f δ β j cut βs))
      by passed   = seek-cut βs
      by unpaid   = seek-cut βs
      by (paid ε) = open-it (solve β ε)
        where
        open-it : (m : Maybe (Store (width β))) → Known-next (snd (opened′ f δ β m cut βs))
        open-it nothing  = seek-cut βs
        open-it (just σ) = tt

    -- With a known status, or none left to price
    Fixed : Status → List (M × Branch A) → Set
    Fixed cut       βs       = ⊤
    Fixed exhausted []       = ⊤
    Fixed exhausted (_ ∷ _)  = ⊥

    row-stays : (s : Status) (βs : List (M × Branch A)) → Fixed s βs → (β : Branch A) (σ : Store (width β)) (rs : List Ready) (ρ : Val (width β)) → Known-next (snd (from-row′ f δ β σ s rs βs ρ))
    row-stays cut       βs k β σ rs ρ = tt
    row-stays exhausted [] k β σ rs ρ = tt

    ready-stays : (s : Status) (βs : List (M × Branch A)) → Fixed s βs → (rs : List Ready) → Known-next (snd (seek-ready′ f δ s rs βs))
    ready-stays cut       βs k []       = seek-cut βs
    ready-stays exhausted [] k []       = tt
    ready-stays s βs k (ready β ε ∷ rs) = open-it (solve β ε)
      where
      open-it : (m : Maybe (Store (width β))) → Known-next (snd (opened-ready′ f δ β m s rs βs))
      open-it nothing  = ready-stays s βs k rs
      open-it (just σ) = row-stays s βs k β σ rs (first-in (width β) σ)

    fixed : (p : Place) (s : Status) (rs : List Ready) (βs : List (M × Branch A)) → Known (marked p s rs βs) → Fixed s βs
    fixed p cut       rs βs k = tt
    fixed p exhausted rs [] k = tt

    next-stays : (S : Marked) → Known S → Known-next (snd (next′ f δ S))
    next-stays (marked before     s rs βs) k = ready-stays s βs (fixed before s rs βs k) rs
    next-stays (marked (on β σ ρ) s rs βs) k = by (next-in (width β) σ ρ)
      where
      by : (m : Maybe (Val (width β))) → Known-next (snd (moved′ f δ β σ m s rs βs))
      by nothing   = ready-stays s βs (fixed (on β σ ρ) s rs βs k) rs
      by (just ρ′) = row-stays s βs (fixed (on β σ ρ) s rs βs k) β σ rs ρ′

  page-stays : (q : Nat) (S : Marked) → Known S → Known (snd (snd (page′ f δ q S)))
  page-stays zero    S k = k
  page-stays (suc q) S k = by (next′ f δ S) (next-stays S k)
    where
    by : (r : List M × Onward) → Known-next (snd r) → Known (snd (snd (behind′ f δ q r)))
    by (is , gone S′)   k′ = k′
    by (is , gave x S′) k′ = page-stays q S′ k′

  -- Whatever pages come in between, only the first question for the status prices.
  after-status : (rs : List Request) (S : Marked) → Known S → Known (left (run f δ rs S))
  after-status []              S k = k
  after-status (a-page q ∷ rs)   S k = after-status rs _ (page-stays q S k)
  after-status (the-status ∷ rs) S k = after-status rs _ (status-known S)
