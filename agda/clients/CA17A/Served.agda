{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA17A, the same of the search by rounds as a client names it, CA11J.Rounds: after
-- any requests to a session that began with `by-rounds first t`, the answers served are a
-- beginning of the sorted list, and all of it when the state is `exhausted`.
module CA17A.Served where

open import Kics.Base
open import Kics.Bag hiding (keep)
open import Kics.Runtime
open import CA11F.Machine using (item)
open import CA11J.Rounds using (Session; session; Request; _answers-within_; by-rounds; resumed; paused; state-of; serve; serve-on)
open import CA11J.RoundsCertified using (Same; more-is)
open import CA14G.Machine using (module Keep)
open import CA14G.Demand using (requests; given; Done)
open import CA14G.Rounds using (Empty)
open import CA17A.Sorting using (map; sort)
open import CA17A.Order
open import CA17A.Prefix using (by-one; unit-prefix; unit-complete)

private variable
  A : Set

private
  -- CA11J.RoundsCertified proves this link too, but the name of its list of pairs is private.
  one-step : (k q : Nat) (s : Keep.Search A) → Keep.gap (Keep.ask by-one k q s) ≡ Keep.gap s
  one-step zero    q       s                                                     = refl
  one-step (suc k) zero    s                                                     = refl
  one-step (suc k) (suc q) (Keep.search′ g (Keep.state vs [] []))                = refl
  one-step (suc k) (suc q) (Keep.search′ g (Keep.state vs [] (w ∷ ws)))          = one-step (suc k) q _
  one-step (suc k) (suc q) (Keep.search′ g (Keep.state vs (item n δ t ∷ ps) ws)) = one-step (Keep.still t k) q _

  pairs : List Request → List (Nat × Nat)
  pairs []                          = []
  pairs ((k answers-within q) ∷ rs) = (k , q) ∷ pairs rs

  as-requests : (rs : List Request) (s : Session A) → Same rs s (requests by-one (pairs rs) (resumed s))
  as-requests []                                  s = refl , refl
  as-requests {A = A} ((k answers-within q) ∷ rs) s = subst (λ m → Reached m (after a)) (sym (more-is k q s)) (go a (one-step k q (resumed s)))
    where
    a = Keep.ask by-one k q (resumed s)

    after : Keep.Search A → List (List A) × Keep.Search A
    after a = (fst c ∷ fst r) , snd r
      where
      c = Keep.collect (Keep.now′ a)
      r = requests by-one (pairs rs) (Keep.search′ (Keep.gap a) (snd c))

    Reached : List A × Session A → List (List A) × Keep.Search A → Set
    Reached m r = (given (fst r) ≡ fst (serve-on rs m)) × (snd r ≡ resumed (snd (serve-on rs m)))

    go : (a : Keep.Search A) → Keep.gap a ≡ zero → Reached (paused a) (after a)
    go (Keep.search′ .zero (Keep.state vs ps ws)) refl = cong (_ ++_) (fst rest) , snd rest
      where rest = as-requests rs (session ps ws)

  nothing-left : (s : Session A) → Exhausted (state-of s) → Empty (Keep.latest (Keep.now′ (resumed s))) × Done (Keep.now′ (resumed s))
  nothing-left (session [] [])      e = tt , (tt , tt)
  nothing-left (session [] (_ ∷ _)) ()
  nothing-left (session (_ ∷ _) _)  ()

module _ {A : Set} (first : Nat) (t : Tree A) (rs : List Request) where

  private
    link = as-requests rs (by-rounds first t)

  in-order : List A
  in-order = map fst (sort (λ o → max first (cost [] t o)) (successes [] t))

  served-prefix : Σ (List A) λ more → in-order ≡ fst (serve rs (by-rounds first t)) ++ more
  served-prefix = let more , e = unit-prefix [] t first (pairs rs) in more , trans e (cong (_++ more) (fst link))

  served-complete : Exhausted (state-of (snd (serve rs (by-rounds first t)))) → fst (serve rs (by-rounds first t)) ≡ in-order
  served-complete e = trans (sym (fst link)) (unit-complete [] t first (pairs rs) (fst over) (snd over))
    where
    over : _
    over = subst (λ s → Empty (Keep.latest (Keep.now′ s)) × Done (Keep.now′ s)) (sym (snd link)) (nothing-left _ e)
