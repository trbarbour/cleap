{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA29G, the theorems: the row, route and result with number k are the k-th of the
-- search's own successes, for every request, earlier decisions, fuel and number. If the
-- request covers the plan, CA25F's selection gives the same.
module CA29G.Exact where

open import Kics.Base
open import Kics.Bag using (each ; sym ; trans ; cong ; subst)
open import Kics.Runtime using (Decisions ; Tree)
open import CA14C.Program using (Keys ; Bits ; map)
open import CA19B.Plan using (Plan ; tree)
open import CA20C.Assign using (assigned ; fate)
open import CA20C.Ends using (End ; won ; lost ; halted)
open import CA20C.Order using (assignments)
open import CA20C.Partition using (Covers)
open import CA22G.Exact using (_!_ ; mapped)
open import CA24L.Slice using (own-place)
open import CA25F.Exact using (won-row ; successes ; exact)
open import CA25F.Select using (Won ; selected)
open import CA27P.Blocks using (Result ; result-of ; chosen)
open import CA27P.Exact using (as-in-search)
open import CA29G.Route

module _ {A : Set} (m : Nat) (ws : Keys m) (δ : Decisions) (f : Nat) (p : Plan A) where

  private
    end : Bits m → End A
    end = replayed m ws δ f p

    again : Won m A → Maybe (Won m A)
    again (ρ , _) = with-end m ws δ f p ρ (end ρ)

    -- Each success is the end of its row's own path, so following that path once more gives it.
    member : (ρs : List (Bits m)) (k : Nat) (w : Won m A) → each (map (own-place m ws f δ (tree p)) ρs) won-row ! k ≡ just w → again w ≡ just w
    member []       k w ()
    member (ρ ∷ ρs) k w e = by (end ρ) refl k e
      where
      L = each (map (own-place m ws f δ (tree p)) ρs) won-row
      by : (n : End A) → end ρ ≡ n → (k : Nat) → (won-row (ρ , n) ++ L) ! k ≡ just w → again w ≡ just w
      by (r , won v)  q zero    e = trans (sym (cong (λ { (just w) → again w ; nothing → nothing }) e)) (trans (cong (with-end m ws δ f p ρ) q) e)
      by (r , won v)  q (suc k) e = member ρs k w e
      by (r , lost)   q k       e = member ρs k w e
      by (r , halted) q k       e = member ρs k w e

    same-row : (c : Maybe (Bits m × Result m ws δ)) (s : Maybe (Won m A)) → mapped (result-of m ws δ) c ≡ mapped (λ (ρ , _ , v) → ρ , v) s
             → ((w : Won m A) → s ≡ just w → again w ≡ just w) → with-route m ws δ f p c ≡ s
    same-row nothing        nothing            e h = refl
    same-row nothing        (just _)           () h
    same-row (just _)       nothing            () h
    same-row (just (ρ , g)) (just (ρ′ , r , v)) e h = trans (cong (λ ρ → with-end m ws δ f p ρ (end ρ)) row) (h (ρ′ , r , v) refl)
      where
      row : ρ ≡ ρ′
      row = cong (λ { (just (ρ , _)) → ρ ; nothing → ρ }) e

  -- The k-th success of the search, whole. Past the end both are nothing.
  route-exact : (k : Nat) → routed-row m ws δ f p k ≡ successes m ws f δ (tree p) ! k
  route-exact k = same-row (chosen m (solved m ws δ f p) k) (successes m ws f δ (tree p) ! k) (as-in-search m ws δ f p k) (member (assignments m ws δ) k)

  as-CA25F : Covers m ws δ (tree p) → (k : Nat) → routed-row m ws δ f p k ≡ selected m ws f δ (tree p) k
  as-CA25F c k = trans (route-exact k) (sym (exact m ws f δ (tree p) c k))

  -- So the block's label, applied to the row, is what the plan returns on the route.
  label-right : (k : Nat) → mapped (result-of m ws δ) (chosen m (solved m ws δ f p) k) ≡ mapped (λ (ρ , _ , v) → ρ , v) (routed-row m ws δ f p k)
  label-right k = trans (as-in-search m ws δ f p k) (cong (mapped (λ (ρ , _ , v) → ρ , v)) (sym (route-exact k)))

  -- Any row that the search counts as a success is replayed to that success.
  replay-of-success : (k : Nat) (ρ : Bits m) (r : _) (v : A) → successes m ws f δ (tree p) ! k ≡ just (ρ , r , v) → with-end m ws δ f p ρ (replayed m ws δ f p ρ) ≡ just (ρ , r , v)
  replay-of-success k ρ r v e = member (assignments m ws δ) k (ρ , r , v) e
