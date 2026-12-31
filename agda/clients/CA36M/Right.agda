{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA36M, the credit from a known beginning at CA32M's desk that declines, for every client of Saved.Opening,
-- every store and every way of writing. The text is at T.
--
--   `all-come`   with that credit, and enough of the rest (CA35M's `Others`), all pages come;
--   `needs-it`   who is told all pages had what the search needs, whatever the rest was. So if the query's tree is
--                one of CA36M.Real's worst ones, that was all of the credit planned.
module CA36M.Right where

open import Kics.Base
open import Kics.Bag using (sym ; trans ; cong ; subst)
open import Kics.Runtime using (_≤_ ; ≤-refl)
open import CA11F.Machine using (length)
open import CA11J.Rounds using (Request)
open import CA11J.RoundsStores using () renaming (Keeping to Store)
open import CA19J.Runs using (≤-trans ; quotas)
open import CA20J.Checkpoint using (all-of-it)
open import CA22B.Text using (Symbol)
open import CA27Q.Shared as S using ()
open import CA32M.Moving
open import CA34M.Desk using (pages-told)
open import CA34M.Schedules using (replay)
open import CA35M.Exact using (stops-are)
open import CA35M.Traces using (replay-for)
import CA35M.Right as Exact
open import CA36M.Partial
open import CA36M.Real
open import Saved.Opening using (Queries)

module _ (Q : Queries) (wire : S.Seen Q → List Symbol) (notice full : List Symbol) where
  open Queries Q

  module _ (q : Query) (start : Nat) where
    private
      N = all-of-it start (tree q)

      as-needed : (T : Nat) (rs : List Request) → replay-for T (Exact.trace Q wire notice full q start T rs) rs ≡ needs start T rs (tree q)
      as-needed T rs = cong (replay T) (sym (stops-are rs (quotas rs) (from start T (tree q)) (≤-refl (quotas rs))))

    all-come : (b : Budget) (limit T j : Nat) (h : Store) (rs : List Request) (end : Maybe Nat) → Ends-at start T end (tree q)
             → T ≤ N → Exact.Others Q wire notice full q start b limit T rs → (c : Nat) → reserve T (shown start T j (tree q)) end rs ≡ just c → c ≤ Budget.credit b
             → Exact.said Q wire notice full q start b limit T h rs ≡ Exact.in-full-from Q wire notice full q start T rs
    all-come b limit T j h rs end e v o c i p = Exact.all-come Q wire notice full q start b limit T h rs v o (subst (_≤ Budget.credit b) (sym (as-needed T rs)) (by (enough start T j rs (tree q) end e)))
      where
      by : (Σ Nat λ c → (reserve T (shown start T j (tree q)) end rs ≡ just c) × (needs start T rs (tree q) ≤ c)) → needs start T rs (tree q) ≤ Budget.credit b
      by (d , (k , l)) = ≤-trans (needs start T rs (tree q)) d (Budget.credit b) l (subst (_≤ Budget.credit b) (same (trans (sym i) k)) p)
        where
        same : {a b : Nat} → just a ≡ just b → a ≡ b
        same {a} e = cong or-else e
          where
          or-else : Maybe Nat → Nat
          or-else (just n) = n
          or-else nothing  = a

    needs-it : (b : Budget) (limit T : Nat) (h : Store) (r : Request) (rs : List Request) → T ≤ N → quotas (r ∷ rs) ≤ Budget.allowance b
             → length (r ∷ rs) ≤ pages-told (Exact.said Q wire notice full q start b limit T h (r ∷ rs)) → needs start T (r ∷ rs) (tree q) ≤ Budget.credit b
    needs-it b limit T h r rs v p l = subst (_≤ Budget.credit b) (as-needed T (r ∷ rs)) (Exact.for-replies Q wire notice full q start b limit T h r rs v p l)
