{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA30N, a call that starts with carried keys, or with none, gives the ordinary results
-- and keeps both accounts. The type of the keys is all that it needs.
module CA30N.SessionRight where

open import Kics.Base
open import Kics.Runtime
open import CA20L.Product using (pair)
open import CA22J.Continue using (Client)
open import CA23R.Routes using (over ; flat)
open import CA23R.Serve using (Going ; Gives)
open import CA29M.Balance using (kept-highest ; kept-spent)
open import CA29M.Scoped using (only)
open import CA29M.Tally using (Kept ; highest ; spent)
open import CA30N.Balance using (run-keeps)
open import CA30N.BothRight using (run-right)
open import CA30N.Session

module _ {A B C : Set} (go : Going A B C) (allowance budget n : Nat) (δ : Decisions) (u : Tree B) (k : Maybe (Known-keys n δ u)) (t : Tree A) where

  private
    s = carried-on allowance budget n δ u go k t

  carried-right : (W : Client A B C) → Gives go W → only s ≡ flat (over W n δ (pair t u))
  carried-right W g = by k
    where
    by : (k : Maybe (Known-keys n δ u)) → only (carried-on allowance budget n δ u go k t) ≡ flat (over W n δ (pair t u))
    by (just k) = run-right go W g allowance n δ u (starting allowance budget n δ u (just k)) (Known-keys.same-part k , Known-keys.all-keys k , tt , tt) t
    by nothing  = run-right go W g allowance n δ u (starting allowance budget n δ u nothing) tt t

  carried-kept : Kept 0 allowance budget s
  carried-kept = by k
    where
    by : (k : Maybe (Known-keys n δ u)) → Kept 0 allowance budget (carried-on allowance budget n δ u go k t)
    by (just k) = run-keeps go allowance n δ u (starting allowance budget n δ u (just k)) refl t
    by nothing  = run-keeps go allowance n δ u (starting allowance budget n δ u nothing) tt t

  carried-entries : highest 0 s ≤ allowance
  carried-entries = kept-highest 0 allowance budget s carried-kept

  carried-work : spent s ≤ budget
  carried-work = kept-spent 0 allowance budget s carried-kept
