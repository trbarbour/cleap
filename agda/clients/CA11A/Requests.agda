{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA11A: requests to the providers that search, `<program> <n> <fuel> <fuel> <a> <b>`.
-- Program 0 is `upTo n`, 1 is the pair of zeros, and 2 is CA10F's `triangle n`. The two
-- fuels are for the two providers. The value asked about is `a`, or the pair of `a` and `b`.
module CA11A.Requests where

open import Kics.Base
open import Meaning.Demand using (Ty; nat; _⊗_; Val)
open import Search.Programs using (up-to; two-zeros)
import CA10F.Workload as W
open import CA10A.Consumer using (Provided)
open import CA10J.Linked
open import CA11A.Report
open import Agda.Builtin.String using (String)

Provider : Set
Provider = (p : Linked) → Nat → Provided {ty p} (source p)

asked : (τ : Ty) → Nat → Nat → Val τ
asked nat     a b = a
asked (σ ⊗ τ) a b = asked σ a a , asked τ b b

programs : Nat → Nat → Maybe Linked
programs 0 n = just (query (up-to n))
programs 1 n = just (query two-zeros)
programs 2 n = just (member W.full n)
programs _ _ = nothing

serve : Provider → Provider → String → String
serve P Q = answering λ { (k ∷ n ∷ f ∷ g ∷ a ∷ b ∷ []) → go (programs k n) f g a b ; _ → nothing }
  where
  go : Maybe Linked → (f g a b : Nat) → Maybe String
  go (just p) f g a b = just (report {ty p} {source p} (P p f) (Q p g) (asked (ty p) a b))
  go nothing  f g a b = nothing
