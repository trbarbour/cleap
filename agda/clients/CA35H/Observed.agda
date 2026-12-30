{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA35H, what is compared: CA34S's certificate, which is carried along from solve to solve, and CA34H's verdict, made afresh
-- from the ledger alone. Both can say a number, name four members, or ask for something. They look in different orders.
-- The certificate looks from the oldest member on and stops at the first open pair. The verdict looks at everything, from the newest member on, and takes
-- two members for neighbours as long as nobody knows that they are apart.
module CA35H.Observed where

open import Kics.Base
open import CA30R.Spend using (Question ; pair)
open import CA34H.Cliques using (Four ; Verdict ; number-is ; crowded ; lacking)
open import CA34S.Certificate

private variable
  n : Nat

-- What can be compared always: the number, if there is one
count-of : Verdict n → Maybe Nat
count-of (number-is u) = just u
count-of (crowded _ _) = nothing
count-of (lacking _ _) = nothing

-- All that can be said about the other one.
--   * A number is said by both, and it is the same.
--   * Four members that the certificate names are among those of the verdict.
--   * A triple that the certificate waits for is the one that the verdict names first.
--   * If the certificate waits for a pair, the verdict names four members, or that pair is in its list.
Agree : Certificate n → Verdict n → Set
Agree (counted u)         (number-is v)  = u ≡ v
Agree (refused f)         (crowded g gs) = f ∈ (g ∷ gs)
Agree (adding _ _ q _)    (lacking r _)  = q ≡ r
Agree (pairing _ a b _)   (crowded _ _)  = ⊤
Agree (pairing _ a b _)   (lacking r rs) = pair a b ∈ (r ∷ rs)
Agree _                   _              = ⊥

-- Everything that either of them says first, names included
data Said (n : Nat) : Set where
  number   : Nat → Said n
  together : Four n → Said n
  asks     : Question n → Said n

certificate-says : Certificate n → Said n
certificate-says (pairing _ a b _) = asks (pair a b)
certificate-says (adding _ _ q _)  = asks q
certificate-says (counted u)       = number u
certificate-says (refused f)       = together f

verdict-says : Verdict n → Said n
verdict-says (number-is u) = number u
verdict-says (crowded f _) = together f
verdict-says (lacking q _) = asks q
