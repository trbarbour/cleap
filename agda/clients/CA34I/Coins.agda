{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA34I, the first user of the driver: the landed coins. This is all that is written for them.
module CA34I.Coins where

open import Kics.Base
open import Saved.Coins using (coins; payment; redrawn)
open import CA34I.Driver using (Client; pair)

coin-client : Client
coin-client = record { queries = coins ; width = 4 ; fits = λ { (payment _ _ _) → refl ; (redrawn _ _ _) → refl } ; parts = pair }
