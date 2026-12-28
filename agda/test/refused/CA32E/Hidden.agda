{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA32E: two blocks fix different bits for a name that neither shows. They show the same
-- tuples. With the name shown they are apart.
-- expect: UnequalTerms
-- because: false != true
module CA32E.Hidden where

open import Kics.Base
open import CA32E.Apart
open import CA32E.Controls using (hides ; shows)

accepted : conflict (marks (shows true)) (marks (shows false)) ≡ true
accepted = refl

refused : conflict (marks (hides true)) (marks (hides false)) ≡ true
refused = refl
