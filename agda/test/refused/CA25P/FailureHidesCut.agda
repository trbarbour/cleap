{-# OPTIONS --safe --cubical-compatible #-}

-- The client gives no answer, and the search below the pairs was cut. The end is called complete.
-- expect: UnequalTerms
-- because: cut != exhausted of type Status
module CA25P.FailureHidesCut where

open import Kics.Base
open import Kics.Runtime
open import CA13A.Stream using (yield ; done)
open import CA13I.Replay using (trace)
open import CA23R.Routes using (tracing ; going-on)
open import CA25P.Controls
open import CA25P.Scoped

accepted : Joining.in-scope (going-on never) 2 [] dear-last five-six ≡ done cut
accepted = refl

refused : Joining.in-scope (going-on never) 2 [] dear-last five-six ≡ done exhausted
refused = refl
