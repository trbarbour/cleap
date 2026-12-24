{-# OPTIONS --cubical --guardedness #-}

-- Control: the client `exchange` on the quotient, after computing a
-- representative. Agda accepts it; the backend refuses its mode.
-- expect: CubicalCompilationNotSupported
module MainQuotient where

open import Agda.Builtin.IO
open import Agda.Builtin.String using (String)
open import Agda.Builtin.Unit
open import Cubical.Data.Nat.Properties using (isSetℕ)
open import Cubical.HITs.SetQuotients using ([_])
open import Kics.Base using ([]; fst)
open import CA9B.Keys
open import CA9B.Clients using (run)
open import CA9B.Examples using (exchange)
open import CA9B.Quotient
open import CA9B.Script using (showAnswer)

{-# FOREIGN GHC import qualified Data.Text.IO as T #-}
postulate putStr : String → IO ⊤
{-# COMPILE GHC putStr = T.putStr #-}

main : IO ⊤
main = putStr (showAnswer (fst (run (Observed.quotients _≟_ isSetℕ) exchange [ [] ])))
