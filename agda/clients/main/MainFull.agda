{-# OPTIONS --cubical --guardedness #-}
-- Control: full Cubical Agda as the entry point, with no use of univalence or of
-- any Cubical module. The backend refuses it all the same.
-- expect: CubicalCompilationNotSupported
module MainFull where
open import Interact
open import Plain
main : IO ⊤
main = interact program
