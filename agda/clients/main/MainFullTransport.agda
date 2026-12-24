{-# OPTIONS --cubical --guardedness #-}
-- The conversion is transport along univalence itself.
-- expect: CubicalCompilationNotSupported
module MainFullTransport where
open import Cubical.Foundations.Prelude using (transport; sym)
open import Cubical.Foundations.Univalence using (ua)
open import Interact
open import Interface.Choice
open import Univalence.Bridge using (asEquiv)
open import Reading
main : IO ⊤
main = interact (run (λ { by-straight → map (transport (ua (asEquiv straight)))
                        ; by-crossed  → map (transport (ua (asEquiv crossed))) })
                     (λ { by-straight → map (transport (sym (ua (asEquiv straight))))
                        ; by-crossed  → map (transport (sym (ua (asEquiv crossed)))) }))
