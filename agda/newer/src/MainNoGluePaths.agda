{-# OPTIONS --cubical=no-glue #-}

-- What the mode without Glue adds to the core's: paths, function extensionality
-- and transport at run time. Transport runs as the identity (REPORT-CA7).
module MainNoGluePaths where

open import Agda.Builtin.Cubical.Path using (_≡_)
open import Agda.Builtin.List
open import Agda.Primitive.Cubical using (primTransp; i0)
open import Interact
open import Interface.Choice
open import Reading
open import Plain using (returnAll)

funExt : {A B : Set} {f g : A → B} → (∀ x → f x ≡ g x) → f ≡ g
funExt h i x = h x i

round : (s : Side) → straightFrom (straightTo s) ≡ s
round left  i = left
round right i = right

rounds : (λ s → straightFrom (straightTo s)) ≡ (λ s → s)
rounds = funExt round

along : {A B : Set} → A ≡ B → A → B
along p a = primTransp (λ i → p i) i0 a

convertAll : Route → List Side → List Code
convertAll by-straight ss = map straightTo (along (λ _ → List Side) ss)
convertAll by-crossed  ss = map crossedTo ss

main : IO ⊤
main = interact (run convertAll returnAll)
