{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA10F, the link to the source: a translation of every member of the family,
-- for a number that is a variable, and CA8's certificate at every fuel. The source
-- side starts at the terms that `certify` generated from the declarations.
module CA10F.Linked where

open import Kics.Base
open import Kics.Runtime
open import Kics.Supplies using (within)
open import Kics.Examples using (upToᴱ; upToᴸ)
open import Link.Places
open import Link.Translate using (Tr; below; inᵗ)
open import Link.Read using (valueᴸ)
open import Link.Correct using (closed-correct)
open import Link.Derive using (derive)
open import Meaning.Demand hiding (join)
open import Search.Certificate
open import Search.Sources using (numᴱ)
open import Search.Programs using (numᴸ)
open import Search.UpTo using (numᵗ)
open import Translated using (upToᵗ)
open import CA10F.Workload

------------------------------------------------------------------------
-- The generated declarations, for any lifted argument

triangleᵗ : TranslatesFor local-links triangle
triangleᵗ = derive ((quote upToᴱ , quote upToᵗ) ∷ []) local-links triangle

looseᵗ : TranslatesFor local-links loose
looseᵗ = derive ((quote upToᴱ , quote upToᵗ) ∷ []) local-links loose

firstOnlyᵗ : TranslatesFor local-links firstOnly
firstOnlyᵗ = derive ((quote upToᴱ , quote upToᵗ) ∷ []) local-links firstOnly

secondOnlyᵗ : TranslatesFor local-links secondOnly
secondOnlyᵗ = derive ((quote upToᴱ , quote upToᵗ) ∷ []) local-links secondOnly

------------------------------------------------------------------------
-- The projections. Each is the program of `triangle` with one field dropped, and it
-- translates the declaration that never had the other field.

private
  -- `upTo` of the newest variable.
  draw : {Γ : Ctx} (s : Supply) → Tr (Γ ▸ nat) nat (call upToᴱ (ε ▹ var here)) (λ γ → upToᴸ (left s) (snd γ)) (below s)
  draw s = call⁺ s (one-arg⁺ (right s) (var⁺ (left (right s)) here)) (upToᵗ (left s))

first-of-triangle : Translates firstOnlyᴱ (λ s n → firstᴸ (triangleᴸ s n))
first-of-triangle s = bind⁺ s (draw (left s)) (var⁺ (right s) here)

-- The second field keeps the place that it has in the pair.
second-of-triangle : Translates secondOnlyᴱ (λ s n → secondᴸ (triangleᴸ s n))
second-of-triangle s = bind⁺ s (draw (left s)) (inᵗ (within (false ∷ true ∷ []) (right s)) (draw (left (right (right s)))))

------------------------------------------------------------------------
-- The family

source-of : (f : Family) → Nat → Exp ∅ (type f)
source-of full        n = call triangleᴱ (ε ▹ numᴱ n)
source-of lazy-first  n = call firstOnlyᴱ (ε ▹ numᴱ n)
source-of lazy-second n = call secondOnlyᴱ (ε ▹ numᴱ n)
source-of independent n = call looseᴱ (ε ▹ numᴱ n)
source-of chain       n = call upToᴱ (ε ▹ numᴱ n)

private
  called : {τ : Ty} {e : Exp (∅ ▸ nat) τ} (f : Supply → Curried (∅ ▸ nat) _) → Translates {∅ ▸ nat} {τ} e f
         → (n : Nat) → Translates {∅} {τ} (call e (ε ▹ numᴱ n)) (λ s → f (left s) (numᴸ n))
  called f t n s = call⁺ s (one-arg⁺ (right s) (numᵗ n (left (right s)))) (t (left s))

translated : (f : Family) (n : Nat) → Translates {∅} {type f} (source-of f n) (program f n)
translated full        = called triangleᴸ triangleᵗ
translated lazy-first  = called (λ s n → firstᴸ (triangleᴸ s n)) first-of-triangle
translated lazy-second = called (λ s n → secondᴸ (triangleᴸ s n)) second-of-triangle
translated independent = called looseᴸ looseᵗ
translated chain       = called upToᴸ upToᵗ

translation-of : (f : Family) (n : Nat) → Translation {type f} (source-of f n) (tree f n)
translation-of f n = closed-correct (program f n) (translated f n [])

certified : (f : Family) (n fuel : Nat) → Certificate {type f} (source-of f n) (tree f n) fuel (result f n fuel)
certified f n = certificate (tree f n) (translation-of f n)
