{-# OPTIONS --safe --cubical-compatible #-}

-- What is known about each declaration of a registry, held as the proof itself and
-- not as a remark about one. `Covered R` is a type computed from `R`: a row for
-- each entry, about its own source term and program, in the order in which they
-- were certified. So a row that is missing, or that has the name or the proof of
-- another declaration, is a type error.
module Link.Evidence where

open import Kics.Base
open import Kics.Bag
open import Kics.Runtime
open import Kics.Lift using (_>>=_; _>>_; vArg)
open import Link.Certify using (Registry; FunLink; fun-link; check)
open import Link.Statement
open import Link.Read using (Lifted; observe)
open import Link.Correct using (closed-correct)
open import Link.Places using (Curried; Translates)
open import Meaning.Demand using (Ctx; ∅; Ty; Exp; Val)
open import Meaning.Answers using (results)
open import Agda.Builtin.Reflection using (Name; Term; TC; def; agda-sort; lit; name; checkType; unify)

-- Both bags computed, and compared.
Computed : {τ : Ty} → Exp ∅ τ → (Supply → Lifted τ) → Set
Computed {τ} e f = SameBag (results e) (fst (runAll (observe τ (f []))))

-- How a declaration is covered. The constructor shows it, and each has its own
-- premises, so neither kind can pass for the other.
data Evidence : {Γ : Ctx} {τ : Ty} → Exp Γ τ → (Supply → Curried Γ (Lifted τ)) → Set where
  -- by the rules of translation, for all arguments, all callers and all partial demands
  translated : {Γ : Ctx} {τ : Ty} {e : Exp Γ τ} {f : Supply → Curried Γ (Lifted τ)} → Translates e f → Evidence e f
  -- for the closed program alone, by a finite computation
  computed   : {τ : Ty} {e : Exp ∅ τ} {f : Supply → Lifted τ} → Computed e f → Evidence {∅} e f
  -- in both ways, the second as a test of the first
  both-ways  : {τ : Ty} {e : Exp ∅ τ} {f : Supply → Lifted τ} → Translates {∅} e f → Computed e f → Evidence {∅} e f

-- Each kind gives the statement for a closed program.
translated-agrees : {τ : Ty} {e : Exp ∅ τ} (f : Supply → Lifted τ) → Translates {∅} e f → Agrees e f (observe τ)
translated-agrees f t = closed-correct f (t [])

computed-agrees : {τ : Ty} {e : Exp ∅ τ} (f : Supply → Lifted τ) → Computed e f → Agrees e f (observe τ)
computed-agrees {τ} {e} f c = agrees-by e f (observe τ) c

infix 5 _by_
data Row : Name → {Γ : Ctx} {τ : Ty} → Exp Γ τ → (Supply → Curried Γ (Lifted τ)) → Set where
  _by_ : (g : Name) {Γ : Ctx} {τ : Ty} {e : Exp Γ τ} {f : Supply → Curried Γ (Lifted τ)} → Evidence e f → Row g e f

private
  rows : Term → List FunLink → Term
  rows done []                       = done
  rows done (fun-link g fᴸ fᴱ _ ∷ ls) =
    rows (def (quote _×_) (vArg (def (quote Row) (vArg (Agda.Builtin.Reflection.lit (name g)) ∷ vArg (def fᴱ []) ∷ vArg (def fᴸ []) ∷ [])) ∷ vArg done ∷ [])) ls

-- The registry has its newest entry first, and the rows begin with the oldest.
macro
  Covered : Registry → Term → TC ⊤
  Covered R hole = check R >> (checkType (rows (def (quote ⊤) []) (Registry.functions R)) (agda-sort (lit zero)) >>= unify hole)
