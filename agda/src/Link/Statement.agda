{-# OPTIONS --safe --cubical-compatible #-}

-- What CA4 is to prove, as a type. Nothing here proves it in general.
module Link.Statement where

open import Kics.Base
open import Kics.Bag
open import Kics.Lift using (_>>=_; _>>_; vArg)
open import Kics.Runtime
open import Link.Certify
open import Meaning.Demand using (Ty; Exp; ∅; Val; _yields_)
open import Meaning.Answers using (results; results≅)
open import Agda.Builtin.Reflection using (Name; Term; Type; TC; pi; def; agda-sort; lit; abs; var; con; getType; checkType; unify; typeError; nameErr; strErr)
  renaming (primQNameEquality to _==ⁿ_)

-- One program. For every value, the ways of deriving it in the source and the
-- ways of reaching it in the observed tree are in one-to-one correspondence. It
-- says nothing about the order in which either side lists them.
Agrees : {τ : Ty} {T : Set} → Exp ∅ τ → (Supply → T) → (T → Tree (Val τ)) → Set
Agrees e program observe = ∀ v → (e yields v) ≅ Derivation [] (observe (program [])) v

-- `AgreesFor R f`: the statement for the declaration `f`, with the source term,
-- the program and the observer that the registry has for it.
macro
  AgreesFor : Registry → Name → Term → TC ⊤
  AgreesFor R f hole =
    check R >> (lookup (Registry.functions R) >>= λ where
      (fun-link _ fᴸ fᴱ _) → resultType fᴸ >>= λ Tᴸ → observerOf Tᴸ (Registry.types R) >>= λ obs →
        checkType (def (quote Agrees) (vArg (def fᴱ []) ∷ vArg (def fᴸ []) ∷ vArg (def obs []) ∷ []))
                  (agda-sort (Agda.Builtin.Reflection.lit zero)) >>=
        unify hole)
    where
    lookup : List FunLink → TC FunLink
    lookup []       = refuse (nameErr f ∷ strErr " has no entry in the registry" ∷ [])
    lookup (l ∷ ls) with f ==ⁿ FunLink.source l
    ... | true  = Agda.Builtin.Reflection.returnTC l
    ... | false = lookup ls

    resultType : Name → TC Name
    resultType fᴸ = getType fᴸ >>= λ where
      (pi _ (abs _ (def T []))) → Agda.Builtin.Reflection.returnTC T
      _ → refuse (nameErr f ∷ strErr " takes arguments; the statement is about closed programs" ∷ [])

    observerOf : Name → List TypeLink → TC Name
    observerOf T []       = refuse (nameErr T ∷ strErr " has no observer in the registry" ∷ [])
    observerOf T (t ∷ ts) with T ==ⁿ TypeLink.target t
    ... | true  = Agda.Builtin.Reflection.returnTC (TypeLink.observer t)
    ... | false = observerOf T ts

-- The theorem itself. The generator is a command of the host and no function on
-- `Exp`, so a proof for all programs has to go through one: `lower`, a lifting of
-- source terms. What is left for a declaration `f` is that `fᴸ` and `lower fᴱ`
-- have the same observations.
module _ (Lifted : Ty → Set) (observe : (τ : Ty) → Lifted τ → Tree (Val τ)) where
  Preserves : ({τ : Ty} → Exp ∅ τ → Supply → Lifted τ) → Set
  Preserves lower = {τ : Ty} (e : Exp ∅ τ) → Agrees e (lower e) (observe τ)

------------------------------------------------------------------------
-- A finite check gives the statement for one program: both sides have a complete
-- list of their own, and here the lists hold the same positions.

flip≅ : {A B : Set} → A ≅ B → B ≅ A
flip≅ c = record { to = from c ; from = to c ; from-to = to-from c ; to-from = from-to c }

SameBag : {A : Set} → List A → List A → Set
SameBag {A} xs ys = (v : A) → v ∈ xs ≅ v ∈ ys

equal : {A : Set} {xs ys : List A} → xs ≡ ys → SameBag xs ys
equal refl v = id≅

agrees-by : {τ : Ty} {T : Set} (e : Exp ∅ τ) (program : Supply → T) (observe : T → Tree (Val τ))
          → SameBag (results e) (fst (runAll (observe (program [])))) → Agrees e program observe
agrees-by e program observe s v =
  (flip≅ (results≅ e v) ∘≅ s v) ∘≅ snd (runAll (observe (program [])))
