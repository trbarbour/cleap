{-# OPTIONS --safe --cubical-compatible #-}

-- The one entry point that ties a declaration to both of its translations: the
-- lifted program, which is run, and the source term, which has a meaning. The
-- associations are written by the commands here, never by hand.
--
-- A registry is plain data, so one could still be forged. Hence nothing in it is
-- believed: before use, each entry is computed again from the declaration it
-- names and compared with what the entry's names stand for. This finds a wrong
-- name and a changed body. It can't find a fault in the generator itself, which
-- would be made twice. That needs the examples and the theorem of CA4.
module Link.Certify where

open import Kics.Base
open import Kics.Lift
open import Kics.Runtime using (Tree; ret; choice; fail; _>>=ᵀ_)
open import Link.Reify
open import Meaning.Demand using (Ty; nat; _⊗_; Val)
open import Agda.Builtin.String using (String; primShowNat)
open import Agda.Builtin.Reflection renaming (primQNameEquality to _==ⁿ_) hiding (nat)
import Agda.Builtin.Reflection as R

------------------------------------------------------------------------
-- The registry, latest entry first

record TypeLink : Set where
  constructor type-link
  field
    source target     : Name
    code              : Ty
    constructors      : List (Name × Name)
    choiceCon failCon : Name
    observer          : Name

record FunLink : Set where
  constructor fun-link
  field
    source target meaning : Name
    options               : Copies    -- how the generator treated copies

record Registry : Set where
  constructor registry
  field
    types     : List TypeLink
    functions : List FunLink

open Registry

empty : Registry
empty = registry [] []

asLifted : TypeLink → LiftedType
asLifted (type-link T Tᴸ _ cs ch fl _) = lifted-type T Tᴸ cs ch fl

targets meanings : List FunLink → List (Name × Name)
targets  = map λ { (fun-link f fᴸ _ _) → f , fᴸ }
meanings = map λ { (fun-link f _ fᴱ _) → f , fᴱ }

-- What Kics.Lift is given.
envOf : Registry → Env
envOf R = env (map asLifted (types R)) (targets (functions R))

refuse : {A : Set} → List ErrorPart → TC A
refuse es = typeError (strErr "CA3: " ∷ es)

------------------------------------------------------------------------
-- Comparing a definition with what it should be. Hidden arguments are left out:
-- the host inserts them and the others determine them.

same     : Term → Term → Bool
sameList : List (Arg Term) → List (Arg Term) → Bool
same (var x as) (var y bs)               = (x ≡ᵇ y) && sameList as bs
same (con c as) (con d bs)               = (c ==ⁿ d) && sameList as bs
same (def f as) (def g bs)               = (f ==ⁿ g) && sameList as bs
same (lam _ (abs _ a)) (lam _ (abs _ b)) = same a b
same (lam _ (abs _ a)) b                 = same a (expand b)      -- the host contracts `λ x → f x`
same (pi (arg _ a) (abs _ b)) (pi (arg _ c) (abs _ d)) = same a c && same b d
same (lit (R.nat m)) (lit (R.nat n))     = m ≡ᵇ n
same _ _                                 = false
sameList (arg (arg-info hidden _) _ ∷ as) bs = sameList as bs
sameList as (arg (arg-info hidden _) _ ∷ bs) = sameList as bs
sameList [] []                               = true
sameList (arg _ a ∷ as) (arg _ b ∷ bs)       = same a b && sameList as bs
sameList _ _                                 = false

-- The host may put the variables of a clause in another order, so clauses are
-- compared with their variables numbered as the patterns bind them.
bound     : List (Arg Pattern) → List Nat
bound []                       = []
bound (arg _ (var x) ∷ ps)     = x ∷ bound ps
bound (arg _ (con _ qs) ∷ ps)  = bound qs ++ bound ps
bound (_ ∷ ps)                 = bound ps

index : Nat → List Nat → Nat
index x []       = zero
index x (y ∷ ys) = if x ≡ᵇ y then zero else suc (index x ys)

renumber     : List Nat → Nat → Term → Term
renumberArgs : List Nat → Nat → List (Arg Term) → List (Arg Term)
renumber xs d (var x as)        = var (if x <ᵇ d then x else index (x ∸ d) xs + d) (renumberArgs xs d as)
renumber xs d (con c as)        = con c (renumberArgs xs d as)
renumber xs d (def f as)        = def f (renumberArgs xs d as)
renumber xs d (lam v (abs x t)) = lam v (abs x (renumber xs (suc d) t))
renumber xs d t                 = t
renumberArgs xs d []             = []
renumberArgs xs d (arg i a ∷ as) = arg i (renumber xs d a) ∷ renumberArgs xs d as

-- The types of the variables, which are closed: the last of a telescope is 0.
nth : {A : Set} → Nat → List A → Maybe A
nth n       []       = nothing
nth zero    (x ∷ xs) = just x
nth (suc n) (x ∷ xs) = nth n xs

typesAt : Telescope → List Nat → List (Maybe Type)
typesAt Γ = map λ x → entry (nth (length Γ ∸ suc x) Γ)
  where
  entry : Maybe (Σ String λ _ → Arg Type) → Maybe Type
  entry (just (_ , arg _ a)) = just a
  entry nothing              = nothing

sameTypes : List (Maybe Type) → List (Maybe Type) → Bool
sameTypes [] []                         = true
sameTypes (just a ∷ as) (just b ∷ bs)   = same a b && sameTypes as bs
sameTypes _ _                           = false

samePats : List (Arg Pattern) → List (Arg Pattern) → Bool
samePats [] []                                         = true
samePats (arg _ (var _) ∷ ps) (arg _ (var _) ∷ qs)     = samePats ps qs
samePats (arg _ (con c as) ∷ ps) (arg _ (con d bs) ∷ qs) = (c ==ⁿ d) && samePats as bs && samePats ps qs
samePats _ _                                           = false

sameClauses : List Clause → List Clause → Bool
sameClauses [] [] = true
sameClauses (clause Γ ps t ∷ cs) (clause Δ qs u ∷ ds) =
  (length Γ ≡ᵇ length Δ) && samePats ps qs && sameTypes (typesAt Γ (bound ps)) (typesAt Δ (bound qs)) &&
  same (renumber (bound ps) zero t) (renumber (bound qs) zero u) && sameClauses cs ds
sameClauses _ _ = false

not-the-one : {A : Set} → Name → Name → TC A
not-the-one f g = refuse (nameErr g ∷ strErr " is not what is generated for " ∷ nameErr f ∷ [])

demandB : Bool → TC ⊤ → TC ⊤
demandB true  e = returnTC tt
demandB false e = e

-- `g`, recorded for `f`, has this type and these clauses.
checkFunction : Name → Name → Type → List Clause → TC ⊤
checkFunction f g ty cs =
  getType g >>= λ ty′ → demandB (same ty ty′) (not-the-one f g) >>
  (getDefinition g >>= λ where
    (function cs′) → demandB (sameClauses cs cs′) (not-the-one f g)
    _              → not-the-one f g)

------------------------------------------------------------------------
-- Types. The source language has numbers and pairs, so a type is linked if it is
-- Nat or has one constructor with two fields of linked types.

only-pairs : {A : Set} → Name → TC A
only-pairs T = refuse (nameErr T ∷ strErr " is not in the source language, which has Nat and types with one constructor of two fields" ∷ [])

codeOf : Name → List TypeLink → Maybe TypeLink
codeOf T []       = nothing
codeOf T (t ∷ ts) = if T ==ⁿ TypeLink.source t then just t else codeOf T ts

-- The lifted type's constructors in their order: the source's, then the choice
-- and the failure.
split : Name → List Name → List Name → TC (List (Name × Name) × (Name × Name))
split T [] (ch ∷ fl ∷ [])  = returnTC ([] , (ch , fl))
split T (c ∷ cs) (d ∷ ds)  = split T cs ds >>= λ where (ps , ends) → returnTC (((c , d) ∷ ps) , ends)
split T _ _                = refuse (strErr "the lifted type does not have the constructors for " ∷ nameErr T ∷ [])

constructorsOf : Name → TC (List Name)
constructorsOf T = getDefinition T >>= λ df → orRefuse (plainType T df)

both-known : Name → Maybe TypeLink → Maybe TypeLink → TC (TypeLink × TypeLink)
both-known T (just s) (just t) = returnTC (s , t)
both-known T _        _        = only-pairs T

fields : List TypeLink → Name → Name → TC (TypeLink × TypeLink)
fields ts T c = getType c >>= λ where
  (pi (arg _ (def a [])) (abs _ (pi (arg _ (def b [])) (abs _ (def _ []))))) → both-known T (codeOf a ts) (codeOf b ts)
  _ → only-pairs T

variable-at : Nat → Term
variable-at n = var n []

app : Name → List Term → Term
app f ts = def f (map vArg ts)

observed : Name → Term → Term
observed obs t = app obs (t ∷ [])

then-with : Term → String → Term → Term
then-with t x k = app (quote _>>=ᵀ_) (t ∷ lam visible (abs x k) ∷ [])

-- A choice or a failure passes through every observer.
effects : TypeLink → List Clause
effects t = let open TypeLink t in
    clause (("i" , vArg (def (quote Kics.Runtime.ID) [])) ∷ ("l" , vArg (def target [])) ∷ ("r" , vArg (def target [])) ∷ [])
      (vArg (con choiceCon (vArg (var 2) ∷ vArg (var 1) ∷ vArg (var 0) ∷ [])) ∷ [])
      (con (quote choice) (vArg (variable-at 2) ∷ vArg (observed observer (variable-at 1)) ∷ vArg (observed observer (variable-at 0)) ∷ []))
  ∷ clause [] (vArg (con failCon []) ∷ []) (con (quote fail) []) ∷ []

observerType : TypeLink → Type
observerType t = let open TypeLink t in
  pi (vArg (def target [])) (abs "_" (app (quote Tree) (app (quote Val) (tyTerm code ∷ []) ∷ [])))

-- A number to its end; a pair in both fields, the first one first.
observeNumber : TypeLink → Name → Name → List Clause
observeNumber t z s = let open TypeLink t in
    clause [] (vArg (con z []) ∷ []) (con₁ (quote ret) (con (quote zero) []))
  ∷ clause (("n" , vArg (def target [])) ∷ []) (vArg (con s (vArg (var 0) ∷ [])) ∷ [])
      (then-with (observed observer (variable-at 0)) "x" (con₁ (quote ret) (con₁ (quote suc) (variable-at 0))))
  ∷ effects t

observeFields : TypeLink → Name → TypeLink → TypeLink → List Clause
observeFields t c a b = let open TypeLink in
    clause (("a" , vArg (def (target a) [])) ∷ ("b" , vArg (def (target b) [])) ∷ [])
      (vArg (con c (vArg (var 1) ∷ vArg (var 0) ∷ [])) ∷ [])
      (then-with (observed (observer a) (variable-at 1)) "x"
        (then-with (observed (observer b) (variable-at 1)) "y" (con₁ (quote ret) (con₂ (quote _,_) (variable-at 1) (variable-at 0)))))
  ∷ effects t

-- What linking `T` to `Tᴸ` records, and the observer's clauses. `Tᴸ` must have
-- the constructors that lifting `T` gives.
linkedType : List TypeLink → Name → Name → Name → TC (TypeLink × List Clause)
linkedType ts T Tᴸ obs =
  constructorsOf T >>= λ cs → constructorsOf Tᴸ >>= λ csᴸ → split T cs csᴸ >>= λ where
    (ps , (ch , fl)) →
      let l = lifted-type T Tᴸ ps ch fl in
      conTypes (l ∷ map asLifted ts) l ps >>= λ want → agreeing want >>
      shape cs ps ch fl
  where
  agreeing : List (Σ Name λ _ → Σ Quantity λ _ → Type) → TC ⊤
  agreeing []                   = returnTC tt
  agreeing ((c , _ , ty) ∷ want) =
    getType c >>= λ ty′ → demandB (same ty ty′) (not-the-one T Tᴸ) >> agreeing want

  shape : List Name → List (Name × Name) → Name → Name → TC (TypeLink × List Clause)
  shape cs ps ch fl with T ==ⁿ quote Nat | ps
  ... | true  | (_ , z) ∷ (_ , s) ∷ [] =
    let t = type-link T Tᴸ nat ps ch fl obs in returnTC (t , observeNumber t z s)
  ... | false | (c , cᴸ) ∷ [] = fields ts T c >>= λ where
    (a , b) → let t = type-link T Tᴸ (TypeLink.code a ⊗ TypeLink.code b) ps ch fl obs in
              returnTC (t , observeFields t cᴸ a b)
  ... | _     | _ = only-pairs T

------------------------------------------------------------------------
-- Functions

pairConstructors : List TypeLink → List Name
pairConstructors []       = []
pairConstructors (t ∷ ts) with TypeLink.code t | TypeLink.constructors t
... | _ ⊗ _ | (c , _) ∷ [] = c ∷ pairConstructors ts
... | _     | _            = pairConstructors ts

refuseClause : {A : Set} → Name → List Clause → Refused → TC A
refuseClause f cs (n , r) = shownClause (nth (n ∸ 1) cs) >>= λ s →
  refuse (strErr "clause " ∷ strErr (primShowNat n) ∷ strErr " of " ∷ nameErr f ∷ strErr ", `" ∷ strErr s
          ∷ strErr "`, is not in the source language: " ∷ because r)
  where
  shownClause : Maybe Clause → TC String
  shownClause (just (clause tel ps _)) = inScope tel (formatErrorParts (nameErr f ∷ showPats ps))
  shownClause _                        = returnTC "?"

codes : List TypeLink → List LiftedType → TC (List Ty)
codes ts []       = returnTC []
codes ts (l ∷ ls) with codeOf (LiftedType.source l) ts
... | nothing = refuse (nameErr (LiftedType.source l) ∷ strErr " has no entry in the registry" ∷ [])
... | just t  = codes ts ls >>= λ r → returnTC (TypeLink.code t ∷ r)

-- The source term of `f` and its type.
sourceTerm : Registry → Name → TC (Type × Term)
sourceTerm R f =
  getType f >>= λ ty → orRefuse (signature (Env.types (envOf R)) ty) >>= λ where
    (as , r) →
      getDefinition f >>= λ df → orRefuse (functionClauses f df) >>= λ cs →
      orRefuse (position f (length as) cs) >>= λ m →
      codes (types R) as >>= λ σs → codes (types R) (r ∷ []) >>= λ τs →
      build cs σs τs (reifyClauses (globals (map (λ t → TypeLink.source t , TypeLink.code t) (types R)) (pairConstructors (types R)) (meanings (functions R))) f (length as) m cs)
  where
  build : List Clause → List Ty → List Ty → Refused ⊎ Term → TC (Type × Term)
  build cs σs (τ ∷ []) (inr t) = returnTC (expType σs τ , t)
  build cs σs _        (inl r) = refuseClause f cs r
  build cs σs _        _       = refuse (strErr "no result type for " ∷ nameErr f ∷ [])

------------------------------------------------------------------------
-- Checking a registry, oldest entry first. Each is computed again with only the
-- entries before it.

sources : List FunLink → List Name
sources = map FunLink.source

typeSources : List TypeLink → List Name
typeSources = map TypeLink.source

no-second : List Name → Name → TC ⊤
no-second ns n = demandB (if elem n ns then false else true)
  (refuse (nameErr n ∷ strErr " already has an entry in the registry" ∷ []))

one-owner : List Name → Name → TC ⊤
one-owner ns n = demandB (if elem n ns then false else true)
  (refuse (nameErr n ∷ strErr " is recorded for two declarations" ∷ []))

sameCode : Ty → Ty → Bool
sameCode nat     nat     = true
sameCode (a ⊗ b) (c ⊗ d) = sameCode a c && sameCode b d
sameCode _       _       = false

samePairs : List (Name × Name) → List (Name × Name) → Bool
samePairs [] []                             = true
samePairs ((a , b) ∷ ps) ((c , d) ∷ qs)     = (a ==ⁿ c) && (b ==ⁿ d) && samePairs ps qs
samePairs _ _                               = false

checkTypes : List TypeLink → TC ⊤
checkTypes []       = returnTC tt
checkTypes (t ∷ ts) = let open TypeLink t in
  checkTypes ts >> no-second (typeSources ts) source >> one-owner (map TypeLink.target ts) target >>
  (linkedType ts source target observer >>= λ where
    (u , cs) →
      demandB (sameCode code (TypeLink.code u) && samePairs constructors (TypeLink.constructors u)
               && (choiceCon ==ⁿ TypeLink.choiceCon u) && (failCon ==ⁿ TypeLink.failCon u))
              (not-the-one source target) >>
      checkFunction source observer (observerType u) cs)

checkMeaning : Registry → Name → Name → TC ⊤
checkMeaning R f fᴱ = sourceTerm R f >>= λ where
  (ty , t) →
    getType fᴱ >>= λ ty′ → demandB (same ty ty′) (not-the-one f fᴱ) >>
    catchTC (noConstraints (checkType t ty >>= λ t′ → unify (def fᴱ []) t′)) (not-the-one f fᴱ)

strict : Copies → TC ⊤ → TC ⊤
strict refuse-copies e = returnTC tt
strict accept-copies e = e

checkFunctions : List TypeLink → List FunLink → TC ⊤
checkFunctions ts []                       = returnTC tt
checkFunctions ts (fun-link f fᴸ fᴱ o ∷ fs) =
  checkFunctions ts fs >>
  strict o (refuse (nameErr fᴸ ∷ strErr " was generated without the check on copies" ∷ [])) >>
  no-second (sources fs) f >> one-owner (map FunLink.target fs) fᴸ >> one-owner (map FunLink.meaning fs) fᴱ >>
  (liftedFun refuse-copies (envOf (registry ts fs)) f fᴸ >>= λ where
    (ty , cs) → checkFunction f fᴸ ty cs) >>
  checkMeaning (registry ts fs) f fᴱ

check : Registry → TC ⊤
check (registry ts fs) = checkTypes ts >> checkFunctions ts fs

------------------------------------------------------------------------
-- The commands. Each defines the extended registry as `R′`.

record-as : Name → Registry → TC ⊤
record-as R′ R = quoteTC R >>= λ t →
  declareDef (vArg R′) (def (quote Registry) []) >> defineFun R′ (clause [] [] t ∷ [])

-- `unquoteDecl observeT R′ = certifyType R (quote T) (quote Tᴸ) observeT R′`,
-- where `Tᴸ` was generated by `liftData (typesOf R) …`.
certifyType : Registry → Name → Name → Name → Name → TC ⊤
certifyType R T Tᴸ obs R′ =
  check R >> no-second (typeSources (types R)) T >>
  (linkedType (types R) T Tᴸ obs >>= λ where
    (t , cs) → declareDef (vArg obs) (observerType t) >> defineFun obs cs >>
               record-as R′ (registry (t ∷ types R) (functions R)))

typesOf : Registry → List LiftedType
typesOf R = map asLifted (types R)

-- `unquoteDecl fᴸ fᴱ R′ = certify R (quote f) fᴸ fᴱ R′`: the lifted program, the
-- source term, and the entry that ties both to `f`. Copies are always refused.
certify : Registry → Name → Name → Name → Name → TC ⊤
certify R f fᴸ fᴱ R′ =
  check R >> no-second (sources (functions R)) f >>
  (sourceTerm R f >>= λ where
    (ty , t) →
      liftFun (envOf R) f fᴸ >> declareDef (vArg fᴱ) ty >> defineFun fᴱ (clause [] [] t ∷ []) >>
      record-as R′ (registry (types R) (fun-link f fᴸ fᴱ refuse-copies ∷ functions R)))

------------------------------------------------------------------------
-- Printing the associations

options : Copies → String
options refuse-copies = "; certify, copies refused\n"
options accept-copies = "; copies accepted\n"

showLinks : List FunLink → TC String
showLinks []                        = returnTC ""
showLinks (fun-link f fᴸ fᴱ o ∷ fs) =
  formatErrorParts (nameErr f ∷ strErr " : " ∷ nameErr fᴸ ∷ strErr ", " ∷ nameErr fᴱ ∷ strErr (options o) ∷ []) >>= λ s →
  showLinks fs >>= λ r → returnTC (concat (r ∷ s ∷ []))

macro
  shownLinks : Registry → Term → TC ⊤
  shownLinks R hole = check R >> (showLinks (functions R) >>= λ s → unify hole (lit (string s)))
