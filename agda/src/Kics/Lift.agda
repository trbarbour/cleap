{-# OPTIONS --safe --cubical-compatible #-}

-- The transformation. It reads an ordinary declaration by reflection and
-- defines its lifted counterpart, which the host then checks for positivity,
-- typing, coverage and termination like any other declaration.
--
-- Everything between reading and defining is a pure function into
-- `Refusal ⊎ _`: an unsupported input yields a reason, never a weaker program.
module Kics.Lift where

open import Kics.Base
open import Kics.Source
open import Agda.Builtin.String using (String; primStringAppend)
open import Agda.Builtin.Reflection renaming (primQNameEquality to _==ⁿ_)
open import Kics.Runtime using (Supply; ID; left; right; ident; shareᴸ)

------------------------------------------------------------------------
-- Refusals

-- A refusal carries only names and descriptions: a term taken out of its scope
-- could not be printed.
data Refusal : Set where
  type-not-lifted     : Name → Refusal
  not-lifted          : Name → Refusal
  not-first-order     : String → Refusal
  matches-two-args    : Name → Refusal
  nested-pattern      : Name → Refusal
  catch-all           : Name → Refusal
  unsupported-clause  : Name → Refusal
  not-a-function      : Name → Refusal
  not-a-plain-type    : Name → Refusal
  arity-mismatch      : Name → Refusal
  unsupported-term    : String → Refusal
  copied-choice       : Name → Refusal

explain : Refusal → List ErrorPart
explain (type-not-lifted d)    = strErr "CA1: no lifted type is given for " ∷ nameErr d ∷ []
explain (not-lifted f)         = strErr "CA1: no lifted definition is given for " ∷ nameErr f ∷ []
explain (not-first-order t)    = strErr "CA1: only first-order types are supported, not " ∷ strErr t ∷ []
explain (matches-two-args f)   = strErr "CA1: more than one argument is matched in " ∷ nameErr f ∷ []
explain (nested-pattern f)     = strErr "CA1: a nested or literal pattern is not supported in " ∷ nameErr f ∷ []
explain (catch-all f)          = strErr "CA1: a catch-all clause is not supported in " ∷ nameErr f ∷ []
explain (unsupported-clause f) = strErr "CA1: a clause of this kind is not supported in " ∷ nameErr f ∷ []
explain (not-a-function f)     = strErr "CA1: not a function defined by clauses: " ∷ nameErr f ∷ []
explain (not-a-plain-type d)   = strErr "CA1: not a data type without parameters or indices: " ∷ nameErr d ∷ []
explain (arity-mismatch f)     = strErr "CA1: a clause does not take all the arguments in the type of " ∷ nameErr f ∷ []
explain (unsupported-term t)   = strErr "CA1: this term is not supported: " ∷ strErr t ∷ []
explain (copied-choice f)      =
  strErr "CA1: a call that can choose occurs more than once. After elaboration a `let` looks the same as separate evaluations; use `bind` to share it, or `fresh` on an occurrence that is a new evaluation. The call is to "
  ∷ nameErr f ∷ []

Result : Set → Set
Result A = Refusal ⊎ A

infixl 1 _>>=ʳ_ _>>=_ _>>_
_>>=ʳ_ : {A B : Set} → Result A → (A → Result B) → Result B
inl r >>=ʳ k = inl r
inr a >>=ʳ k = k a

_>>=_ : {A B : Set} → TC A → (A → TC B) → TC B
_>>=_ = bindTC

_>>_ : {A : Set} → TC ⊤ → TC A → TC A
m >> k = bindTC m λ _ → k

describe : Term → String
describe (var _ _)      = "a variable that is applied, or a type that depends on a value"
describe (con _ _)      = "this use of a constructor"
describe (def _ _)      = "this application, or a type with parameters"
describe (lam _ _)      = "a function value outside `bind`"
describe (pat-lam _ _)  = "a pattern-matching lambda"
describe (pi _ _)       = "a function type"
describe (agda-sort _)  = "a universe"
describe (lit _)        = "a literal that is not a natural number"
describe (meta _ _)     = "an unsolved metavariable"
describe unknown        = "an unknown term"

orRefuse : {A : Set} → Result A → TC A
orRefuse (inl r) = typeError (explain r)
orRefuse (inr a) = returnTC a

------------------------------------------------------------------------
-- Small helpers

infix 2 if_then_else_
if_then_else_ : {A : Set} → Bool → A → A → A
if true  then a else b = a
if false then a else b = b

map : {A B : Set} → (A → B) → List A → List B
map f []       = []
map f (x ∷ xs) = f x ∷ map f xs

length : {A : Set} → List A → Nat
length []       = zero
length (_ ∷ xs) = suc (length xs)

elem : Name → List Name → Bool
elem n []       = false
elem n (m ∷ ms) = (n ==ⁿ m) || elem n ms

_≡ᵇ_ : Nat → Nat → Bool
_≡ᵇ_ = Agda.Builtin.Nat._==_ where import Agda.Builtin.Nat

_<ᵇ_ : Nat → Nat → Bool
_<ᵇ_ = Agda.Builtin.Nat._<_ where import Agda.Builtin.Nat

_∸_ : Nat → Nat → Nat
_∸_ = Agda.Builtin.Nat._-_ where import Agda.Builtin.Nat

visibleω : ArgInfo
visibleω = arg-info visible (modality relevant quantity-ω)

vArg : {A : Set} → A → Arg A
vArg = arg visibleω

infix 7 _≡ᵇ_

------------------------------------------------------------------------
-- What has been lifted already. It is an ordinary argument, so a lifting
-- depends on nothing but what it is given.

record LiftedType : Set where
  constructor lifted-type
  field
    source target         : Name
    constructors          : List (Name × Name)
    choiceCon failCon     : Name
open LiftedType

record Env : Set where
  constructor env
  field
    types     : List LiftedType
    functions : List (Name × Name)
open Env

-- How to treat a call that can choose and that occurs more than once. Lifting
-- refuses it; Kics.Sharing accepts it once, to show what would go wrong.
data Copies : Set where
  refuse-copies accept-copies : Copies

findType : Name → List LiftedType → Result LiftedType
findType n []       = inl (type-not-lifted n)
findType n (t ∷ ts) = if n ==ⁿ source t then inr t else findType n ts

assoc : Name → List (Name × Name) → Maybe Name
assoc n []             = nothing
assoc n ((m , r) ∷ ms) = if n ==ⁿ m then just r else assoc n ms

findCon : Name → List LiftedType → Result Name
findCon c []       = inl (not-lifted c)
findCon c (t ∷ ts) with assoc c (constructors t)
... | just r  = inr r
... | nothing = findCon c ts

liftedType : List LiftedType → Type → Result LiftedType
liftedType ts (def d []) = findType d ts
liftedType ts t          = inl (not-first-order (describe t))

-- A first-order type, as its arguments and result.
signature : List LiftedType → Type → Result (List LiftedType × LiftedType)
signature ts (pi (arg (arg-info visible _) a) (abs _ b)) =
  liftedType ts a >>=ʳ λ a′ → signature ts b >>=ʳ λ where
    (as , r) → inr ((a′ ∷ as) , r)
signature ts t = liftedType ts t >>=ʳ λ r → inr ([] , r)

typeOf : LiftedType → Type
typeOf t = def (target t) []

arrows : List Type → Type → Type
arrows []       r = r
arrows (a ∷ as) r = pi (vArg a) (abs "_" (arrows as r))

------------------------------------------------------------------------
-- Data types: the constructors with lifted fields, then a choice and a failure.

liftCon : List LiftedType → LiftedType → Name → Type → Result Type
liftCon ts self c t = signature ts t >>=ʳ λ where
  (as , r) → inr (arrows (map typeOf as) (typeOf r))

quantity : Type → Σ Quantity (λ _ → Type)
quantity t = quantity-ω , t

conTypes : List LiftedType → LiftedType → List (Name × Name)
         → TC (List (Σ Name λ _ → Σ Quantity λ _ → Type))
conTypes ts self [] = returnTC (
    (choiceCon self , quantity (arrows (def (quote ID) [] ∷ typeOf self ∷ typeOf self ∷ []) (typeOf self)))
  ∷ (failCon self , quantity (typeOf self)) ∷ [])
conTypes ts self ((c , cᴸ) ∷ cs) =
  getType c >>= λ t → orRefuse (liftCon ts self c t) >>= λ tᴸ →
  conTypes ts self cs >>= λ rest → returnTC ((cᴸ , quantity tᴸ) ∷ rest)

zip : Name → List Name → List Name → Result (List (Name × Name))
zip d []       []       = inr []
zip d (c ∷ cs) (n ∷ ns) = zip d cs ns >>=ʳ λ r → inr ((c , n) ∷ r)
zip d _        _        = inl (arity-mismatch d)

plainType : Name → Definition → Result (List Name)
plainType d (data-type zero cs) = inr cs
plainType d _                   = inl (not-a-plain-type d)

-- `liftData others T Tᴸ conᴸs choiceᴸ failᴸ`
liftData : List LiftedType → Name → Name → List Name → Name → Name → TC ⊤
liftData ts d dᴸ cᴸs ch fl =
  getDefinition d >>= λ df → orRefuse (plainType d df) >>= λ cs →
  orRefuse (zip d cs cᴸs) >>= λ pairs →
  let self = lifted-type d dᴸ pairs ch fl in
  declareData dᴸ zero (agda-sort (lit zero)) >>
  (conTypes (self ∷ ts) self pairs >>= λ types → defineData dᴸ types)

------------------------------------------------------------------------
-- Terms

-- Where a subterm stands in the supply: the index of the supply variable and
-- the turns taken from it, latest first.
record Place : Set where
  constructor place
  field
    supply : Nat
    turns  : List Bool

supplyTerm : Place → Term
supplyTerm (place k [])          = var k []
supplyTerm (place k (false ∷ p)) = def (quote left)  (vArg (supplyTerm (place k p)) ∷ [])
supplyTerm (place k (true ∷ p))  = def (quote right) (vArg (supplyTerm (place k p)) ∷ [])

goLeft goRight under : Place → Place
goLeft  (place k p) = place k (false ∷ p)
goRight (place k p) = place k (true ∷ p)
under   (place k p) = place (suc k) p

numeral : Name → Name → Nat → Term
numeral z s zero    = con z []
numeral z s (suc n) = con s (vArg (numeral z s n) ∷ [])

-- Agda contracts `λ x → f x` to `f`, so the body of a `bind` may come without
-- its lambda. `raise c` makes room for one variable above the `c` innermost.
raise     : Nat → Term → Term
raiseArgs : Nat → List (Arg Term) → List (Arg Term)
raise c (var x as)        = var (if x <ᵇ c then x else suc x) (raiseArgs c as)
raise c (con k as)        = con k (raiseArgs c as)
raise c (def f as)        = def f (raiseArgs c as)
raise c (lam v (abs x t)) = lam v (abs x (raise (suc c) t))
raise c t                 = t
raiseArgs c []             = []
raiseArgs c (arg i a ∷ as) = arg i (raise c a) ∷ raiseArgs c as

expand : Term → Term
expand (def f as) = def f (raiseArgs 0 as ++ (vArg (var 0 []) ∷ []))
expand (con k as) = con k (raiseArgs 0 as ++ (vArg (var 0 []) ∷ []))
expand t          = t

-- Puts the lambda back, everywhere, before anything else looks at the term.
expandBinds     : Term → Term
expandBindsArgs : List (Arg Term) → List (Arg Term)
expandBinds (def f as) with f ==ⁿ quote share | expandBindsArgs as
... | true  | a ∷ b ∷ e ∷ arg i (lam v t) ∷ [] = def f (a ∷ b ∷ e ∷ arg i (lam v t) ∷ [])
... | true  | a ∷ b ∷ e ∷ arg i t ∷ []         = def f (a ∷ b ∷ e ∷ arg i (lam visible (abs "x" (expand t))) ∷ [])
... | _     | as′                              = def f as′
expandBinds (con k as)        = con k (expandBindsArgs as)
expandBinds (var x as)        = var x (expandBindsArgs as)
expandBinds (lam v (abs x t)) = lam v (abs x (expandBinds t))
expandBinds t                 = t
expandBindsArgs []             = []
expandBindsArgs (arg i a ∷ as) = arg i (expandBinds a) ∷ expandBindsArgs as

isCall : Term → Bool
isCall (def _ _) = true
isCall _         = false

liftTerm : Env → Place → Term → Result Term
liftArgs : Env → Place → List (Arg Term) → Result (List (Arg Term))

liftTerm Γ p (var x [])           = inr (var x [])
liftTerm Γ p (lit (nat n))        =
  findCon (quote zero) (types Γ) >>=ʳ λ z → findCon (quote suc) (types Γ) >>=ʳ λ s →
  inr (numeral z s n)
liftTerm Γ p (con c as)           =
  findCon c (types Γ) >>=ʳ λ cᴸ → liftArgs Γ p as >>=ʳ λ asᴸ → inr (con cᴸ asᴸ)
liftTerm Γ p (def f as) with f ==ⁿ quote _⁇_ | f ==ⁿ quote share | f ==ⁿ quote failure | as
... | true  | _    | _    | arg _ ty ∷ arg _ a ∷ arg _ b ∷ [] =
  liftedType (types Γ) ty >>=ʳ λ t →
  liftTerm Γ (goLeft p) a >>=ʳ λ aᴸ → liftTerm Γ (goRight p) b >>=ʳ λ bᴸ →
  inr (con (choiceCon t) (vArg (def (quote ident) (vArg (supplyTerm p) ∷ [])) ∷ vArg aᴸ ∷ vArg bᴸ ∷ []))
... | false | true | _    | _ ∷ _ ∷ arg _ e ∷ arg _ (lam visible (abs x b)) ∷ [] =
  liftTerm Γ (goLeft p) e >>=ʳ λ eᴸ → liftTerm Γ (under (goRight p)) b >>=ʳ λ bᴸ →
  inr (def (quote shareᴸ) (vArg eᴸ ∷ vArg (lam visible (abs x bᴸ)) ∷ []))
... | false | false | true | [] =
  findType (quote Nat) (types Γ) >>=ʳ λ t → inr (con (failCon t) [])
... | false | false | false | arg (arg-info hidden _) _ ∷ arg _ a ∷ [] =
  if (f ==ⁿ quote fresh) && isCall a then liftTerm Γ p a else inl (unsupported-term
    (if f ==ⁿ quote fresh then "`fresh` on anything but a call" else describe (def f as)))
... | false | false | false | _ with assoc f (functions Γ)
...   | nothing = inl (not-lifted f)
...   | just fᴸ = liftArgs Γ (goRight p) as >>=ʳ λ asᴸ →
                  inr (def fᴸ (vArg (supplyTerm (goLeft p)) ∷ asᴸ))
liftTerm Γ p (def f as) | _ | _ | _ | _ = inl (unsupported-term (describe (def f as)))
liftTerm Γ p t                    = inl (unsupported-term (describe t))

liftArgs Γ p []                                  = inr []
liftArgs Γ p (arg i@(arg-info visible _) a ∷ as) =
  liftTerm Γ (goLeft p) a >>=ʳ λ aᴸ → liftArgs Γ (goRight p) as >>=ʳ λ asᴸ →
  inr (arg i aᴸ ∷ asᴸ)
liftArgs Γ p (arg _ a ∷ as)                      = inl (unsupported-term "a hidden argument")

------------------------------------------------------------------------
-- Copies of a term that can choose. `let x = coin in x + x` and `coin + coin`
-- are the same term here, so neither meaning may be assumed.

infixr 5 _++ᵀ_
_++ᵀ_ : List Term → List Term → List Term
_++ᵀ_ = _++_

sameTerm : Term → Term → Bool
sameArgs : List (Arg Term) → List (Arg Term) → Bool
sameTerm (var x as) (var y bs) = (x ≡ᵇ y) && sameArgs as bs
sameTerm (con c as) (con d bs) = (c ==ⁿ d) && sameArgs as bs
sameTerm (def f as) (def g bs) = (f ==ⁿ g) && sameArgs as bs
sameTerm (lam _ (abs _ a)) (lam _ (abs _ b)) = sameTerm a b
sameTerm (lit (nat m)) (lit (nat n)) = m ≡ᵇ n
sameTerm _ _ = false
sameArgs [] [] = true
sameArgs (arg _ a ∷ as) (arg _ b ∷ bs) = sameTerm a b && sameArgs as bs
sameArgs _ _ = false

-- A candidate copy, comparable wherever it stands. `n` is the number of variables
-- around the candidate, `d` of those bound inside it. A free variable becomes
-- its (even) level, a variable bound inside its (odd) index.
key     : Nat → Nat → Term → Term
keyArgs : Nat → Nat → List (Arg Term) → List (Arg Term)
key n d (var x as)        =
  var (if d ∸ x ≡ᵇ 0 then (let l = n ∸ suc (x ∸ d) in l + l) else suc (x + x)) (keyArgs n d as)
key n d (con c as)        = con c (keyArgs n d as)
key n d (def f as)        = def f (keyArgs n d as)
key n d (lam v (abs x t)) = lam v (abs x (key n (suc d) t))
key n d t                 = t
keyArgs n d []             = []
keyArgs n d (arg i a ∷ as) = arg i (key n d a) ∷ keyArgs n d as

choosing     : List Name → Nat → Term → List Term
choosingArgs : List Name → Nat → List (Arg Term) → List Term
choosing ns n (con c as)        = choosingArgs ns n as
-- `fresh e` waives the check for this one call `e`, and not for what is inside.
choosing ns n (def f as) with f ==ⁿ quote fresh | as
... | true | _ ∷ arg _ (def g bs) ∷ [] = choosingArgs ns n bs
... | _    | _ =
  (if elem f ns then key n 0 (def f as) ∷ [] else []) ++ᵀ choosingArgs ns n as
choosing ns n (lam _ (abs _ t)) = choosing ns (suc n) t
choosing ns n _                 = []
choosingArgs ns n []             = []
choosingArgs ns n (arg _ a ∷ as) = choosing ns n a ++ᵀ choosingArgs ns n as

firstCopy : List Term → Maybe Term
firstCopy []       = nothing
firstCopy (t ∷ ts) = if occurs ts then just t else firstCopy ts
  where
  occurs : List Term → Bool
  occurs []       = false
  occurs (u ∷ us) = sameTerm t u || occurs us

noCopies : Copies → List Name → Nat → Term → Result ⊤
noCopies accept-copies ns n t = inr tt
noCopies refuse-copies ns n t with firstCopy (choosing ns n t)
... | nothing        = inr tt
... | just (def f _) = inl (copied-choice f)
... | just t         = inl (unsupported-term (describe t))

callees     : Term → List Name
calleesArgs : List (Arg Term) → List Name
callees (con c as)        = calleesArgs as
callees (def f as)        = f ∷ calleesArgs as
callees (lam _ (abs _ t)) = callees t
callees _                 = []
calleesArgs []             = []
calleesArgs (arg _ a ∷ as) = callees a ++ calleesArgs as

clauseCallees : List Clause → List Name
clauseCallees []                   = []
clauseCallees (clause _ _ t ∷ cs)  = callees t ++ clauseCallees cs
clauseCallees (_ ∷ cs)             = clauseCallees cs

-- Whether a definition reaches `_⁇_`. Fuel bounds the names visited; running
-- out answers `true`, which can only cause a refusal.
reaches : Nat → List Name → List Name → TC Bool
reaches zero    seen todo     = returnTC true
reaches (suc n) seen []       = returnTC false
reaches (suc n) seen (f ∷ fs) =
  if f ==ⁿ quote _⁇_ then returnTC true else
  if elem f seen || (f ==ⁿ quote share) || (f ==ⁿ quote fresh) || (f ==ⁿ quote failure) then reaches n seen fs else
  (getDefinition f >>= λ where
    (function cs) → reaches n (f ∷ seen) (clauseCallees cs ++ fs)
    _             → reaches n seen fs)

canChoose : List Name → TC (List Name)
canChoose []       = returnTC []
canChoose (f ∷ fs) =
  reaches 500 [] (f ∷ []) >>= λ b → canChoose fs >>= λ r →
  returnTC (if b then f ∷ r else r)

------------------------------------------------------------------------
-- Functions

isVar : Arg Pattern → Bool
isVar (arg _ (var _)) = true
isVar _               = false

-- The one matched position of a clause, if any.
matched : Name → Nat → List (Arg Pattern) → Result (Maybe Nat)
matched f n [] = inr nothing
matched f n (arg (arg-info visible _) (var _) ∷ ps) = matched f (suc n) ps
matched f n (arg (arg-info visible _) (con c qs) ∷ ps) =
  flat qs >>=ʳ λ _ → matched f (suc n) ps >>=ʳ λ where
    nothing  → inr (just n)
    (just _) → inl (matches-two-args f)
  where
  flat : List (Arg Pattern) → Result ⊤
  flat []       = inr tt
  flat (q ∷ qs) = if isVar q then flat qs else inl (nested-pattern f)
matched f n (_ ∷ ps) = inl (nested-pattern f)

-- All clauses must match the same position.
agree : Name → Maybe Nat → Maybe Nat → Result (Maybe Nat)
agree f nothing  nothing  = inr nothing
agree f (just m) (just n) = if m ≡ᵇ n then inr (just m) else inl (matches-two-args f)
agree f _        _        = inl (catch-all f)

position : Name → Nat → List Clause → Result (Maybe Nat)
position f n []                         = inl (unsupported-clause f)
position f n (absurd-clause _ _ ∷ cs)   = inl (unsupported-clause f)
position f n (clause tel ps t ∷ cs)     =
  (if length ps ≡ᵇ n then matched f zero ps else inl (arity-mismatch f)) >>=ʳ λ m →
  rest m cs
  where
  rest : Maybe Nat → List Clause → Result (Maybe Nat)
  rest m [] = inr m
  rest m cs@(_ ∷ _) = position f n cs >>=ʳ agree f m

liftTel : List LiftedType → Telescope → Result Telescope
liftTel ts []                    = inr []
liftTel ts ((x , arg i a) ∷ tel) =
  liftedType ts a >>=ʳ λ t → liftTel ts tel >>=ʳ λ telᴸ → inr ((x , arg i (typeOf t)) ∷ telᴸ)

liftPats : Env → List (Arg Pattern) → Result (List (Arg Pattern))
liftPats Γ []                    = inr []
liftPats Γ (arg i (con c qs) ∷ ps) =
  findCon c (types Γ) >>=ʳ λ cᴸ → liftPats Γ ps >>=ʳ λ psᴸ → inr (arg i (con cᴸ qs) ∷ psᴸ)
liftPats Γ (p ∷ ps)              = liftPats Γ ps >>=ʳ λ psᴸ → inr (p ∷ psᴸ)

supplyArg : Σ String λ _ → Arg Type
supplyArg = "s" , vArg (def (quote Supply) [])

-- The supply is added in front, so no existing variable is renumbered.
liftClause : Copies → List Name → Env → Name → Clause → Result Clause
liftClause c ns Γ f (clause tel ps body) =
  let n = length tel
      t = expandBinds body in
  noCopies c ns n t >>=ʳ λ _ →
  liftTel (types Γ) tel >>=ʳ λ telᴸ → liftPats Γ ps >>=ʳ λ psᴸ →
  liftTerm Γ (place n []) t >>=ʳ λ tᴸ →
  inr (clause (supplyArg ∷ telᴸ) (vArg (var n) ∷ psᴸ) tᴸ)
liftClause c ns Γ f (absurd-clause _ _) = inl (unsupported-clause f)

liftClauses : Copies → List Name → Env → Name → List Clause → Result (List Clause)
liftClauses c ns Γ f []       = inr []
liftClauses c ns Γ f (k ∷ ks) =
  liftClause c ns Γ f k >>=ʳ λ kᴸ → liftClauses c ns Γ f ks >>=ʳ λ ksᴸ → inr (kᴸ ∷ ksᴸ)

-- The two clauses for a matched argument that is a choice or a failure. The
-- telescope is the supply, the other arguments, then `i`, `l` and `r`.
pushClauses : Name → List LiftedType → LiftedType → Nat → List Clause
pushClauses fᴸ as r p =
    clause (supplyArg ∷ (others as zero ++ choiceVars)) (vArg (var (k + 3)) ∷ pats as zero (k + 2) choicePat)
      (con (choiceCon r) (vArg (var 2 []) ∷ vArg (again 1) ∷ vArg (again 0) ∷ []))
  ∷ clause (supplyArg ∷ others as zero) (vArg (var k) ∷ pats as zero (k ∸ 1) failPat) (con (failCon r) [])
  ∷ []
  where
  k : Nat
  k = length as ∸ 1

  others : List LiftedType → Nat → Telescope
  others []       n = []
  others (a ∷ as) n = if n ≡ᵇ p then others as (suc n)
                      else (("x" , vArg (typeOf a)) ∷ others as (suc n))

  at : List LiftedType → Nat → Maybe LiftedType
  at []       n = nothing
  at (a ∷ as) n = if n ≡ᵇ p then just a else at as (suc n)

  choiceVars : Telescope
  choiceVars with at as zero
  ... | nothing = []
  ... | just t  = ("i" , vArg (def (quote ID) [])) ∷ ("l" , vArg (typeOf t)) ∷ ("r" , vArg (typeOf t)) ∷ []

  choicePat failPat : LiftedType → Pattern
  choicePat t = con (choiceCon t) (vArg (var 2) ∷ vArg (var 1) ∷ vArg (var 0) ∷ [])
  failPat t   = con (failCon t) []

  -- `v` is the variable of the next argument that is not matched.
  pats : List LiftedType → Nat → Nat → (LiftedType → Pattern) → List (Arg Pattern)
  pats []       n v q = []
  pats (a ∷ as) n v q = if n ≡ᵇ p then vArg (q a) ∷ pats as (suc n) v q
                        else vArg (var v) ∷ pats as (suc n) (v ∸ 1) q

  args : List LiftedType → Nat → Nat → Nat → List (Arg Term)
  args []       n v b = []
  args (a ∷ as) n v b = if n ≡ᵇ p then vArg (var b []) ∷ args as (suc n) v b
                        else vArg (var v []) ∷ args as (suc n) (v ∸ 1) b

  again : Nat → Term
  again b = def fᴸ (vArg (var (k + 3) []) ∷ args as zero (k + 2) b)

functionClauses : Name → Definition → Result (List Clause)
functionClauses f (function cs) = inr cs
functionClauses f _             = inl (not-a-function f)

-- What lifting `f` to `fᴸ` declares. It is computed apart from declaring it, so
-- that Link.Certify can compute it again and compare.
liftedFun : Copies → Env → Name → Name → TC (Type × List Clause)
liftedFun c Γ f fᴸ =
  getType f >>= λ ty → orRefuse (signature (types Γ) ty) >>= λ where
    (as , r) →
      getDefinition f >>= λ df → orRefuse (functionClauses f df) >>= λ cs →
      orRefuse (position f (length as) cs) >>= λ p →
      canChoose (clauseCallees cs) >>= λ ns →
      let Γ′ = env (types Γ) ((f , fᴸ) ∷ functions Γ) in
      orRefuse (liftClauses c ns Γ′ f cs) >>= λ csᴸ →
      returnTC (arrows (def (quote Supply) [] ∷ map typeOf as) (typeOf r) , (csᴸ ++ pushed as r p))
  where
  pushed : List LiftedType → LiftedType → Maybe Nat → List Clause
  pushed as r nothing  = []
  pushed as r (just p) = pushClauses fᴸ as r p

-- `liftFun Γ f fᴸ`: every lifted function takes a supply first.
liftFunWith : Copies → Env → Name → Name → TC ⊤
liftFunWith c Γ f fᴸ = liftedFun c Γ f fᴸ >>= λ where
  (ty , cs) → declareDef (vArg fᴸ) ty >> defineFun fᴸ cs

liftFun : Env → Name → Name → TC ⊤
liftFun = liftFunWith refuse-copies

------------------------------------------------------------------------
-- Printing what was generated, from the definition the host accepted

concat : List String → String
concat []       = ""
concat (s ∷ ss) = primStringAppend s (concat ss)

inScope : Telescope → {A : Set} → TC A → TC A
inScope []              m = m
inScope ((x , a) ∷ tel) m = extendContext x a (inScope tel m)

showPats : List (Arg Pattern) → List ErrorPart
showPats []             = []
showPats (arg _ p@(con _ (_ ∷ _)) ∷ ps) = strErr " (" ∷ pattErr p ∷ strErr ")" ∷ showPats ps
showPats (arg _ p ∷ ps) = strErr " " ∷ pattErr p ∷ showPats ps

showClauses : Name → List Clause → TC String
showClauses f []       = returnTC ""
showClauses f (clause tel ps t ∷ cs) =
  inScope tel (formatErrorParts (nameErr f ∷ (showPats ps ++ (strErr " = " ∷ termErr t ∷ [])))) >>= λ s →
  showClauses f cs >>= λ r → returnTC (concat (s ∷ "\n" ∷ r ∷ []))
showClauses f (absurd-clause _ _ ∷ cs) = showClauses f cs

showCons : List Name → TC String
showCons []       = returnTC ""
showCons (c ∷ cs) =
  getType c >>= λ t → formatErrorParts (strErr "  " ∷ nameErr c ∷ strErr " : " ∷ termErr t ∷ []) >>= λ s →
  showCons cs >>= λ r → returnTC (concat (s ∷ "\n" ∷ r ∷ []))

showDef : Name → TC String
showDef f = getType f >>= λ t →
  formatErrorParts (nameErr f ∷ strErr " : " ∷ termErr t ∷ []) >>= λ s → getDefinition f >>= λ where
    (function cs)    → showClauses f cs >>= λ r → returnTC (concat (s ∷ "\n" ∷ r ∷ []))
    (data-type _ cs) → showCons cs >>= λ r → returnTC (concat ("data " ∷ s ∷ " where\n" ∷ r ∷ []))
    _                → typeError (strErr "showDef: unsupported" ∷ nameErr f ∷ [])

macro
  shown : Name → Term → TC ⊤
  shown f hole = showDef f >>= λ s → unify hole (lit (string s))
