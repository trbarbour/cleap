{-# OPTIONS --safe --cubical-compatible #-}

-- `derive cs R f`: a translation for the declaration `f` of the registry `R`, put
-- together from the rules in Link.Places and Link.Spine as its source term says. `cs` gives the
-- certificates of the functions that `f` calls. Nothing here is trusted. The macro
-- reads the source term alone and makes a proposal, and Agda checks that against
-- the lifted program. Recursion isn't covered: what one step of it chooses has to
-- be named, and that is written by hand.
module Link.Derive where

open import Kics.Base
open import Kics.Runtime using (left; right)
open import Kics.Lift using (_>>=_; _>>_; vArg)
open import Meaning.Demand using (var; zeroᵉ; sucᵉ; pairᵉ; _⁇ᵉ_; failᵉ; bindᵉ; call; ε; _▹_)
open import Link.Certify using (Registry; FunLink; fun-link; check; refuse)
open import Link.Statement using (entryOf)
open import Link.Places using (var⁺; zero⁺; fail⁺; suc⁺; pair⁺; choice⁺; bind⁺)
open import Link.Spine using (ε⁺; _▹⁺_; call-of)
open import Agda.Builtin.Reflection hiding (primQNameEquality; nat) renaming (var to varᵀ)
open import Agda.Builtin.Reflection using () renaming (primQNameEquality to _==ⁿ_)

-- A source term and its certificate, by name.
Certificates : Set
Certificates = List (Name × Name)

private
  certificate : Name → Certificates → TC Name
  certificate c []             = refuse (nameErr c ∷ strErr " is called, and no certificate for it is given" ∷ [])
  certificate c ((d , t) ∷ ts) with c ==ⁿ d
  ... | true  = returnTC t
  ... | false = certificate c ts

  shown : List (Arg Term) → List Term
  shown []                                = []
  shown (arg (arg-info visible _) a ∷ as) = a ∷ shown as
  shown (_ ∷ as)                          = shown as

  given : List Term → List (Arg Term)
  given []       = []
  given (t ∷ ts) = vArg t ∷ given ts

  L R : Term → Term
  L s = def (quote left) (vArg s ∷ [])
  R s = def (quote right) (vArg s ∷ [])

  data Shape : Set where
    variable-at           : Term → Shape
    nought failed         : Shape
    successor             : Term → Shape
    pair-of either binding : Term → Term → Shape
    calling               : Name → Term → Shape
    no-arguments          : Shape
    more                  : Term → Term → Shape
    other                 : Shape

  shape : Name → List Term → Shape
  shape c as with c ==ⁿ quote var | c ==ⁿ quote zeroᵉ | c ==ⁿ quote failᵉ | c ==ⁿ quote sucᵉ | c ==ⁿ quote pairᵉ | c ==ⁿ quote _⁇ᵉ_
                | c ==ⁿ quote bindᵉ | c ==ⁿ quote call | c ==ⁿ quote ε | c ==ⁿ quote _▹_ | as
  ... | true | _ | _ | _ | _ | _ | _ | _ | _ | _ | x ∷ []         = variable-at x
  ... | _ | true | _ | _ | _ | _ | _ | _ | _ | _ | []             = nought
  ... | _ | _ | true | _ | _ | _ | _ | _ | _ | _ | []             = failed
  ... | _ | _ | _ | true | _ | _ | _ | _ | _ | _ | a ∷ []         = successor a
  ... | _ | _ | _ | _ | true | _ | _ | _ | _ | _ | a ∷ b ∷ []     = pair-of a b
  ... | _ | _ | _ | _ | _ | true | _ | _ | _ | _ | a ∷ b ∷ []     = either a b
  ... | _ | _ | _ | _ | _ | _ | true | _ | _ | _ | a ∷ b ∷ []     = binding a b
  ... | _ | _ | _ | _ | _ | _ | _ | true | _ | _ | def f [] ∷ a ∷ [] = calling f a
  ... | _ | _ | _ | _ | _ | _ | _ | _ | true | _ | []             = no-arguments
  ... | _ | _ | _ | _ | _ | _ | _ | _ | _ | true | as ∷ a ∷ []    = more as a
  ... | _ | _ | _ | _ | _ | _ | _ | _ | _ | _    | _              = other

  shapeOf : Term → Shape
  shapeOf (con c as) = shape c (shown as)
  shapeOf _          = other

  module _ (cs : Certificates) where
    -- The certificate of a term at the place `s`. The number bounds the depth.
    term : Nat → Term → Term → TC Term
    -- That of the arguments `e` for the supply `s`, and what is left of it after them. The
    -- last argument is the outermost constructor, so the places come from the inside.
    args : Nat → Term → Term → TC (Term × Term)

    term zero    s e = refuse (strErr "the source term is too deep: " ∷ termErr e ∷ [])
    term (suc n) s e with shapeOf e
    ... | variable-at x = returnTC (def (quote var⁺) (given (s ∷ x ∷ [])))
    ... | nought        = returnTC (def (quote zero⁺) (given (s ∷ [])))
    ... | failed        = returnTC (def (quote fail⁺) (given (s ∷ lam visible (abs "_" (con (quote refl) [])) ∷ [])))
    ... | successor a   = term n (L s) a >>= λ t → returnTC (def (quote suc⁺) (given (s ∷ t ∷ [])))
    ... | pair-of a b   = term n (L s) a >>= λ t → term n (L (R s)) b >>= λ u → returnTC (def (quote pair⁺) (given (s ∷ t ∷ u ∷ [])))
    ... | either a b    = term n (L s) a >>= λ t → term n (R s) b >>= λ u → returnTC (def (quote choice⁺) (given (s ∷ t ∷ u ∷ [])))
    ... | binding a b   = term n (L s) a >>= λ t → term n (R s) b >>= λ u → returnTC (def (quote bind⁺) (given (s ∷ t ∷ u ∷ [])))
    ... | calling f as  = args n (R s) as >>= λ { (ts , _) → certificate f cs >>= λ c →
                          returnTC (def (quote call-of) (given (s ∷ ts ∷ def c [] ∷ []))) }
    ... | _             = refuse (strErr "no rule for " ∷ termErr e ∷ [])

    args zero    s e = refuse (strErr "too many arguments: " ∷ termErr e ∷ [])
    args (suc n) s e with shapeOf e
    ... | no-arguments = returnTC (con (quote ε⁺) [] , s)
    ... | more as a    = args n s as >>= λ { (ts , r) → term n (L r) a >>= λ t → returnTC (con (quote _▹⁺_) (given (ts ∷ t ∷ [])) , R r) }
    ... | _            = refuse (strErr "no rule for the arguments " ∷ termErr e ∷ [])

  body : Name → Definition → TC Term
  body f (function (clause [] [] t ∷ [])) = returnTC t
  body f _ = refuse (nameErr f ∷ strErr " is not a source term" ∷ [])

-- The derivation proposed for `f`, as a function of the supply, before it is checked.
proposal : Certificates → Registry → Name → TC Term
proposal cs R f = check R >> (entryOf f (Registry.functions R) >>= λ where
  (fun-link _ _ fᴱ _) → getDefinition fᴱ >>= body fᴱ >>= λ e → term cs 99 (varᵀ 0 []) e >>= λ t →
    returnTC (lam visible (abs "s" t)))

macro
  derive : Certificates → Registry → Name → Term → TC ⊤
  derive cs R f hole = proposal cs R f >>= unify hole
