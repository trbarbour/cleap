{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA12F, part 2. `derive-any cs R f`: what Link.Derive does, for calls with any number
-- of arguments. It is a private copy of that proposal, since the library's own is one
-- mutual recursion that can't be extended from outside; only the case for arguments is
-- new. As there, nothing is trusted: the macro reads the source term, proposes a
-- derivation, and Agda checks it against the lifted program. A term with a recursion of
-- its own isn't covered, and needs a certificate by hand.
module CA12F.Derive where

open import Kics.Base
open import Kics.Runtime using (left; right)
open import Kics.Lift using (_>>=_; _>>_; vArg)
open import Meaning.Demand using (var; zeroᵉ; sucᵉ; pairᵉ; _⁇ᵉ_; failᵉ; bindᵉ; call; ε; _▹_)
open import Link.Certify using (Registry; FunLink; fun-link; check; refuse)
open import Link.Statement using (entryOf)
open import Link.Derive using (Certificates)
open import Link.Places using (var⁺; zero⁺; fail⁺; suc⁺; pair⁺; choice⁺; bind⁺)
open import CA12F.Spine using (ε⁺; _▹⁺_; call-of)
open import Agda.Builtin.Reflection hiding (primQNameEquality; nat) renaming (var to varᵀ)
open import Agda.Builtin.Reflection using () renaming (primQNameEquality to _==ⁿ_)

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

  rule : Name → List Term → Term
  rule f ts = def f (given ts)
    where
    given : List Term → List (Arg Term)
    given []       = []
    given (t ∷ ts) = vArg t ∷ given ts

  L R : Term → Term
  L s = def (quote left) (vArg s ∷ [])
  R s = def (quote right) (vArg s ∷ [])

  data Former : Set where
    variable-of nought failed successor pairing either binding calling no-more one-more other : Former

  formers : List (Name × Former)
  formers = (quote var , variable-of) ∷ (quote zeroᵉ , nought) ∷ (quote failᵉ , failed) ∷ (quote sucᵉ , successor)
    ∷ (quote pairᵉ , pairing) ∷ (quote _⁇ᵉ_ , either) ∷ (quote bindᵉ , binding) ∷ (quote call , calling)
    ∷ (quote ε , no-more) ∷ (quote _▹_ , one-more) ∷ []

  former : Name → List (Name × Former) → Former
  former c []             = other
  former c ((d , k) ∷ ks) with c ==ⁿ d
  ... | true  = k
  ... | false = former c ks

  apart-from : Term → Former × List Term
  apart-from (con c as) = former c formers , shown as
  apart-from _          = other , []

module _ (cs : Certificates) where
  -- The certificate of a term at the place `s`. The number bounds the depth.
  term : Nat → Term → Term → TC Term
  -- That of the arguments `e` for a supply `s`, and the supply that is left after them.
  -- The last argument is the outermost constructor, so the places come from the inside.
  args : Nat → Term → Term → TC (Term × Term)

  term zero    s e = refuse (strErr "the source term is too deep: " ∷ termErr e ∷ [])
  term (suc n) s e with apart-from e
  ... | variable-of , x ∷ []   = returnTC (rule (quote var⁺) (s ∷ x ∷ []))
  ... | nought , []            = returnTC (rule (quote zero⁺) (s ∷ []))
  ... | failed , []            = returnTC (rule (quote fail⁺) (s ∷ lam visible (abs "_" (con (quote refl) [])) ∷ []))
  ... | successor , a ∷ []     = term n (L s) a >>= λ t → returnTC (rule (quote suc⁺) (s ∷ t ∷ []))
  ... | pairing , a ∷ b ∷ []   = term n (L s) a >>= λ t → term n (L (R s)) b >>= λ u → returnTC (rule (quote pair⁺) (s ∷ t ∷ u ∷ []))
  ... | either , a ∷ b ∷ []    = term n (L s) a >>= λ t → term n (R s) b >>= λ u → returnTC (rule (quote choice⁺) (s ∷ t ∷ u ∷ []))
  ... | binding , a ∷ b ∷ []   = term n (L s) a >>= λ t → term n (R s) b >>= λ u → returnTC (rule (quote bind⁺) (s ∷ t ∷ u ∷ []))
  ... | calling , def f [] ∷ as ∷ [] =
    args n (R s) as >>= λ { (ts , _) → certificate f cs >>= λ c → returnTC (rule (quote call-of) (s ∷ ts ∷ def c [] ∷ [])) }
  ... | _                      = refuse (strErr "no rule for " ∷ termErr e ∷ [])

  args zero    s e = refuse (strErr "too many arguments: " ∷ termErr e ∷ [])
  args (suc n) s e with apart-from e
  ... | no-more , []           = returnTC (con (quote ε⁺) [] , s)
  ... | one-more , as ∷ a ∷ [] = args n s as >>= λ { (ts , r) → term n (L r) a >>= λ t →
                                 returnTC (con (quote _▹⁺_) (vArg ts ∷ vArg t ∷ []) , R r) }
  ... | _                      = refuse (strErr "no rule for the arguments " ∷ termErr e ∷ [])

private
  body : Name → Definition → TC Term
  body f (function (clause [] [] t ∷ [])) = returnTC t
  body f _ = refuse (nameErr f ∷ strErr " is not a source term" ∷ [])

-- The derivation proposed for `f`, as a function of the supply, before it is checked.
proposal : Certificates → Registry → Name → TC Term
proposal cs R f = check R >> (entryOf f (Registry.functions R) >>= λ where
  (fun-link _ _ fᴱ _) → getDefinition fᴱ >>= body fᴱ >>= λ e → term cs 99 (varᵀ 0 []) e >>= λ t →
    returnTC (lam visible (abs "s" t)))

macro
  derive-any : Certificates → Registry → Name → Term → TC ⊤
  derive-any cs R f hole = proposal cs R f >>= unify hole
