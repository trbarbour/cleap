{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA12E, the producer. Two macros put together a translation of a declaration of the
-- registry from its source term:
--
--   quietly q R f      : QuietFor R f        nothing in `f` chooses, whether it matches or not
--   stepwise q t R f   : TranslatesFor R f   `f` is a match whose step is quiet; the arm for zero may choose
--
-- `q` gives the quiet certificates of the functions that `f` calls, and `t` the ordinary
-- ones, which only the arm for zero may use. Nothing here is trusted, as in Link.Derive:
-- the macros propose a proof term, and Agda checks it against the generated program. What
-- is refused here would have had no rule, or no certificate.
module CA12E.Produce where

open import Kics.Base
open import Kics.Runtime using (left; right)
open import Kics.Lift using (_>>=_; _>>_; vArg; _≡ᵇ_; _∸_)
open import Meaning.Demand using (var; zeroᵉ; sucᵉ; pairᵉ; _⁇ᵉ_; failᵉ; bindᵉ; call; rec; ε; _▹_; here; there)
open import Link.Certify using (Registry; fun-link; check)
open import Link.Statement using (entryOf)
open import Link.Places
open import CA12E.Quiet
open import Agda.Builtin.Reflection hiding (primQNameEquality; nat) renaming (var to varᵀ)
open import Agda.Builtin.Reflection using () renaming (primQNameEquality to _==ⁿ_)

-- Source terms and their certificates, by name.
Certificates : Set
Certificates = List (Name × Name)

private
  -- A proof term, or why there is none.
  Proposal : Set → Set
  Proposal A = List ErrorPart ⊎ A

  infixl 1 _>>=ᵖ_
  _>>=ᵖ_ : {A B : Set} → Proposal A → (A → Proposal B) → Proposal B
  inl r >>=ᵖ k = inl r
  inr a >>=ᵖ k = k a

  propose : {A : Set} → Proposal A → TC A
  propose (inl r) = typeError (strErr "CA12E: " ∷ r)
  propose (inr a) = returnTC a

  ----------------------------------------------------------------------
  -- Reading a source term

  data Shape : Set where
    reading               : Nat → Shape
    nought failed         : Shape
    successor             : Term → Shape
    pairing either binding : Term → Term → Shape
    calling               : Name → List Term → Shape
    matching              : Nat → Term → Term → Shape
    other                 : Shape

  visibles : List (Arg Term) → List Term
  visibles []                                = []
  visibles (arg (arg-info visible _) a ∷ as) = a ∷ visibles as
  visibles (_ ∷ as)                          = visibles as

  -- The position of a variable, counted from the newest: `here` below some `there`s.
  position  : Term → Maybe Nat
  positions : List (Arg Term) → Maybe Nat
  position (con c as) with c ==ⁿ quote here | c ==ⁿ quote there | positions as
  ... | true | _    | _      = just zero
  ... | _    | true | just n = just (suc n)
  ... | _    | _    | _      = nothing
  position _ = nothing
  positions []                                = nothing
  positions (arg (arg-info visible _) a ∷ []) = position a
  positions (_ ∷ as)                          = positions as

  -- The arguments of a call, from the first to the last. Those of `done` come after.
  spine  : List Term → Term → Maybe (List Term)
  spines : List Term → List (Arg Term) → Maybe (List Term)
  spine done (con c as) with c ==ⁿ quote ε | c ==ⁿ quote _▹_
  ... | true | _    = just done
  ... | _    | true = spines done as
  ... | _    | _    = nothing
  spine done _ = nothing
  spines done (arg (arg-info visible _) bs ∷ arg (arg-info visible _) b ∷ []) = spine (b ∷ done) bs
  spines done (_ ∷ as) = spines done as
  spines done []       = nothing

  shape : Name → List Term → Shape
  shape c as with c ==ⁿ quote var | c ==ⁿ quote zeroᵉ | c ==ⁿ quote failᵉ | c ==ⁿ quote sucᵉ | c ==ⁿ quote pairᵉ | c ==ⁿ quote _⁇ᵉ_
                | c ==ⁿ quote bindᵉ | c ==ⁿ quote call | c ==ⁿ quote rec | as
  ... | true | _ | _ | _ | _ | _ | _ | _ | _ | x ∷ []          = at (position x)
    where
    at : Maybe Nat → Shape
    at (just n) = reading n
    at nothing  = other
  ... | _ | true | _ | _ | _ | _ | _ | _ | _ | []              = nought
  ... | _ | _ | true | _ | _ | _ | _ | _ | _ | []              = failed
  ... | _ | _ | _ | true | _ | _ | _ | _ | _ | a ∷ []          = successor a
  ... | _ | _ | _ | _ | true | _ | _ | _ | _ | a ∷ b ∷ []      = pairing a b
  ... | _ | _ | _ | _ | _ | true | _ | _ | _ | a ∷ b ∷ []      = either a b
  ... | _ | _ | _ | _ | _ | _ | true | _ | _ | a ∷ b ∷ []      = binding a b
  ... | _ | _ | _ | _ | _ | _ | _ | true | _ | def f [] ∷ a ∷ [] = given (spine [] a)
    where
    given : Maybe (List Term) → Shape
    given (just bs) = calling f bs
    given nothing   = other
  ... | _ | _ | _ | _ | _ | _ | _ | _ | true | con v x ∷ z ∷ b ∷ [] = on (v ==ⁿ quote var) (positions x)
    where
    on : Bool → Maybe Nat → Shape
    on true (just n) = matching n z b
    on _    _        = other
  ... | _ | _ | _ | _ | _ | _ | _ | _ | _ | _                  = other

  shapeOf : Term → Shape
  shapeOf (con c as) = shape c (visibles as)
  shapeOf _          = other

  ----------------------------------------------------------------------
  -- Where the generator puts the recursive call. In the step that is the only use of the
  -- newest variable but `d`, for `d` bindings around it. The latest turn is first.

  orElse : {A : Set} → Maybe A → Maybe A → Maybe A
  orElse (just a) _ = just a
  orElse nothing  b = b

  recursion : Nat → Nat → List Bool → Term → Maybe (List Bool)
  among     : Nat → Nat → List Bool → List Term → Maybe (List Bool)
  recursion zero    d p e = nothing
  recursion (suc n) d p e with shapeOf e
  ... | reading x  = if-same (x ≡ᵇ d)
    where
    if-same : Bool → Maybe (List Bool)
    if-same true  = just (false ∷ p)                      -- a call has its callee at the left
    if-same false = nothing
  ... | successor a  = recursion n d (false ∷ p) a
  ... | pairing a b  = among n d p (a ∷ b ∷ [])
  ... | either a b   = orElse (recursion n d (false ∷ p) a) (recursion n d (true ∷ p) b)
  ... | binding a b  = orElse (recursion n d (false ∷ p) a) (recursion n (suc d) (true ∷ p) b)
  ... | calling _ as = among n d (true ∷ p) as
  ... | _            = nothing
  among zero    d p as       = nothing
  among (suc n) d p []       = nothing
  among (suc n) d p (a ∷ as) = orElse (recursion n d (false ∷ p) a) (among n d (true ∷ p) as)

  turns : List Bool → Term
  turns []          = con (quote []) []
  turns (true ∷ p)  = con (quote _∷_) (vArg (con (quote true) []) ∷ vArg (turns p) ∷ [])
  turns (false ∷ p) = con (quote _∷_) (vArg (con (quote false) []) ∷ vArg (turns p) ∷ [])

  ----------------------------------------------------------------------
  -- The rules of a term: quiet ones, or those of Link.Places

  data Mode : Set where
    silent choosing : Mode

  record Rules : Set where
    field
      varʳ zeroʳ failʳ sucʳ pairʳ bindʳ callʳ no-argsʳ one-argʳ two-argsʳ : Name

  rules : Mode → Rules
  rules silent   = record { varʳ = quote var° ; zeroʳ = quote zero° ; failʳ = quote fail° ; sucʳ = quote suc° ; pairʳ = quote pair°
    ; bindʳ = quote bind° ; callʳ = quote call° ; no-argsʳ = quote no-args° ; one-argʳ = quote one-arg° ; two-argsʳ = quote two-args° }
  rules choosing = record { varʳ = quote var⁺ ; zeroʳ = quote zero⁺ ; failʳ = quote fail⁺ ; sucʳ = quote suc⁺ ; pairʳ = quote pair⁺
    ; bindʳ = quote bind⁺ ; callʳ = quote call⁺ ; no-argsʳ = quote no-args⁺ ; one-argʳ = quote one-arg⁺ ; two-argsʳ = quote two-args⁺ }

  use : Name → List Term → Term
  use f ts = def f (args ts)
    where
    args : List Term → List (Arg Term)
    args []       = []
    args (t ∷ ts) = vArg t ∷ args ts

  L R : Term → Term
  L s = use (quote left) (s ∷ [])
  R s = use (quote right) (s ∷ [])

  ignoring : Nat → Term → Term
  ignoring zero    t = t
  ignoring (suc n) t = lam visible (abs "_" (ignoring n t))

  by-refl : Nat → Term
  by-refl n = ignoring n (con (quote refl) [])

  find : Name → Certificates → Maybe Name
  find c []             = nothing
  find c ((d , t) ∷ ts) with c ==ⁿ d
  ... | true  = just t
  ... | false = find c ts

  module _ (quiets others : Certificates) where

    -- The certificate of a callee, at its supply. A quiet one also serves as an ordinary one.
    certificate : Mode → Name → Term → Proposal Term
    certificate m c s with m | find c quiets | find c others
    ... | silent   | just q  | _       = inr (def q (vArg s ∷ []))
    ... | silent   | nothing | _       = inl (nameErr c ∷ strErr " is called where nothing may choose, and no certificate that it is quiet is given" ∷ [])
    ... | choosing | just q  | _       = inr (use (quote loosen) (def q [] ∷ s ∷ []))
    ... | choosing | nothing | just t  = inr (def t (vArg s ∷ []))
    ... | choosing | nothing | nothing = inl (nameErr c ∷ strErr " is called, and no certificate for it is given" ∷ [])

    -- The first number bounds the depth.
    term : Nat → Mode → Term → Term → Proposal Term
    list : Nat → Mode → Term → List Term → Proposal Term
    term zero    m s e = inl (strErr "the source term is too deep" ∷ [])
    term (suc n) m s e with shapeOf e
    ... | reading _   = shown e
      where
      shown : Term → Proposal Term
      shown (con _ as) with visibles as
      ... | x ∷ _ = inr (use (Rules.varʳ (rules m)) (s ∷ x ∷ []))
      ... | []    = inl (strErr "a variable without its position" ∷ [])
      shown _     = inl (strErr "a variable without its position" ∷ [])
    ... | nought       = inr (use (Rules.zeroʳ (rules m)) (s ∷ []))
    ... | failed       = inr (use (Rules.failʳ (rules m)) (s ∷ by-refl 1 ∷ []))
    ... | successor a  = term n m (L s) a >>=ᵖ λ t → inr (use (Rules.sucʳ (rules m)) (s ∷ t ∷ []))
    ... | pairing a b  = term n m (L s) a >>=ᵖ λ t → term n m (L (R s)) b >>=ᵖ λ u → inr (use (Rules.pairʳ (rules m)) (s ∷ t ∷ u ∷ []))
    ... | binding a b  = term n m (L s) a >>=ᵖ λ t → term n m (R s) b >>=ᵖ λ u → inr (use (Rules.bindʳ (rules m)) (s ∷ t ∷ u ∷ []))
    ... | either a b   = choice m
      where
      choice : Mode → Proposal Term
      choice silent   = inl (strErr "there is a choice where nothing may choose" ∷ [])
      choice choosing = term n m (L s) a >>=ᵖ λ t → term n m (R s) b >>=ᵖ λ u → inr (use (quote choice⁺) (s ∷ t ∷ u ∷ []))
    ... | calling c as = list n m (R s) as >>=ᵖ λ ts → certificate m c (L s) >>=ᵖ λ t → inr (use (Rules.callʳ (rules m)) (s ∷ ts ∷ t ∷ []))
    ... | matching _ _ _ = inl (strErr "a match inside a term has no rule here" ∷ [])
    ... | other        = inl (strErr "no rule for " ∷ termErr e ∷ [])

    list zero    m s as           = inl (strErr "the source term is too deep" ∷ [])
    list (suc n) m s []           = inr (use (Rules.no-argsʳ (rules m)) (s ∷ []))
    list (suc n) m s (a ∷ [])     = term n m (L s) a >>=ᵖ λ t → inr (use (Rules.one-argʳ (rules m)) (s ∷ t ∷ []))
    list (suc n) m s (a ∷ b ∷ []) = term n m (L s) a >>=ᵖ λ t → term n m (L (R s)) b >>=ᵖ λ u → inr (use (Rules.two-argsʳ (rules m)) (s ∷ t ∷ u ∷ []))
    list (suc n) m s _            = inl (strErr "a call with more than two arguments" ∷ [])

  ----------------------------------------------------------------------
  -- The match itself

  arity : Type → Nat
  arity (pi _ (abs _ t)) = suc (arity t)
  arity _                = zero

  positionTerm : Nat → Term
  positionTerm zero    = con (quote here) []
  positionTerm (suc n) = con (quote there) (vArg (positionTerm n) ∷ [])

  -- The function as the rule wants it: λ s n γ → fᴸ s …, with `n` in the place of the
  -- variable `x` and the others from `γ`. `k` arguments are left.
  asRule : Name → Nat → Nat → Term
  asRule fᴸ k x = lam visible (abs "s" (lam visible (abs "n" (lam visible (abs "γ" (use fᴸ (varᵀ 2 [] ∷ from k)))))))
    where
    back : Nat → Term
    back zero    = varᵀ 0 []
    back (suc i) = use (quote fst) (back i ∷ [])
    pick : Bool → Nat → Term
    pick true  i = varᵀ 1 []
    pick false i = use (quote snd) (back i ∷ [])
    from : Nat → List Term
    from zero    = []
    from (suc i) = pick (i ≡ᵇ x) i ∷ from i

  under-supply : Proposal Term → Proposal Term
  under-supply t = t >>=ᵖ λ t → inr (lam visible (abs "s" t))

  place-or-any : Maybe (List Bool) → List Bool
  place-or-any (just p) = p
  place-or-any nothing  = false ∷ []

  matched : Name → Name → Nat → Nat → Term → Term → Term → Term → Proposal Term
  matched rule fᴸ k x z b tz tb = checked k
    where
    proof : Term
    proof = use rule (asRule fᴸ k x ∷ positionTerm x ∷ turns (place-or-any (recursion 99 zero [] b))
      ∷ by-refl 2 ∷ by-refl 3 ∷ by-refl 5 ∷ by-refl 2 ∷ tz ∷ tb ∷ [])
    checked : Nat → Proposal Term
    checked (suc zero)       = inr proof
    checked (suc (suc zero)) = inr proof
    checked _                = inl (strErr "only matches in functions of one or two arguments are covered" ∷ [])

  body : Name → TC Term
  body fᴱ = getDefinition fᴱ >>= λ where
    (function (clause [] [] t ∷ [])) → returnTC t
    _                                → typeError (strErr "CA12E: " ∷ nameErr fᴱ ∷ strErr " is not a source term" ∷ [])

  s₀ : Term
  s₀ = varᵀ 0 []

  -- What stands outside a step has no recursive result, so `quiet` serves both.
  quiet-proof : Certificates → Name → Nat → Term → Proposal Term
  quiet-proof q fᴸ k e with shapeOf e
  ... | matching x z b = under-supply (term q [] 99 silent s₀ z) >>=ᵖ λ tz → under-supply (term q [] 99 silent s₀ b) >>=ᵖ λ tb →
                         matched (quote match°) fᴸ k x z b tz tb
  ... | _              = under-supply (term q [] 99 silent s₀ e)

  step-proof : Certificates → Certificates → Name → Nat → Term → Proposal Term
  step-proof q t fᴸ k e with shapeOf e
  ... | matching x z b = under-supply (term q t 99 choosing s₀ z) >>=ᵖ λ tz → under-supply (term q [] 99 silent s₀ b) >>=ᵖ λ tb →
                         matched (quote match⁺) fᴸ k x z b tz tb
  ... | _              = inl (strErr "this declaration has no match" ∷ [])

-- The proposals for a program and a source term that are given apart. The controls use
-- them to show that a wrong pair is refused by the checker, and not only by the registry.
propose-quiet : Certificates → Name → Name → TC Term
propose-quiet q fᴸ fᴱ = getType fᴸ >>= λ ty → body fᴱ >>= λ e → propose (quiet-proof q fᴸ (arity ty ∸ 1) e)

propose-step : Certificates → Certificates → Name → Name → TC Term
propose-step q t fᴸ fᴱ = getType fᴸ >>= λ ty → body fᴱ >>= λ e → propose (step-proof q t fᴸ (arity ty ∸ 1) e)

macro
  quietly : Certificates → Registry → Name → Term → TC ⊤
  quietly q R f hole = check R >> (entryOf f (Registry.functions R) >>= λ where
    (fun-link _ fᴸ fᴱ _) → propose-quiet q fᴸ fᴱ >>= unify hole)

  stepwise : Certificates → Certificates → Registry → Name → Term → TC ⊤
  stepwise q t R f hole = check R >> (entryOf f (Registry.functions R) >>= λ where
    (fun-link _ fᴸ fᴱ _) → propose-step q t fᴸ fᴱ >>= unify hole)

  -- The same for a program and a source term that no registry ties together.
  quietly-for : Certificates → Name → Name → Term → TC ⊤
  quietly-for q fᴸ fᴱ hole = propose-quiet q fᴸ fᴱ >>= unify hole

  stepwise-for : Certificates → Certificates → Name → Name → Term → TC ⊤
  stepwise-for q t fᴸ fᴱ hole = propose-step q t fᴸ fᴱ >>= unify hole
