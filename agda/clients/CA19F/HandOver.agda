{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA19F, the producer: the command `hand-over`, which reads a certified query and
-- defines its `Offer`. It finds the names of the two generated definitions in the registry,
-- and rebuilds the program from the quoted source term.
--
-- NOTHING HERE IS TRUSTED. The command proposes a term, and both equations in it are `refl`,
-- which Agda has to accept for the type `Offer fᴱ fᴸ`. A wrong name in the registry or a
-- fault below makes the definition fail. What the reader doesn't know becomes `ordinary`,
-- with a reason, and never a guess.
module CA19F.HandOver where

open import Kics.Base
open import Kics.Lift using (_>>=_; _>>_; vArg; assoc; map; if_then_else_)
open import Link.Certify hiding (index; bound)
open import Link.Statement using (entryOf)
open import Meaning.Demand using (Exp; Ty; Var; var; zeroᵉ; sucᵉ; pairᵉ; bindᵉ; call; ε; _▹_; here; there)
open import Kics.Examples using (+ᴱ)
open import CA11H.Workload using (minusᴱ; settledᴱ)
open import CA18B.Syntax using (Sum; nil; up; at; _⊕_)
open import CA19F.Program
open import CA19F.Package
open import Agda.Builtin.String using (String)
open import Agda.Builtin.Reflection renaming (primQNameEquality to _==ⁿ_) hiding (nat)
import Agda.Builtin.Reflection as R

private
  Read : Set → Set
  Read A = String ⊎ A

  infixl 1 _then_
  _then_ : {A B : Set} → Read A → (A → Read B) → Read B
  inl r then k = inl r
  inr a then k = k a

  explicit hidden-ones : List (Arg Term) → List Term
  explicit []                                 = []
  explicit (arg (arg-info visible _) a ∷ as) = a ∷ explicit as
  explicit (_ ∷ as)                           = explicit as
  hidden-ones []                                = []
  hidden-ones (arg (arg-info hidden _) a ∷ as) = a ∷ hidden-ones as
  hidden-ones (_ ∷ as)                          = hidden-ones as

  made : Name → List Term → Term
  made c as = con c (map vArg as)

  -- A term by its constructor and its visible arguments
  data View : Set where
    node  : Name → List Term → List Term → View       -- the hidden ones first
    other : View

  view : Term → View
  view (con c as) = node c (hidden-ones as) (explicit as)
  view _          = other

  callee : Term → Maybe Name
  callee (def f []) = just f
  callee _          = nothing

  is : Name → Term → Bool
  is f (def g []) = f ==ⁿ g
  is f _          = false

  -- The type of a variable is the last hidden argument of `var`.
  number-type : List Term → Bool
  number-type []                       = false
  number-type (con c [] ∷ [])          = c ==ⁿ quote Ty.nat
  number-type (_ ∷ t ∷ ts)             = number-type (t ∷ ts)
  number-type (_ ∷ [])                 = false

  -- Two arguments of a call
  two-args : Term → Maybe (Term × Term)
  two-args t with view t
  ... | node _ _ (as ∷ b ∷ []) with view as
  ...   | node _ _ (_ ∷ a ∷ []) = just (a , b)
  ...   | _                     = nothing
  two-args t | _ = nothing

  no-sum : {A : Set} → Read A
  no-sum = inl "a number is not a sum of variables and units"

  -- `n` bounds the depth, and is given as a constant below.
  sum : Nat → Term → Read Term
  sum zero    t = inl "too deep"
  sum (suc n) t with view t
  ... | node c hs as = by (c ==ⁿ quote Exp.var) (c ==ⁿ quote zeroᵉ) (c ==ⁿ quote sucᵉ) (c ==ⁿ quote call) as
    where
    plus : Bool → Maybe (Term × Term) → Read Term
    plus true (just (a , b)) = sum n a then λ a′ → sum n b then λ b′ → inr (made (quote _⊕_) (a′ ∷ b′ ∷ []))
    plus _    _              = no-sum
    by : Bool → Bool → Bool → Bool → List Term → Read Term
    by true _    _    _    (x ∷ [])     = if number-type hs then inr (made (quote at) (x ∷ [])) else no-sum
    by _    true _    _    _            = inr (made (quote nil) [])
    by _    _    true _    (a ∷ [])     = sum n a then λ a′ → inr (made (quote up) (a′ ∷ []))
    by _    _    _    true (f ∷ gs ∷ []) = plus (is (quote +ᴱ) f) (two-args gs)
    by _    _    _    _    _            = no-sum
  ... | other = no-sum

  sums : Nat → Term → Read Term
  sums zero    t = inl "too deep"
  sums (suc n) t with view t
  ... | node _ _ []            = inr (made (quote εˢ) [])
  ... | node _ _ (as ∷ a ∷ []) = sums n as then λ as′ → sum n a then λ a′ → inr (made (quote _▹ˢ_) (as′ ∷ a′ ∷ []))
  ... | _                      = inl "the arguments of a draw can't be read"

  -- The target without the draws around it
  outside : Nat → Term → Read Term
  outside zero    x = inr x
  outside (suc d) x with view x
  ... | node _ _ (y ∷ []) = outside d y
  ... | _                 = inl "the target is a number that the query draws"

  target : Nat → Term → Read Term
  target d t with view t
  ... | node c hs (x ∷ []) = if (c ==ⁿ quote Exp.var) && number-type hs then outside d x else inl "the target is not a parameter"
  ... | _                  = inl "the target is not a parameter"

  pair-of : Term → Read (Term × Term)
  pair-of t with view t
  ... | node c _ (a ∷ b ∷ []) = if c ==ⁿ quote pairᵉ then inr (a , b) else inl "what follows the test is not a pair of sums"
  ... | _                     = inl "what follows the test is not a pair of sums"

  -- `d` draws are around the term. The program and the target.
  program : List (Name × Name) → Nat → Nat → Term → Read (Term × Term)
  program ls zero    d t = inl "too deep"
  program ls (suc n) d t with view t
  ... | node c _ (a ∷ b ∷ []) = if c ==ⁿ quote bindᵉ then drawn (view a) else (if c ==ⁿ quote call then tested (is (quote settledᴱ) a) (two-args b) else inl "no test is at the end")
    where
    named : Maybe Name → Term → Read (Term × Term)
    named (just g) as with assoc g ls
    ... | just gᴸ = sums n as then λ as′ → program ls n (suc d) b then λ where
      (P , t) → inr (made (quote draw) (def g [] ∷ def gᴸ [] ∷ as′ ∷ P ∷ []) , t)
    ... | nothing = inl "a draw calls a function without an entry"
    named nothing as = inl "a draw is not a call"
    drawn : View → Read (Term × Term)
    drawn (node k _ (f ∷ as ∷ [])) = if k ==ⁿ quote call then named (callee f) as else inl "a draw is not a call"
    drawn _                        = inl "a draw is not a call"
    minus-of : View → Term → Read (Term × Term)
    minus-of (node k _ (f ∷ as ∷ [])) p with (k ==ⁿ quote call) && is (quote minusᴱ) f | two-args as
    ... | true | just (t , g) = target d t then λ t′ → sum n g then λ g′ → pair-of p then λ where
      (x , y) → sum n x then λ x′ → sum n y then λ y′ → inr (made (quote test) (g′ ∷ x′ ∷ y′ ∷ []) , t′)
    ... | _ | _ = inl "the test is not of a subtraction"
    minus-of _ p = inl "the test is not of a subtraction"
    tested : Bool → Maybe (Term × Term) → Read (Term × Term)
    tested true (just (m , p)) = minus-of (view m) p
    tested _    _              = inl "no test is at the end"
  ... | _ = inl "no test is at the end"

  offered : Read (Term × Term) → Term
  offered (inl why)     = made (quote ordinary) (lit (string why) ∷ [])
  offered (inr (P , t)) = made (quote checked) (made (quote package) (P ∷ t ∷ con (quote refl) []
    ∷ lam visible (abs "s" (lam visible (abs "γ" (con (quote refl) [])))) ∷ []) ∷ [])

  body : Name → Definition → TC Term
  body f (function (clause [] [] t ∷ [])) = returnTC t
  body f _ = refuse (nameErr f ∷ strErr " is not a source term" ∷ [])

-- `unquoteDecl o = hand-over R (quote f) o` for a query `f` with an entry in `R`
hand-over : Registry → Name → Name → TC ⊤
hand-over R f o = entryOf f (Registry.functions R) >>= λ where
  (fun-link _ fᴸ fᴱ _) → getDefinition fᴱ >>= body fᴱ >>= λ t →
    declareDef (vArg o) (def (quote Offer) (vArg (def fᴱ []) ∷ vArg (def fᴸ []) ∷ [])) >>
    defineFun o (clause [] [] (offered (program (map (λ { (fun-link _ gᴸ gᴱ _) → gᴱ , gᴸ }) (Registry.functions R)) 99 0 t)) ∷ [])
