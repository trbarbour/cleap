{-# OPTIONS --safe --cubical-compatible #-}

-- Saved searches, the print of a program: one number for all the code that a function
-- reaches, taken by a macro when the client is compiled. A changed program has another
-- print, and then an old text is refused (Saved.Header).
--
-- The macro begins at the function and goes on to each function that occurs in what it has
-- seen, through the generated programs and the runtime, down to Agda's primitives. A
-- function counts by its clauses and by the order in which it was first seen. So its name
-- and its module make no difference, and neither do comments and names of variables.
-- Constructors, types and primitives count by their names.
--
-- Where the code can't be seen, as in an `opaque` or `abstract` block, the macro stops with
-- an error. It does the same where Agda hasn't yet found a part that the program leaves to
-- it. It doesn't leave out silently what it can't follow.
--
-- NOT PROVED: Agda has no theorem about its own reflection. Two programs can have one print
-- by accident, about once in 10^18.
module Saved.Print where

open import Kics.Base
open import Agda.Builtin.Bool using (Bool; true; false)
open import Agda.Builtin.Char using (primCharToNat)
open import Agda.Builtin.Float using (Float; primFloatToWord64)
open import Agda.Builtin.Nat using (_*_; mod-helper) renaming (_==_ to _==ᴺ_)
open import Agda.Builtin.Reflection renaming (primQNameEquality to _==ⁿ_)
open import Agda.Builtin.String using (String; primStringToList)
open import Agda.Builtin.Word using (primWord64ToNat)

-- The print of these two functions. The index ties the number to them, so a print can't be
-- given to other functions by mistake. Write `print-it`, and never the constructor.
data Print {F G : Set} (f : F) (g : G) : Set where
  taken : Nat → Print f g

number-of-print : {F G : Set} {f : F} {g : G} → Print f g → Nat
number-of-print (taken n) = n

------------------------------------------------------------------------
-- Code as tokens

private
  data Token : Set where
    num  : Nat → Token
    named called : Name → Token         -- by its name; a definition, which may have clauses
    unsolved : Token                    -- a part that Agda hasn't found yet

  Tokens : Set
  Tokens = List Token → List Token

  chars : String → Tokens
  chars s ts = go (primStringToList s)
    where
    go : List _ → List Token
    go []       = num 0 ∷ ts
    go (c ∷ cs) = num (suc (primCharToNat c)) ∷ go cs

  -- By its bits, so 0.0 and -0.0 differ. All that aren't numbers are one.
  float-code : Float → Nat
  float-code x with primFloatToWord64 x
  ... | just w  = suc (primWord64ToNat w)
  ... | nothing = 0

  literal : Literal → Tokens
  literal (nat n)    ts = num 1 ∷ num n ∷ ts
  literal (word64 w) ts = num 2 ∷ num (primWord64ToNat w) ∷ ts
  literal (float x)  ts = num 3 ∷ num (float-code x) ∷ ts
  literal (char c)   ts = num 4 ∷ num (primCharToNat c) ∷ ts
  literal (string s) ts = num 5 ∷ chars s ts
  literal (name f)   ts = num 6 ∷ named f ∷ ts
  literal (meta _)   ts = unsolved ∷ ts

  term    : Term → Tokens
  args    : List (Arg Term) → Tokens
  sort    : Sort → Tokens
  pattern′ : Pattern → Tokens
  patterns : List (Arg Pattern) → Tokens
  clauses : List Clause → Tokens
  term (var x as)               ts = num 10 ∷ num x ∷ args as ts
  term (con c as)               ts = num 11 ∷ named c ∷ args as ts
  term (def f as)               ts = num 12 ∷ called f ∷ args as ts
  term (lam _ (abs _ t))        ts = num 13 ∷ term t ts
  term (pat-lam cs as)          ts = num 14 ∷ clauses cs (args as ts)
  term (pi (arg _ a) (abs _ b)) ts = num 15 ∷ term a (term b ts)
  term (agda-sort s)            ts = num 16 ∷ sort s ts
  term (lit l)                  ts = num 17 ∷ literal l ts
  term (meta _ _)               ts = unsolved ∷ ts
  term unknown                  ts = num 19 ∷ ts          -- such as the parameters of a constructor, which Agda leaves out
  args []             ts = num 20 ∷ ts
  args (arg _ t ∷ as) ts = num 21 ∷ term t (args as ts)
  sort (set t)     ts = num 22 ∷ term t ts
  sort (lit n)     ts = num 23 ∷ num n ∷ ts
  sort (prop t)    ts = num 24 ∷ term t ts
  sort (propLit n) ts = num 25 ∷ num n ∷ ts
  sort (inf n)     ts = num 26 ∷ num n ∷ ts
  sort unknown     ts = num 27 ∷ ts
  pattern′ (con c ps) ts = num 30 ∷ named c ∷ patterns ps ts
  pattern′ (dot _)    ts = num 31 ∷ ts
  pattern′ (var x)    ts = num 32 ∷ num x ∷ ts
  pattern′ (lit l)    ts = num 33 ∷ literal l ts
  pattern′ (proj f)   ts = num 34 ∷ named f ∷ ts
  pattern′ (absurd _) ts = num 35 ∷ ts
  patterns []             ts = num 36 ∷ ts
  patterns (arg _ p ∷ ps) ts = num 37 ∷ pattern′ p (patterns ps ts)
  clauses []                        ts = num 40 ∷ ts
  clauses (clause _ ps t ∷ cs)      ts = num 41 ∷ patterns ps (term t (clauses cs ts))
  clauses (absurd-clause _ ps ∷ cs) ts = num 42 ∷ patterns ps (clauses cs ts)

------------------------------------------------------------------------
-- Tokens as one number

  -- A prime, 2^61 - 1, less one.
  modulus-1 : Nat
  modulus-1 = 2305843009213693950

  mix : Nat → Nat → Nat
  mix h n = mod-helper 0 modulus-1 (h * 1111111111111111111 + suc n) modulus-1

  name-code : Nat → Name → Nat
  name-code h f = go h (primStringToList (primShowQName f))
    where
    go : Nat → List _ → Nat
    go h []       = mix h 0
    go h (c ∷ cs) = go (mix h (suc (primCharToNat c))) cs

  -- The number so far, the functions so far in the order in which they were seen, and
  -- whether all parts were there.
  record State : Set where
    constructor state
    field
      hash : Nat
      seen : List Name
      whole : Bool

  -- Its place, and whether it is new.
  look-up : Name → List Name → Nat × Bool
  look-up f fs = go 0 fs
    where
    go : Nat → List Name → Nat × Bool
    go n []       = n , true
    go n (g ∷ gs) with f ==ⁿ g
    ... | true  = n , false
    ... | false = go (suc n) gs

  mixed : List Token → State → State
  mixed []              s           = s
  mixed (num n ∷ ts)    (state h fs w) = mixed ts (state (mix h n) fs w)
  mixed (named f ∷ ts)  (state h fs w) = mixed ts (state (name-code h f) fs w)
  mixed (unsolved ∷ ts) (state h fs _) = mixed ts (state h fs false)
  mixed (called f ∷ ts) (state h fs w) with look-up f fs
  ... | n , false = mixed ts (state (mix h n) fs w)
  ... | n , true  = mixed ts (state (mix h n) (fs ++ f ∷ []) w)

------------------------------------------------------------------------
-- From function to function

  infixl 1 _>>=_
  _>>=_ : {A B : Set} → TC A → (A → TC B) → TC B
  _>>=_ = bindTC

  defined : Name → Definition → State → TC State
  defined f (function cs)     (state h fs w) = returnTC (mixed (num 50 ∷ clauses cs []) (state h fs w))
  defined f (data-type _ _)   (state h fs w) = returnTC (state (name-code (mix h 51) f) fs w)
  defined f (record-type _ _) (state h fs w) = returnTC (state (name-code (mix h 52) f) fs w)
  defined f (data-cons _ _)   (state h fs w) = returnTC (state (name-code (mix h 53) f) fs w)
  defined f prim-fun          (state h fs w) = returnTC (state (name-code (mix h 54) f) fs w)
  defined f axiom             _            = typeError (strErr "No print can be taken, because the code of " ∷ nameErr f ∷ strErr " can't be seen." ∷ [])

  nth : Nat → List Name → Maybe Name
  nth _       []       = nothing
  nth zero    (f ∷ _)  = just f
  nth (suc n) (_ ∷ fs) = nth n fs

  finished : Bool → Nat → TC Nat
  finished true  h = returnTC h
  finished false _ = typeError (strErr "No print can be taken: a part of the program isn't solved yet. Write it out, or take the print in another module." ∷ [])

  -- The k-th function next.
  follow : (fuel k : Nat) → State → TC Nat
  follow zero       k s = typeError (strErr "No print can be taken: the program has too many functions." ∷ [])
  follow (suc fuel) k s@(state h fs whole) = by (nth k fs)
    where
    by : Maybe Name → TC Nat
    by nothing  = finished whole h
    by (just f) = getDefinition f >>= λ d → defined f d s >>= follow fuel (suc k)

  print-tactic : Term → TC ⊤
  print-tactic hole = inferType hole >>= reduce >>= λ goal → by goal
    where
    by : Term → TC ⊤
    by (def _ (_ ∷ _ ∷ arg _ f ∷ arg _ g ∷ [])) = follow 5000 0 (mixed (term f (term g [])) (state 1 [] true)) >>= normalise′ >>= λ n → unify hole (con (quote taken) (arg (arg-info visible (modality relevant quantity-ω)) (lit (nat n)) ∷ []))
      where
      normalise′ : Nat → TC Nat
      normalise′ n = quoteTC n >>= normalise >>= unquoteTC
    by _ = typeError (strErr "A print is only taken where a `Print` is wanted." ∷ [])

macro
  print-it : Term → TC ⊤
  print-it = print-tactic
