{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA22J, EXECUTABLE SUPPORT: the measured program, as a function from a request to what is
-- printed. It imports Agda.Builtin.Strict, so no module of the verified core may import it.
-- A request is `<engine><query><before><demand> <p> <n> <times>`, with the limit n:
--
--   engine  f  the search of the generated tree
--           r  CA20L's product with traces, and CA13I's replay of the third search from them
--           p  the product of this step
--           g  CA13A's stream of the generated tree
--           q  the product of this step as a stream
--   query   s  `sums p`      t  `tossed p`
--   before  n  nothing is decided            1  the first key of the first number is, as `false`
--           2  the first key of the second number, as `true`     3  the third number's, as `false`. Query s.
--   demand  s  status, number of answers, the sum of their first parts and of their second ones
--           l  the answers in order
--           1  the first answer only, added up      9  the first nine
--   times   how often it is done, each time for a caller with another decision on a key that no tree has
module CA22J.Program where

open import Kics.Base
open import Kics.Runtime
open import Asking using (number ; last ; _&_)
open import CA13A.Stream using (Stream ; yield ; done ; walk ; take ; front)
open import CA13I.Keys using (keys)
open import CA13I.Replay using (replay)
open import CA20L.Product using (pair-traces)
open import CA22J.Continue
open import CA22J.Flow using (flowing)
open import CA22J.Sums
open import Agda.Builtin.Char using (Char)
open import Agda.Builtin.Strict using (primForce)
open import Agda.Builtin.String using (String ; primStringToList ; primShowNat)

Found : Set
Found = Outcome (Nat × Nat)

-- How an engine hands its answers over
data Given : Set where
  at-once : Found → Given
  by-one  : Stream (Nat × Nat) → Given

-- Each engine makes its trees once and keeps them for all repetitions. The products are those that
-- CA22J.Sums proves right, with the trees taken out.
module Draws (p n : Nat) where

  Pieces : Set₁
  Pieces = {A : Set} → (Tree Nat → Tree Nat → (Nat × Nat → Tree (Nat × Nat)) → A) → A

  pieces-s pieces-t : Pieces
  pieces-s f = shareᴸ (first-tree p) λ t → shareᴸ (second-tree p) λ u → shareᴸ (third-tree p) λ r → f t u (below-sum r)
  pieces-t f = shareᴸ (first-tree p) λ t → shareᴸ (second-tree p) λ u → f t u toss

  replayed-pairs product product-by-one : (t u : Tree Nat) → (Nat × Nat → Tree (Nat × Nat)) → Decisions → Given
  replayed-pairs t u k δ = at-once (replay δ k (pair-traces n δ t u))
  product        t u k δ = at-once (continued (searching k) n δ t u)
  product-by-one t u k δ = by-one (flowing k n δ t u)

  -- They are the same by definition.
  same-products : (δ : Decisions) → (pieces-s product δ ≡ at-once (sums-product p n δ)) × (pieces-t product δ ≡ at-once (tossed-product p n δ))
                × (pieces-s product-by-one δ ≡ by-one (sums-flow p n δ)) × (pieces-t product-by-one δ ≡ by-one (tossed-flow p n δ))
  same-products δ = refl , refl , refl , refl

engine : Char → Char → (p n : Nat) → Maybe (Decisions → Given)
engine 'f' 's' p n = just (shareᴸ (sums-tree p) λ w δ → at-once (search n δ w))
engine 'g' 's' p n = just (shareᴸ (sums-tree p) λ w δ → by-one (walk n δ w exhausted done))
engine 'r' 's' p n = just (pieces-s replayed-pairs) where open Draws p n
engine 'p' 's' p n = just (pieces-s product) where open Draws p n
engine 'q' 's' p n = just (pieces-s product-by-one) where open Draws p n
engine 'f' 't' p n = just (shareᴸ (tossed-tree p) λ w δ → at-once (search n δ w))
engine 'g' 't' p n = just (shareᴸ (tossed-tree p) λ w δ → by-one (walk n δ w exhausted done))
engine 'r' 't' p n = just (pieces-t replayed-pairs) where open Draws p n
engine 'p' 't' p n = just (pieces-t product) where open Draws p n
engine 'q' 't' p n = just (pieces-t product-by-one) where open Draws p n
engine _   _   p n = nothing

------------------------------------------------------------------------
-- What is asked of the result, the same for every engine

record Sums : Set where
  constructor sums-of
  field
    whole-so-far : Status
    many first second : Nat

add-up : Given → Sums → Sums
add-up o (sums-of z a b c) = from o
  where
  one : Nat × Nat → (Nat → Nat → Nat → Sums) → (a b c : Nat) → Sums
  one (x , y) then a b c = primForce (suc a) λ a → primForce (b + x) λ b → primForce (c + y) λ c → then a b c
  all : List (Nat × Nat) → Status → (a b c : Nat) → Sums
  all []       s a b c = sums-of (both z s) a b c
  all (v ∷ vs) s       = one v (all vs s)
  each : Stream (Nat × Nat) → (a b c : Nat) → Sums
  each (yield v s)       = one v (each s)
  each (done s)    a b c = sums-of (both z s) a b c
  from : Given → Sums
  from (at-once (outcome vs s)) = all vs s a b c
  from (by-one s)               = each s a b c

-- The first `j` answers. Neither the others nor the status are looked at.
first-few : Nat → Given → Given
first-few j (at-once o) = at-once (outcome (few j (answers o)) exhausted)
  where
  few : Nat → List (Nat × Nat) → List (Nat × Nat)
  few zero    xs       = []
  few (suc j) []       = []
  few (suc j) (x ∷ xs) = x ∷ few j xs
first-few j (by-one s)  = at-once (outcome (front (take j s)) exhausted)

how : Status → String
how exhausted = "exhausted"
how cut       = "cut"

shown : Sums → String
shown (sums-of z a b c) = primForce a λ a → how z & " " & primShowNat a & " " & primShowNat b & " " & primShowNat c & "\n"

listed : Given → String
listed (by-one s) = go s
  where
  go : Stream (Nat × Nat) → String
  go (yield (x , y) s) = primShowNat x & "," & primShowNat y & " " & go s
  go (done p)          = how p & "\n"
listed (at-once (outcome xs s)) = go xs
  where
  go : List (Nat × Nat) → String
  go []             = how s & "\n"
  go ((x , y) ∷ xs) = primShowNat x & "," & primShowNat y & " " & go xs

------------------------------------------------------------------------
-- Requests

-- Every key of the trees begins with `false`. These don't.
marks : Nat → ID
marks zero    = true ∷ []
marks (suc j) = true ∷ marks j

times : Nat → (Decisions → Given) → Decisions → Sums → Sums
times zero    f δ s = s
times (suc j) f δ s = primForce (add-up (f ((marks j , true) ∷ δ)) s) (times j f δ)

lists : Nat → (Decisions → String) → Decisions → String
lists zero    f δ = ""
lists (suc j) f δ = f ((marks j , true) ∷ δ) & lists j f δ

top : Bool → List ID → Decisions
top b []      = []
top b (i ∷ _) = (i , b) ∷ []

before : Char → Nat → Maybe Decisions
before 'n' p = just []
before '1' p = just (top false (keys (first-tree p)))
before '2' p = just (top true (keys (second-tree p)))
before '3' p = just ((left (left (left (right (right (right (right [])))))) , false) ∷ [])
before _   p = nothing

refusal : String
refusal = "not a request\n"

answer : Char → Char → Char → Char → (p n j : Nat) → String
answer e q b d p n j = go (engine e q p n) (before b p) d
  where
  go : Maybe (Decisions → Given) → Maybe Decisions → Char → String
  go (just f) (just δ) 's' = shown (times j f δ (sums-of exhausted 0 0 0))
  go (just f) (just δ) '1' = shown (times j (λ ε → first-few 1 (f ε)) δ (sums-of exhausted 0 0 0))
  go (just f) (just δ) '9' = shown (times j (λ ε → first-few 9 (f ε)) δ (sums-of exhausted 0 0 0))
  go (just f) (just δ) 'l' = lists j (λ ε → listed (f ε)) δ
  go _        _        _   = refusal

program : String → String
program input = read (primStringToList input)
  where
  three : List Char → Maybe (Nat × (Nat × Nat))
  three cs with number cs
  ... | just (p , ' ' ∷ ds) = second (number ds)
    where
    third-one : Nat → Maybe Nat → Maybe (Nat × (Nat × Nat))
    third-one n (just j) = just (p , (n , j))
    third-one n nothing  = nothing
    second : Maybe (Nat × List Char) → Maybe (Nat × (Nat × Nat))
    second (just (n , ' ' ∷ es)) = third-one n (last es)
    second _                     = nothing
  ... | _ = nothing
  read : List Char → String
  read (e ∷ q ∷ b ∷ d ∷ ' ' ∷ cs) with three cs
  ... | just (p , (n , j)) = answer e q b d p n j
  ... | nothing            = refusal
  read _ = refusal
