{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA13A, the measured program (executable support): from a request to the pieces of text that the driver
-- prints one after another. The driver demands a piece only when the one before it is out, which fixes the order of
-- the demands. A request is `<engine> <demand> <k> <tree> <n> <fuel>`:
--
--   engine  s the strict reference   r the runtime's search   p CA10C's search with a `join` that waits
--           a the appended stream    w the walked stream
--   demand  f the first k answers
--           c the checksum of all answers, then the status
--           n the checksum of all answers; nobody asks for the status
--           s the status alone
--           b the status, then the checksum, of one and the same outcome or stream
--           t the status by the search `p`, then the checksum by this engine: two searches
--   tree    F E l L C r b  the shapes full, empty, late, cut-left, cuts, right-chain, left-chain of CA13A.Trees
--           t u            CA10F's generated `triangle` and `upTo`
--
-- Agda.Builtin.Strict is used for the running checksum alone, the same way for lists and for streams. The searches
-- and the streams don't use it.
module CA13A.Demands where

open import Kics.Base
open import Kics.Bag using (trans)
open import Kics.Runtime
open import CA10C.Postponed using (postponed)
open import Meaning.Demand using (Ty; nat; _⊗_; Val)
open import Asking using (number; last; showValue; _&_)
open import Agda.Builtin.Char using (Char)
open import Agda.Builtin.Nat using (_*_; mod-helper)
open import Agda.Builtin.Strict using (primForce; primForceLemma)
open import Agda.Builtin.String using (String; primStringToList; primShowNat; primStringEquality)
import CA10F.Workload as W
open import CA13A.Strict using (strict)
open import CA13A.Stream hiding (more)
open import CA13A.Trees

------------------------------------------------------------------------
-- Folds that finish each step before the next answer is asked for

fold! : {A B : Set} → (B → A → B) → B → Stream A → B × Status
fold! f b (yield v s) = primForce (f b v) λ b′ → fold! f b′ s
fold! f b (done p)    = b , p

foldl! : {A B : Set} → (B → A → B) → B → List A → B
foldl! f b []       = b
foldl! f b (v ∷ vs) = primForce (f b v) λ b′ → foldl! f b′ vs

-- The value is that of the core's `fold`. This says nothing about what is evaluated when.
fold!-same : {A B : Set} (f : B → A → B) (b : B) (s : Stream A) → fold! f b s ≡ fold f b s
fold!-same f b (yield v s) = trans (primForceLemma (f b v) _) (fold!-same f (f b v) s)
fold!-same f b (done p)    = refl

-- One number that depends on every number of every answer, and on their order.
mix : (τ : Ty) → Nat → Val τ → Nat
mix nat     h n       = mod-helper 0 1000002 (h * 31 + n + 1) 1000002
mix (σ ⊗ τ) h (a , b) = mix τ (mix σ h a) b

------------------------------------------------------------------------
-- Demands

data Engine : Set where
  reference runtime waiting appending walking : Engine

data Demand : Set where
  first-few sum-status sum-only status-only status-sum apart-sum : Demand

ended-as : Status → String
ended-as exhausted = "exhausted"
ended-as cut       = "cut"

each : (τ : Ty) → List (Val τ) → List String
each τ []       = "." ∷ []
each τ (v ∷ vs) = showValue τ v ∷ " " ∷ each τ vs

firsts : {A : Set} → Nat → List A → List A
firsts zero    xs       = []
firsts (suc k) []       = []
firsts (suc k) (x ∷ xs) = x ∷ firsts k xs

summary : Nat × Status → List String
summary (h , p) = primShowNat h ∷ " " ∷ ended-as p ∷ []

module _ (τ : Ty) where
  sumᵒ : Outcome (Val τ) → Nat
  sumᵒ o = foldl! (mix τ) 0 (answers o)

  sumˢ : Stream (Val τ) → Nat × Status
  sumˢ = fold! (mix τ) 0

  from-outcome : Demand → Nat → Status → Outcome (Val τ) → List String
  from-outcome first-few   k p o = each τ (firsts k (answers o))
  from-outcome sum-status  k p o = summary (sumᵒ o , status o)
  from-outcome sum-only    k p o = primShowNat (sumᵒ o) ∷ []
  from-outcome status-only k p o = ended-as (status o) ∷ []
  from-outcome status-sum  k p o = ended-as (status o) ∷ " " ∷ primShowNat (sumᵒ o) ∷ []
  from-outcome apart-sum   k p o = ended-as p ∷ " " ∷ primShowNat (sumᵒ o) ∷ []

  from-stream : Demand → Nat → Status → Stream (Val τ) → List String
  from-stream first-few   k p s = each τ (Taken.front (take k s))
  from-stream sum-status  k p s = summary (sumˢ s)
  from-stream sum-only    k p s = primShowNat (fst (sumˢ s)) ∷ []
  from-stream status-only k p s = ended-as (final s) ∷ []
  from-stream status-sum  k p s = ended-as (final s) ∷ " " ∷ primShowNat (fst (sumˢ s)) ∷ []
  from-stream apart-sum   k p s = ended-as p ∷ " " ∷ primShowNat (fst (sumˢ s)) ∷ []

  pieces : Engine → Demand → Nat → Nat → Tree (Val τ) → List String
  pieces reference d k n t = from-outcome d k (status (postponed n [] t)) (strict n [] t)
  pieces runtime   d k n t = from-outcome d k (status (postponed n [] t)) (search n [] t)
  pieces waiting   d k n t = from-outcome d k (status (postponed n [] t)) (postponed n [] t)
  pieces appending d k n t = from-stream  d k (status (postponed n [] t)) (appended n [] t)
  pieces walking   d k n t = from-stream  d k (status (postponed n [] t)) (stream n t)

------------------------------------------------------------------------
-- A tree that says when a part of it is entered. `mark` comes from the driver. A part is named by the way to it, or
-- not at all, and then the marks only count.

Mark : Set₁
Mark = {B : Set} → String → B → B

data Naming : Set where
  by-path counted unnamed : Naming

module _ (mark : Mark) where
  watched : {A : Set} → Bool → String → Tree A → Tree A
  opened  : {A : Set} → Bool → String → Tree A → Tree A
  watched w s t = mark ("/" & s) (opened w s t)
  opened w     s (ret v)        = ret v
  opened w     s fail           = fail
  opened true  s (choice i l r) = choice i (watched true (s & "L") l) (watched true (s & "R") r)
  opened false s (choice i l r) = choice i (watched false s l) (watched false s r)

  seen : {A : Set} → Naming → Tree A → Tree A
  seen by-path t = watched true "" t
  seen counted t = watched false "" t
  seen unnamed t = t

------------------------------------------------------------------------
-- Requests

record Work : Set where
  constructor work
  field
    ty   : Ty
    tree : Tree (Val ty)

tree-of : Char → Nat → Maybe Work
tree-of 'F' n = just (work nat (grow full n))
tree-of 'E' n = just (work nat (grow empty n))
tree-of 'l' n = just (work nat (grow late n))
tree-of 'L' n = just (work nat (grow cut-left n))
tree-of 'C' n = just (work nat (grow cuts n))
tree-of 'r' n = just (work nat (grow right-chain n))
tree-of 'b' n = just (work nat (grow left-chain n))
tree-of 't' n = just (work _ (W.tree W.full n))
tree-of 'u' n = just (work _ (W.tree W.chain n))
tree-of _   _ = nothing

engine-of : Char → Maybe Engine
engine-of 's' = just reference
engine-of 'r' = just runtime
engine-of 'p' = just waiting
engine-of 'a' = just appending
engine-of 'w' = just walking
engine-of _   = nothing

demand-of : Char → Maybe Demand
demand-of 'f' = just first-few
demand-of 'c' = just sum-status
demand-of 'n' = just sum-only
demand-of 's' = just status-only
demand-of 'b' = just status-sum
demand-of 't' = just apart-sum
demand-of _   = nothing

refusal : List String
refusal = "not a request" ∷ []

program : Mark → Naming → String → List String
program mark w input = read (primStringToList input)
  where
  with-fuel : Engine → Demand → Nat → Maybe Work → Maybe Nat → List String
  with-fuel e d k (just (work τ t)) (just fuel) = pieces τ e d k fuel (seen mark w t)
  with-fuel e d k _                 _           = refusal
  with-tree : Engine → Demand → Nat → Char → Maybe (Nat × List Char) → List String
  with-tree e d k c (just (n , ' ' ∷ cs)) = with-fuel e d k (tree-of c n) (last cs)
  with-tree e d k c _                     = refusal
  with-count : Maybe Engine → Maybe Demand → Maybe (Nat × List Char) → List String
  with-count (just e) (just d) (just (k , ' ' ∷ c ∷ ' ' ∷ cs)) = with-tree e d k c (number cs)
  with-count _ _ _ = refusal
  read : List Char → List String
  read (e ∷ ' ' ∷ d ∷ ' ' ∷ cs) = with-count (engine-of e) (demand-of d) (number cs)
  read _                        = refusal

------------------------------------------------------------------------
-- The text is known here, with a mark that does nothing.

private
  silent : Mark
  silent _ b = b

  all-text : List String → String
  all-text []       = ""
  all-text (x ∷ xs) = x & all-text xs

_ : all-text (program silent by-path "w f 9 L 1 2") ≡ "2 3 ."
_ = refl
_ : all-text (program silent unnamed "a c 0 t 1 1") ≡ all-text (program silent unnamed "s c 0 t 1 1")
_ = refl
_ : all-text (program silent unnamed "w b 0 u 2 1") ≡ "cut 3"
_ = refl
