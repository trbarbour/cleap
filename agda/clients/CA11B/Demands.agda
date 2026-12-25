{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA11B, the measured program: from a request to the pieces of text that the
-- driver prints one after another. The driver demands a piece only when the one before
-- it is out. That is what fixes the order of the demands, whatever GHC does within one.
-- A request is `<store><join> <demand> <k> <tree> <n> <fuel>`:
--
--   store   l the list   t the trie     join  s strict (CA11B.Strict)   w waiting   r the runtime's of today
--   demand  s the status alone
--           f the first k answers (`f 1`: the head alone)
--           v every number, then the status
--           p the status, then every answer
--           a every answer, then the status
--           m the model of the work: for the status, for the first k, for all (the join isn't used)
--   tree    F E e l L R  the shapes full, empty, early, late, cut-left, cut-right of CA11B.Trees
--           t u          CA10F's generated `triangle` and `upTo`
--
-- No proof is imported.
module CA11B.Demands where

open import Kics.Base
open import Kics.Runtime
open import Meaning.Demand using (Ty; nat; _⊗_; Val)
open import Asking using (number; last; showValue; _&_)
open import Agda.Builtin.Char using (Char)
open import Agda.Builtin.Nat using (_*_; mod-helper)
open import Agda.Builtin.String using (String; primStringToList; primShowNat; primStringEquality)
import CA10F.Workload as W
open import CA11B.Engines
open import CA11B.Trees
open import CA11B.Work using (whole; for-status; for-first)

data Demand : Set where
  status-only first-few values-status status-render render-status model : Demand

ended : Status → String
ended exhausted = "exhausted"
ended cut       = "cut"

-- One number that depends on every number of every answer, and on their order. The next
-- sum is what the function returns in the end, so GHC keeps no sum waiting.
next : Nat → Nat → Nat
next h v = mod-helper 0 1000002 (h * 31 + v + 1) 1000002

mix : (τ : Ty) → Nat → Val τ → Nat
mix nat     h n       = next h n
mix (σ ⊗ τ) h (a , b) = mix τ (mix σ h a) b

digest : (τ : Ty) → Nat → List (Val τ) → Nat
digest τ h []       = h
digest τ h (v ∷ vs) = digest τ (mix τ h v) vs

each : (τ : Ty) → List (Val τ) → List String → List String
each τ []       end = end
each τ (v ∷ vs) end = showValue τ v ∷ " " ∷ each τ vs end

take : {A : Set} → Nat → List A → List A
take zero    xs       = []
take (suc k) []       = []
take (suc k) (x ∷ xs) = x ∷ take k xs

pieces : (τ : Ty) → Demand → Nat → Outcome (Val τ) → List String
pieces τ status-only   k o = ended (status o) ∷ []
pieces τ first-few     k o = each τ (take k (answers o)) ("." ∷ [])
pieces τ values-status k o = primShowNat (digest τ 0 (answers o)) ∷ " " ∷ ended (status o) ∷ []
pieces τ status-render k o = ended (status o) ∷ " " ∷ each τ (answers o) ("." ∷ [])
pieces τ render-status k o = each τ (answers o) (ended (status o) ∷ [])
pieces τ model         k o = []

------------------------------------------------------------------------
-- A tree that says when a part of it is entered, and when an answer is computed. `mark`
-- comes from the driver. Here it can be any function of its type.

Mark : Set₁
Mark = {B : Set} → String → B → B

-- A part is named by the way to it, or by the first step of the way alone.
data Naming : Set where
  by-path by-side unnamed : Naming

step : Naming → String → String → String
step by-path s d = s & d
step _       s d with primStringEquality s ""
... | true  = d
... | false = s

module _ (mark : Mark) where
  watched : {A : Set} → Naming → String → Tree A → Tree A
  opened  : {A : Set} → Naming → String → Tree A → Tree A
  watched w s t = mark ("/" & s) (opened w s t)
  opened w s (ret v)        = ret (mark ("=" & s) v)
  opened w s fail           = fail
  opened w s (choice i l r) = choice i (watched w (step w s "L") l) (watched w (step w s "R") r)

  seen : {A : Set} → Naming → Tree A → Tree A
  seen unnamed t = t
  seen w       t = watched w "" t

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
tree-of 'e' n = just (work nat (grow early n))
tree-of 'l' n = just (work nat (grow late n))
tree-of 'L' n = just (work nat (grow cut-left n))
tree-of 'R' n = just (work nat (grow cut-right n))
tree-of 't' n = just (work _ (W.tree W.full n))
tree-of 'u' n = just (work _ (W.tree W.chain n))
tree-of _   _ = nothing

store-of : Char → Maybe Store
store-of 'l' = just list
store-of 't' = just trie
store-of _   = nothing

join-of : Char → Maybe Join
join-of 's' = just strictJoin
join-of 'w' = just waitingJoin
join-of 'r' = just currentJoin
join-of _   = nothing

demand-of : Char → Maybe Demand
demand-of 's' = just status-only
demand-of 'f' = just first-few
demand-of 'v' = just values-status
demand-of 'p' = just status-render
demand-of 'a' = just render-status
demand-of 'm' = just model
demand-of _   = nothing

refusal : List String
refusal = "not a request" ∷ []

modelled : {A : Set} → Nat → Tree A → Nat → List String
modelled k t fuel = primShowNat (for-status fuel [] t) ∷ " " ∷ primShowNat (for-first k fuel [] t) ∷ " " ∷ primShowNat (whole fuel [] t) ∷ []

perform : Mark → Naming → Store → Join → Demand → Nat → Work → Nat → List String
perform mark w s j model k (work τ t) fuel = modelled k t fuel
perform mark w s j d     k (work τ t) fuel = pieces τ d k (searchWith s j fuel (seen mark w t))

program : Mark → Naming → String → List String
program mark w input = read (primStringToList input)
  where
  with-fuel : Store → Join → Demand → Nat → Maybe Work → Maybe Nat → List String
  with-fuel s j d k (just t) (just fuel) = perform mark w s j d k t fuel
  with-fuel s j d k _        _           = refusal
  with-tree : Store → Join → Demand → Nat → Char → Maybe (Nat × List Char) → List String
  with-tree s j d k c (just (n , ' ' ∷ cs)) = with-fuel s j d k (tree-of c n) (last cs)
  with-tree s j d k c _                     = refusal
  with-count : Maybe Store → Maybe Join → Maybe Demand → Maybe (Nat × List Char) → List String
  with-count (just s) (just j) (just d) (just (k , ' ' ∷ c ∷ ' ' ∷ cs)) = with-tree s j d k c (number cs)
  with-count _ _ _ _ = refusal
  read : List Char → List String
  read (s ∷ j ∷ ' ' ∷ d ∷ ' ' ∷ cs) = with-count (store-of s) (join-of j) (demand-of d) (number cs)
  read _                            = refusal

------------------------------------------------------------------------
-- The text is known here, with a mark that does nothing.

private
  silent : Mark
  silent _ b = b

  all-text : List String → String
  all-text []       = ""
  all-text (x ∷ xs) = x & all-text xs

_ : all-text (program silent by-path "ls p 0 L 1 2") ≡ "cut 2 3 ."
_ = refl
_ : all-text (program silent unnamed "tw a 0 R 1 2") ≡ "2 3 cut"
_ = refl
_ : all-text (program silent unnamed "lw f 3 F 1 2") ≡ "0 1 2 ."
_ = refl
_ : all-text (program silent unnamed "tr s 0 t 1 2") ≡ "exhausted"
_ = refl
_ : all-text (program silent unnamed "tr p 0 t 1 2") ≡ "exhausted (1,1) (1,0) (0,0) ."
_ = refl
-- The model on `cut-left 1`: three nodes for the status, which are the root, one choice
-- and the choice that is cut. A first answer costs those, the node that fails, and two more.
_ : all-text (program silent unnamed "ls m 1 L 1 2") ≡ "3 6 7"
_ = refl
