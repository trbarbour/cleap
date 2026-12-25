{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA17D, EXECUTABLE SUPPORT: the measured program, as a function from a request to
-- what is printed. It imports Agda.Builtin.Strict, so no module of the verified core may
-- import it. A request is `<engine><member><demand> <p> <m> <h> <n> <k> <q>`:
--
--   engine  l CA14G's `Keep`, with lists   c CA17D's, with compressed stores
--   member  t `triangle p`   u `upTo p`   c a number up to p, drawn after h calls (generated)
--           a, b, d `broom m` with p keys: `close`, `wide`, and `deep h` (written by hand)
--           s `hidden p m`, CA14G's: one answer of price p beside failing trees of height m
--           (parameters that a member doesn't have are ignored)
--   demand  v asks for k answers at a time, each time within q transitions, until nothing
--             is left: status, how many answers, their sum
--           1 asks for one answer in this way until it is there
--           t what each request returns, and then how many subtrees are pending and wait
--           k transitions, the most that is pending, the most that waits, and the most that
--             the stores of both hold: bindings for l, nodes for c, item by item (k = q = 1)
--   n       the first limit; each later one is higher by one
--
-- Both engines run through the same loops, with the same operation `ask`. No proof is imported.
module CA17D.Program where

open import Kics.Base
open import Kics.Runtime
open import Meaning.Demand using (Ty; nat; Val)
open import Asking using (number; last; showValue; _&_)
import CA10F.Workload as W
open import CA10F.Program using (totals; showStatus)
open import CA11C.Compressed using (Trie; leaf; node)
open import CA11C.Deep using (calls-tree)
open import CA11F.Machine as F using (length)
open import CA13B.Machine as T using ()
open import CA14G.Machine as L using (module Keep)
open import CA14G.Workloads using (hidden)
open import CA17D.Machine as C using ()
open import CA17D.Workloads
open import Agda.Builtin.Char using (Char)
open import Agda.Builtin.Nat using (_<_)
open import Agda.Builtin.Strict using (primForce)
open import Agda.Builtin.String using (String; primStringToList; primShowNat)

record Work : Set where
  constructor work
  field
    ty   : Ty
    tree : Nat → Nat → Nat → Tree (Val ty)

works : Char → Maybe Work
works 't' = just (work _ λ p _ _ → W.tree W.full p)
works 'u' = just (work _ λ p _ _ → W.tree W.chain p)
works 'c' = just (work nat λ p _ h → calls-tree p h)
works 'a' = just (work nat λ p m _ → broom m (close p))
works 'b' = just (work nat λ p m _ → broom m (wide p))
works 'd' = just (work nat λ p m h → broom m (deep h p))
works 's' = just (work nat λ p m _ → hidden p m [])
works _   = nothing

------------------------------------------------------------------------
-- What the loops need of a search. They call it once for each request

record Engine (A : Set) : Set₁ where
  field
    Search  : Set
    opening : Nat → Tree A → Search
    ask     : Nat → Nat → Search → Search
    collect : Search → List A × Search
    ended   : Search → Bool
    pending waiting kept : Search → Nat

unit : Nat → Nat
unit g = g

nodes : Trie Bool → Nat
nodes leaf           = 0
nodes (node _ _ l r) = suc (nodes l + nodes r)

lists : {A : Set} → Engine A
lists {A} = record
  { Search = Keep.Search A ; opening = λ n x → Keep.search′ 0 (Keep.start n [] x) ; ask = Keep.ask unit
  ; collect = λ { (Keep.search′ g (Keep.state vs k ws)) → F.onto vs [] , Keep.search′ g (Keep.state [] k ws) }
  ; ended = λ { (Keep.search′ _ (Keep.state _ [] [])) → true ; _ → false }
  ; pending = λ s → length (Keep.now (Keep.now′ s)) ; waiting = λ s → length (Keep.later (Keep.now′ s))
  ; kept = λ s → items (Keep.now (Keep.now′ s)) + waits (Keep.later (Keep.now′ s)) }
  where
  items : List (F.Item A) → Nat
  items []                 = 0
  items (F.item _ δ _ ∷ k) = length δ + items k
  waits : List (L.Waiting A) → Nat
  waits []                     = 0
  waits (L.waits δ _ _ _ ∷ ws) = length δ + waits ws

compressed : {A : Set} → Engine A
compressed {A} = record
  { Search = C.Search A ; opening = λ n x → C.search′ 0 (C.start n leaf x) ; ask = C.ask unit
  ; collect = λ { (C.search′ g (C.state vs k ws)) → F.onto vs [] , C.search′ g (C.state [] k ws) }
  ; ended = λ { (C.search′ _ (C.state _ [] [])) → true ; _ → false }
  ; pending = λ s → length (C.now (C.now′ s)) ; waiting = λ s → length (C.later (C.now′ s))
  ; kept = λ s → items (C.now (C.now′ s)) + waits (C.later (C.now′ s)) }
  where
  items : List (T.Item A) → Nat
  items []                 = 0
  items (T.item _ t _ ∷ k) = nodes t + items k
  waits : List (C.Waiting A) → Nat
  waits []                     = 0
  waits (C.waits t _ _ _ ∷ ws) = nodes t + waits ws

engines : Char → Maybe ({A : Set} → Engine A)
engines 'l' = just lists
engines 'c' = just compressed
engines _   = nothing

------------------------------------------------------------------------
-- The loops. Their bound is larger than the number of requests in any run here

many : Nat
many = 1000000000000

larger : Nat → Nat → Nat
larger a b with a < b
... | true  = b
... | false = a

module Loops (τ : Ty) (e : Engine (Val τ)) (k q : Nat) where
  open Engine e

  values : Nat → Search → Nat → Nat → String
  values zero    s count sum = "too many requests\n"
  values (suc b) s count sum with collect (ask k q s)
  ... | vs , r with totals τ vs count sum | ended r
  ...   | count′ , sum′ | true  = "exhausted " & primShowNat count′ & " " & primShowNat sum′ & "\n"
  ...   | count′ , sum′ | false = values b r count′ sum′

  first : Nat → Search → String
  first zero    s = "too many requests\n"
  first (suc b) s with collect (ask 1 q s)
  ... | v ∷ _ , r = showValue τ v & "\n"
  ... | []    , r with ended r
  ...   | true  = "none\n"
  ...   | false = first b r

  trace : Nat → Search → String
  trace zero    s = "too many requests\n"
  trace (suc b) s with collect (ask k q s)
  ... | vs , r = all vs & primShowNat (pending r) & " " & primShowNat (waiting r) & more (ended r)
    where
    all : List (Val τ) → String
    all []       = "| "
    all (v ∷ vs) = showValue τ v & " " & all vs
    more : Bool → String
    more true  = "\n"
    more false = "; " & trace b r

  counting : Nat → Search → (done p w h : Nat) → String
  counting zero    s done p w h = "too many requests\n"
  counting (suc b) s done p w h with collect (ask k q s)
  ... | _ , r = primForce (suc done) λ done′ → primForce (larger p (pending r)) λ p′ → primForce (larger w (waiting r)) λ w′ → primForce (larger h (kept r)) λ h′ →
                go (ended r) done′ p′ w′ h′
    where
    go : Bool → (done p w h : Nat) → String
    go true  done p w h = primShowNat done & " " & primShowNat p & " " & primShowNat w & " " & primShowNat h & "\n"
    go false done p w h = counting b r done p w h

  perform : Char → Search → String
  perform 'v' s = values many s 0 0
  perform '1' s = first many s
  perform 't' s = trace many s
  perform 'k' s = counting many s 0 0 0 0
  perform _   s = "not a request\n"

numbers : Nat → List Char → Maybe (List Nat)
numbers zero    cs with last cs
... | just n  = just (n ∷ [])
... | nothing = nothing
numbers (suc m) cs with number cs
... | just (n , ' ' ∷ ds) = more (numbers m ds)
  where
  more : Maybe (List Nat) → Maybe (List Nat)
  more (just ns) = just (n ∷ ns)
  more nothing   = nothing
... | _ = nothing

program : String → String
program input = read (primStringToList input)
  where
  -- Requests for no answer or without a transition would never end.
  go : Char → Char → Char → Maybe (List Nat) → String
  go e w d (just (p ∷ m ∷ h ∷ n ∷ suc k ∷ suc q ∷ [])) with engines e | works w
  ... | just by | just (work τ t) = Loops.perform τ by (suc k) (suc q) d (Engine.opening {Val τ} by n (t p m h))
  ... | _       | _               = "not a request\n"
  go _ _ _ _ = "not a request\n"

  read : List Char → String
  read (e ∷ w ∷ d ∷ ' ' ∷ cs) = go e w d (numbers 5 cs)
  read _                      = "not a request\n"
