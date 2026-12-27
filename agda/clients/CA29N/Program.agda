{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA29N, EXECUTABLE SUPPORT: CA28M's measured program with one engine more, `k`, this step's
-- client. The requests are the same, and so are the trees and all other engines. It imports
-- Agda.Builtin.Strict through CA28M's program, so no module of the verified core may import it.
module CA29N.Program where

open import Kics.Base
open import Kics.Runtime
open import Asking using (number ; last ; _&_)
open import CA13A.Stream using (Stream ; yield ; done)
open import CA13I.Replay using (Trace)
open import CA20L.Product using (pair)
open import CA23R.Routes using (going-on ; tracing)
open import CA23R.Serve using (Going)
open import CA28M.Client using (Event ; gives ; spent ; Purchase ; the-keys ; a-record ; nothing-more ; results)
open import CA28M.Program using (Answers ; trees ; continuations ; selected ; sums-of ; first-few ; shown ; listed ; with-states ; times ; lists ; before ; refusal)
import CA28M.Program as Before
open import CA29N.Kept using (module Keeping)
open import Agda.Builtin.Char using (Char)
open import Agda.Builtin.String using (String ; primStringToList ; primShowNat)

clients : {C : Set} → Char → Going Nat Nat C → (t u : Tree Nat) → (n w : Nat) → Maybe (Decisions → Stream C)
clients 'k' go t u n w = just λ δ → results (Keeping.asked-once go w n δ t u)
clients e   go t u n w = Before.clients e go t u n w

engine : Char → (t u : Tree Nat) → (Nat × Nat → Tree (Nat × Nat)) → (n w : Nat) → Maybe (Decisions → Answers)
engine 'k' t u k n w = clients 'k' (going-on k) t u n w
engine e   t u k n w = Before.engine e t u k n w

payments : Char → (t u : Tree Nat) → (Nat × Nat → Tree (Nat × Nat)) → (n w : Nat) → Maybe (Decisions → String)
payments 'k' t u k n w = just λ δ → written (Keeping.asked-once (going-on k) w n δ t u)
  where
  name : Purchase → String
  name the-keys     = "k"
  name a-record     = "r"
  name nothing-more = "x"
  written : Stream (Event (Nat × Nat)) → String
  written (yield (gives _) s)   = written s
  written (yield (spent x c) s) = name x & primShowNat c & " " & written s
  written (done p)              = "\n"
payments e   t u k n w = Before.payments e t u k n w

answers-to : Char → Tree Nat × Tree Nat → Char → Char → Char → (n j w r : Nat) → String
answers-to e (t , u) m b d n j w r = by d (before b t)
  where
  go : Char → Maybe (Decisions → Answers) → Decisions → String
  go 's' (just f) δ = shown (times r f δ (sums-of exhausted 0 0 0))
  go '1' (just f) δ = shown (times r (λ ε → first-few 1 (f ε)) δ (sums-of exhausted 0 0 0))
  go 'l' (just f) δ = lists r (λ ε → listed (f ε)) δ
  go _   _        δ = refusal
  states : Maybe (Decisions → Stream (Trace (Nat × Nat))) → Decisions → String
  states (just f) δ = lists r (λ ε → with-states (f ε)) δ
  states nothing  δ = refusal
  paid : Maybe (Decisions → String) → Decisions → String
  paid (just f) δ = lists r f δ
  paid nothing  δ = refusal
  from : Maybe (Nat × Nat → Tree (Nat × Nat)) → Decisions → String
  from (just k) δ = by d
    where
    by : Char → String
    by 'e' = paid (payments e t u (selected j k) n w) δ
    by d   = go d (engine e t u (selected j k) n w) δ
  from nothing  δ = refusal
  by : Char → Maybe Decisions → String
  by _   nothing  = refusal
  by 't' (just δ) = states (clients e tracing t u n w) δ
  by _   (just δ) = from (continuations m (pair t u)) δ

program : String → String
program input = read (primStringToList input)
  where
  numbers : Nat → List Char → Maybe (List Nat)
  numbers zero    cs = one-more (last cs)
    where
    one-more : Maybe Nat → Maybe (List Nat)
    one-more (just n) = just (n ∷ [])
    one-more nothing  = nothing
  numbers (suc k) cs = one-of (number cs)
    where
    put : Nat → Maybe (List Nat) → Maybe (List Nat)
    put n (just ns) = just (n ∷ ns)
    put n nothing   = nothing
    one-of : Maybe (Nat × List Char) → Maybe (List Nat)
    one-of (just (n , ' ' ∷ ds)) = put n (numbers k ds)
    one-of _                     = nothing
  serve : (e q m b d : Char) → Maybe (List Nat) → String
  serve e q m b d (just (p ∷ n ∷ j ∷ w ∷ r ∷ [])) = with-trees (trees q p)
    where
    with-trees : Maybe (Tree Nat × Tree Nat) → String
    with-trees (just t) = answers-to e t m b d n j w r
    with-trees nothing  = refusal
  serve e q m b d _                           = refusal
  read : List Char → String
  read (e ∷ q ∷ m ∷ b ∷ d ∷ ' ' ∷ cs) = serve e q m b d (numbers 4 cs)
  read _                              = refusal
