{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA16A, the measured program (executable support). A request is `<store><join><tree><demand> <n> <fuel>`:
--
--   store   l the list   t the plain trie   c compressed paths
--   join    s strict     w waiting          a none: the answers as a stream (CA11J.Streams)
--   tree    k `climb n`, generated, with its recursive call on the left
--           b the same tree with short names, by hand (CA13A.Trees.leftward)
--           u `upTo n`   t `triangle n`, both generated
--   demand  c the checksum of all answers, then the status     f the first answer
--
-- The demands and their order are CA13A.Demands', which uses Agda.Builtin.Strict for the running checksum alone.
module CA16A.Demands where

open import Kics.Base
open import Kics.Runtime
open import Meaning.Demand using (nat; Val)
open import Asking using (number; last)
open import Agda.Builtin.Char using (Char)
open import Agda.Builtin.String using (String; primStringToList)
open import CA11J.Engines
open import CA11J.Streams using (stream-by)
open import CA13A.Demands using (Work; work; Demand; sum-status; first-few; from-outcome; from-stream; tree-of; refusal)
open import CA16A.Programs using (climbing)

data Way : Set where
  by-join   : Join → Way
  streaming : Way

store-of : Char → Maybe Store
store-of 'l' = just list
store-of 't' = just trie
store-of 'c' = just compressed
store-of _   = nothing

way-of : Char → Maybe Way
way-of 's' = just (by-join strict)
way-of 'w' = just (by-join waiting)
way-of 'a' = just streaming
way-of _   = nothing

shape-of : Char → Nat → Maybe Work
shape-of 'k' n = just (work nat (climbing n))
shape-of 'b' n = tree-of 'b' n
shape-of 'u' n = tree-of 'u' n
shape-of 't' n = tree-of 't' n
shape-of _   _ = nothing

demand-for : Char → Maybe Demand
demand-for 'c' = just sum-status
demand-for 'f' = just first-few
demand-for _   = nothing

-- The status that these functions take apart is for a demand that isn't used here.
serve : Store → Way → Demand → Work → Nat → List String
serve s (by-join j) d (work τ t) fuel = from-outcome τ d 1 cut (search-by (s with-join j) fuel t)
serve s streaming   d (work τ t) fuel = from-stream  τ d 1 cut (stream-by s fuel t)

program : String → List String
program input = read (primStringToList input)
  where
  with-fuel : Store → Way → Demand → Maybe Work → Maybe Nat → List String
  with-fuel s j d (just w) (just fuel) = serve s j d w fuel
  with-fuel s j d _        _           = refusal
  with-size : Store → Way → Demand → Char → Maybe (Nat × List Char) → List String
  with-size s j d c (just (n , ' ' ∷ cs)) = with-fuel s j d (shape-of c n) (last cs)
  with-size s j d c _                     = refusal
  named : Maybe Store → Maybe Way → Maybe Demand → Char → List Char → List String
  named (just s) (just j) (just d) c cs = with-size s j d c (number cs)
  named _        _        _        c cs = refusal
  read : List Char → List String
  read (s ∷ j ∷ c ∷ d ∷ ' ' ∷ cs) = named (store-of s) (way-of j) (demand-for d) c cs
  read _                          = refusal
