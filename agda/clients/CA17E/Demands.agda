{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA17E, the measured program (executable support). A request is `<way><tree> <n> <fuel> <k>`: the checksum of the
-- first k answers, and then how the reading ended.
--
--   way    t `take` gives a list. Its checksum, and then the status that stands beside it
--          r `read!`, the reader of CA17E.Reader. It finishes each checksum before it asks for the next answer
--          h `read!`, and then the status from the beginning of the same stream, which the client has held on to
--   tree   f CA13A's full tree of 2^(n + 1) answers, by hand   c `climb n`   u `upTo n`   t `triangle n`, all generated
--
-- Agda.Builtin.Strict is used for the running checksum alone, in the same way for each. The store is the compressed one.
module CA17E.Demands where

open import Kics.Base
open import Kics.Bag using (trans)
open import Kics.Runtime
open import Meaning.Demand using (Ty; nat; Val)
open import Asking using (number; last)
open import Agda.Builtin.Char using (Char)
open import Agda.Builtin.Strict using (primForce; primForceLemma)
open import Agda.Builtin.String using (String; primStringToList; primShowNat)
open import CA11J.Engines using (compressed)
open import CA11J.Streams
open import CA13A.Demands using (Work; work; tree-of; mix; foldl!; refusal)
open import CA16A.Programs using (climbing)
open import CA17E.Reader

read! : {A B : Set} → Nat → (B → A → B) → B → Stream A → B × Maybe Status
read! zero    f b s           = b , nothing
read! (suc k) f b (yield v s) = primForce (f b v) λ b′ → read! k f b′ s
read! (suc k) f b (done p)    = b , just p

-- The value is that of the core's reader. This says nothing about what is evaluated when.
read!-same : {A B : Set} (k : Nat) (f : B → A → B) (b : B) (s : Stream A) → read! k f b s ≡ read k f b s
read!-same zero    f b s           = refl
read!-same (suc k) f b (yield v s) = trans (primForceLemma (f b v) _) (read!-same k f (f b v) s)
read!-same (suc k) f b (done p)    = refl

data Way : Set where
  by-take by-read holding : Way

way-of : Char → Maybe Way
way-of 't' = just by-take
way-of 'r' = just by-read
way-of 'h' = just holding
way-of _   = nothing

shape-of : Char → Nat → Maybe Work
shape-of 'f' n = tree-of 'F' n
shape-of 'c' n = just (work nat (climbing n))
shape-of 'u' n = tree-of 'u' n
shape-of 't' n = tree-of 't' n
shape-of _   _ = nothing

told : Maybe Status → String
told nothing          = "unknown"
told (just exhausted) = "exhausted"
told (just cut)       = "cut"

summary : Nat → Maybe Status → List String
summary h p = primShowNat h ∷ " " ∷ told p ∷ []

module _ (τ : Ty) where
  serve : Way → Nat → Stream (Val τ) → List String
  serve by-take k s = from-taken (take k s)
    where
    from-taken : Taken (Val τ) → List String
    from-taken t = summary (foldl! (mix τ) 0 (front t)) (ended t)
  serve by-read k s = from-pair (read! k (mix τ) 0 s)
    where
    from-pair : Nat × Maybe Status → List String
    from-pair (h , p) = summary h p
  serve holding k s = summary (fst (read! k (mix τ) 0 s)) (just (final s))

program : String → List String
program input = asked (primStringToList input)
  where
  with-places : Way → Maybe Work → Nat → Maybe Nat → List String
  with-places w (just (work τ t)) fuel (just k) = serve τ w k (stream-by compressed fuel t)
  with-places w _                 _    _        = refusal
  with-fuel : Way → Maybe Work → Maybe (Nat × List Char) → List String
  with-fuel w t (just (fuel , ' ' ∷ cs)) = with-places w t fuel (last cs)
  with-fuel w t _                        = refusal
  with-size : Way → Char → Maybe (Nat × List Char) → List String
  with-size w c (just (n , ' ' ∷ cs)) = with-fuel w (shape-of c n) (number cs)
  with-size w c _                     = refusal
  named : Maybe Way → Char → List Char → List String
  named (just w) c cs = with-size w c (number cs)
  named nothing  c cs = refusal
  asked : List Char → List String
  asked (w ∷ c ∷ ' ' ∷ cs) = named (way-of w) c cs
  asked _                  = refusal
