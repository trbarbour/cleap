{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA17E, the part that runs: a reader of the first k answers of a stream that keeps none of them. `take` of
-- CA13A.Stream gives them back in a list, and beside it a status that is still to be worked out. Who reads the list first
-- and the status last holds the whole list meanwhile. This one passes each answer to a step, and then lets it go.
--
-- It says how the reading ended as `take` does: a status only if the end was seen, and `nothing` after exactly k answers,
-- also if there are no more. Of the stream it knows the two constructors alone, and nothing of a search or a store.
module CA17E.Reader where

open import Kics.Base
open import Kics.Outcome using (Status)
open import CA13A.Stream using (Stream; yield; done)

read : {A B : Set} → Nat → (B → A → B) → B → Stream A → B × Maybe Status
read zero    f b s           = b , nothing
read (suc k) f b (yield v s) = read k f (f b v) s
read (suc k) f b (done p)    = b , just p
