{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA26B, the queries. In all but `nested`, `x` is drawn before `y`, the sum reads
-- `y` before `x`, and it begins with a parameter that comes three times. A parameter needs
-- no decision, but each place of it is a hint for the solver. All that `unquoteDecl`
-- introduces is generated.
module CA26B.Queries where

open import Kics.Base
open import Kics.Source
open import Kics.Runtime hiding (run)
open import Kics.Examples
open import Link.Certify
open import Meaning.Demand hiding (join)
open import CA11H.Workload using (minus; settled)
open import CA19F.Package
open import CA19F.HandOver
open import CA20F.Queries using (R-carried)

none-or : Nat → Nat
none-or a = 0 ⁇ a

-- `a` after each of `n` choices, and 0 if all of them go the other way
descend : Nat → Nat → Nat
descend zero    a = 0
descend (suc n) a = a ⁇ descend n a

-- The same, but the first `a` has a choice of its own, which changes nothing. So the number
-- has one key more, and no way through it meets all of them.
forked : Nat → Nat → Nat
forked zero    a = 0
forked (suc n) a = (a ⁇ a) ⁇ descend n a

-- 1 if both are 0
flip : Nat → Nat
flip zero    = 1
flip (suc _) = 0

both-nil : Nat → Nat → Nat
both-nil zero    b = flip b
both-nil (suc _) b = 0

-- A repeated key: `x` asks for the key of `c` twice. `w` is used by nothing.
nested : Nat → Pair
nested t = bind w ⇐ none-or 0 inn (bind c ⇐ none-or 1 inn (bind x ⇐ both-nil c c inn settled (minus t (x + x)) (pair x c)))

-- An unused draw in front
spare : Nat → Nat → Nat → Nat → Nat → Pair
spare t u n a b = bind w ⇐ none-or 0 inn (bind x ⇐ descend n b inn (bind y ⇐ none-or a inn
  settled (minus t (u + (u + (u + (y + x))))) (pair x y)))

-- No unused draw, and a forked number
fork : Nat → Nat → Nat → Nat → Nat → Pair
fork t u n a b = bind x ⇐ forked n b inn (bind y ⇐ none-or a inn
  settled (minus t (u + (u + (u + (y + x))))) (pair x y))

-- The same with the draws the other way round
fork-first : Nat → Nat → Nat → Nat → Nat → Pair
fork-first t u n a b = bind y ⇐ none-or a inn (bind x ⇐ forked n b inn
  settled (minus t (u + (u + (u + (y + x))))) (pair x y))

unquoteDecl none-orᴸ none-orᴱ R-none-or = certify R-carried (quote none-or) none-orᴸ none-orᴱ R-none-or
unquoteDecl descendᴸ descendᴱ R-descend = certify R-none-or (quote descend) descendᴸ descendᴱ R-descend
unquoteDecl forkedᴸ forkedᴱ R-forked = certify R-descend (quote forked) forkedᴸ forkedᴱ R-forked
unquoteDecl flipᴸ flipᴱ R-flip = certify R-forked (quote flip) flipᴸ flipᴱ R-flip
unquoteDecl both-nilᴸ both-nilᴱ R-both-nil = certify R-flip (quote both-nil) both-nilᴸ both-nilᴱ R-both-nil
unquoteDecl nestedᴸ nestedᴱ R-nested = certify R-both-nil (quote nested) nestedᴸ nestedᴱ R-nested
unquoteDecl spareᴸ spareᴱ R-spare = certify R-nested (quote spare) spareᴸ spareᴱ R-spare
unquoteDecl forkᴸ forkᴱ R-fork = certify R-spare (quote fork) forkᴸ forkᴱ R-fork
unquoteDecl fork-firstᴸ fork-firstᴱ R-fork-first = certify R-fork (quote fork-first) fork-firstᴸ fork-firstᴱ R-fork-first

unquoteDecl nested-offer = hand-over R-fork-first (quote nested) nested-offer
unquoteDecl spare-offer = hand-over R-fork-first (quote spare) spare-offer
unquoteDecl fork-offer = hand-over R-fork-first (quote fork) fork-offer
unquoteDecl fork-first-offer = hand-over R-fork-first (quote fork-first) fork-first-offer
