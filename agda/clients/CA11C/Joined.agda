{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA11C with the joint step CA10J: whatever was proved of the runtime's search
-- holds with compressed paths. Its certificate, the closed form of the shared
-- workload, and the equality with each of the four searches that were there.
module CA11C.Joined where

open import Kics.Base
open import Kics.Bag using (sym; trans; subst)
open import Kics.Runtime
open import CA10A.Answers using (Answers)
import CA10F.Workload as W
open import CA10F.Closed using (expected; closed)
open import CA10J.Agreement using (one-outcome)
open import CA10J.Linked
open import CA10J.RightFirst using (left-first)
open import CA10J.Searches using (Store; Join; strict; waiting; searchBy)
open import CA11C.Compressed
open import CA11C.Agreement

compressed : {A : Set} → Join → Nat → Tree A → Outcome A
compressed strict  = searchᶜ
compressed waiting = waitingᶜ

as-reference : {A : Set} (j : Join) (n : Nat) (t : Tree A) → compressed j n t ≡ search n [] t
as-reference strict  = same-outcome
as-reference waiting = same-waiting

as-others : {A : Set} (j : Join) (s : Store) (j′ : Join) (n : Nat) (t : Tree A) → compressed j n t ≡ searchBy s j′ n t
as-others j s j′ n t = trans (as-reference j n t) (sym (one-outcome s j′ n t))

-- A client's certificate names no search, so it is carried along as it is.
answers-compressed : (j : Join) (p : Linked) (n : Nat) → Answers {ty p} (source p) (compressed j n (shape p))
answers-compressed j p n = subst (Answers {ty p} (source p)) (sym (as-reference j n (shape p))) (left-first p n)

closed-compressed : (j : Join) (f : W.Family) (n fuel : Nat) → compressed j fuel (W.tree f n) ≡ expected f n fuel
closed-compressed j f n fuel = trans (as-reference j fuel (W.tree f n)) (closed f n fuel)
